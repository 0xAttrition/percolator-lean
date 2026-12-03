/-
  Percolator.Verify.ChainOp12Swap
  **CPI-Handler Swap & General `defaultCpiHandler` Frame Spec for Op 12 (`handleLiquidate`)**:
  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.ChainOpSplSwaps

namespace Percolator.Verify.ChainOp12Swap

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify
open Percolator
open Percolator.Program
open Percolator.Verify
open Percolator.Verify.ChainCpi
open Percolator.Verify.ChainDispatch
open Percolator.Verify.ChainSplCpi
open Percolator.Verify.ChainSplLaws
open Percolator.Verify.ChainOpSwap
open Percolator.Verify.ChainOpFrames
open Percolator.Verify.ChainOpSplSwaps

/-! ===========================================================================
    SECTION 6: OP 12 (`handleLiquidate`) — MODULAR SUFFIX CFS LEMMAS + MAIN SPEC
    =========================================================================== -/

private theorem op12_end_cfs {R : UInt64 → Prop}
    (mkt pfl : AccountView) (slotIdx mid curSlot rawClose remRaw liqFee shortfall : UInt64) (mode : UInt8)
    (hMNW : (AccountView.dataPtr mkt).toNat + 352 ≤ 2 ^ 64)
    (hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64)
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hMIn : ∀ x, inSpanNat (AccountView.dataPtr mkt) 352 x → R x)
    (hPIn : ∀ x, inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x → R x) :
    CpiFreeSpec R 40 (do
      storeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.rawBasis remRaw
      if remRaw == 0 then
        storeU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.side SIDE_FLAT
        subU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
      Program.syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx curSlot
      Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
      log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) := by
  have ⟨hLegNW, hLegInP⟩ := legPtrAt_in_pfl_op12 hPNW hSlotLt
  have hLIn : ∀ x, inSpanNat (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) PflOff.legStride.toNat x → R x :=
    fun x hx => hPIn x (hLegInP x hx)
  apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLIn); intro _
  apply cfs_have
  apply cfs_ite
  · intro _
    apply cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) hLegNW (by decide) hLIn); intro _
    apply cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMIn); intro _
    apply cfs_bind_r0 (cfs_syncLegMargins_in hPNW hSlotLt hPIn); intro _
    apply cfs_bind0 (cfs_freeLegIfEmpty_in hPNW hSlotLt hPIn); intro _
    exact cfs_log64 _ _ _ _ _
  · intro _
    apply cfs_bind_r0 (cfs_syncLegMargins_in hPNW hSlotLt hPIn); intro _
    apply cfs_bind0 (cfs_freeLegIfEmpty_in hPNW hSlotLt hPIn); intro _
    exact cfs_log64 _ _ _ _ _

private theorem op12_mode1_rest_cfs {R : UInt64 → Prop}
    (dex mkt liqPfl : AccountView) (liqSlot curSlot rawClose freshCtx : UInt64)
    (side : UInt8) (jp : Unit → SolanaM Unit)
    (hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : (AccountView.dataPtr mkt).toNat + 352 ≤ 2 ^ 64)
    (hLPNW : (AccountView.dataPtr liqPfl).toNat + PflOff.size.toNat < 2 ^ 64)
    (hLSLt : liqSlot.toNat < MAX_LEGS.toNat)
    (hDIn : ∀ x, inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → R x)
    (hMIn : ∀ x, inSpanNat (AccountView.dataPtr mkt) 352 x → R x)
    (hLPIn : ∀ x, inSpanNat (AccountView.dataPtr liqPfl) PflOff.size.toNat x → R x)
    (hJp : ∀ u, CpiFreeSpec R 40 (jp u)) :
    CpiFreeSpec R 328 (do
      let liqLp := Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot
      let liqSide ← loadU8 liqLp LegOff.side
      SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr liqPfl) liqSlot curSlot false false
      if liqSide == SIDE_FLAT then
        storeU8 liqLp LegOff.side side
        storeU64 liqLp LegOff.entryK (← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
        addU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
      addU64At liqLp LegOff.rawBasis rawClose
      Program.syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr liqPfl) liqSlot curSlot
      let r ← Program.requirePortfolioIm (AccountView.dataPtr liqPfl) freshCtx curSlot
      jp r) := by
  have ⟨hLLegNW, hLLegIn⟩ := legPtrAt_in_pfl_op12 hLPNW hLSLt
  have hInLLeg : ∀ x, inSpanNat (Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot) PflOff.legStride.toNat x → R x :=
    fun x hx => hLPIn x (hLLegIn x hx)
  apply cfs_have
  apply cfs_bind0 (cfs_loadU8 _ _); intro liqSide
  apply cfs_bind0 (cfs_require _ _); intro _
  apply cfs_bind_le (d1 := 56) (d2 := 272) (by omega)
    (cfs_settleAndRefreshLeg_in false false hDNW hMNW hLPNW hLSLt hDIn hMIn hLPIn); intro _
  have hPostFlat : Unit → CpiFreeSpec R 272 (do
      addU64At (Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot) LegOff.rawBasis rawClose
      Program.syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr liqPfl) liqSlot curSlot
      let r ← Program.requirePortfolioIm (AccountView.dataPtr liqPfl) freshCtx curSlot
      jp r) := fun _ => by
    apply cfs_bind0 (cfs_addU64At_in (sz := PflOff.legStride.toNat) hLLegNW (by decide) hInLLeg); intro _
    apply cfs_bind_le (d1 := 40) (d2 := 232) (by omega) (cfs_syncLegMargins_in hLPNW hLSLt hLPIn); intro _
    exact cfs_bind_le (d1 := 192) (d2 := 40) (by omega) (cfs_requirePortfolioIm _ _ _) hJp
  apply cfs_have
  apply cfs_ite
  · intro _
    apply cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) hLLegNW (by decide) hInLLeg); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLLegNW (by decide) hInLLeg); intro _
    exact cfs_bind0 (cfs_addU64At_in (sz := 352) hMNW (by decide) hMIn) hPostFlat
  · intro _; exact hPostFlat ()

private theorem op12_mode0_cfs {R : UInt64 → Prop}
    (mkt : AccountView) (rawClose : UInt64) (side : UInt8) (jp : Unit → SolanaM Unit)
    (hMNW : (AccountView.dataPtr mkt).toNat + 352 ≤ 2 ^ 64)
    (hMIn : ∀ x, inSpanNat (AccountView.dataPtr mkt) 352 x → R x)
    (hJp : ∀ u, CpiFreeSpec R 40 (jp u)) :
    CpiFreeSpec R 88 (do
      let oiL ← loadU64 (AccountView.dataPtr mkt) MktOff.oiLong
      let oiS ← loadU64 (AccountView.dataPtr mkt) MktOff.oiShort
      let rL ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong
      let rS ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort
      let minOi := if oiL < oiS then oiL else oiS
      let oiSide := if side == SIDE_LONG then oiL else oiS
      let rawSide := if side == SIDE_LONG then rL else rS
      let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
      let mut eff := if effProp < minOi then effProp else minOi
      let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
      let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
      if eff < minOi then
        let remOi := minOi - eff
        if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
          eff := minOi
      let oiL' := oiL - eff
      let oiS' := oiS - eff
      SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
      storeU64 (AccountView.dataPtr mkt) MktOff.oiLong oiL'
      storeU64 (AccountView.dataPtr mkt) MktOff.oiShort oiS'
      storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong rL'
      storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort rS'
      storeU64 (AccountView.dataPtr mkt) MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
      storeU64 (AccountView.dataPtr mkt) MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      if rL' == 0 && rS' == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.totalPosPnl) == 0 then
        let r ← storeU8 (AccountView.dataPtr mkt) MktOff.deficitMode 0
        jp r
      else jp ()) := by
  apply cfs_bind0 (cfs_loadU64 _ _); intro oiL
  apply cfs_bind0 (cfs_loadU64 _ _); intro oiS
  apply cfs_bind0 (cfs_loadU64 _ _); intro rL
  apply cfs_bind0 (cfs_loadU64 _ _); intro rS
  apply cfs_have; apply cfs_have; apply cfs_have
  apply cfs_bind_le (d1 := 8) (d2 := 80) (by omega) (cfs_proportionalOiForRawU64 _ _ _); intro effProp
  apply cfs_have
  apply cfs_bind0 (cfs_checkedSub64 _ _ _); intro rL'
  apply cfs_bind0 (cfs_checkedSub64 _ _ _); intro rS'
  have hPostEff : ∀ (eVal : UInt64), CpiFreeSpec R 64 (do
      let oiL' := oiL - eVal
      let oiS' := oiS - eVal
      SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
      storeU64 (AccountView.dataPtr mkt) MktOff.oiLong oiL'
      storeU64 (AccountView.dataPtr mkt) MktOff.oiShort oiS'
      storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong rL'
      storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort rS'
      storeU64 (AccountView.dataPtr mkt) MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
      storeU64 (AccountView.dataPtr mkt) MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      if rL' == 0 && rS' == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.totalPosPnl) == 0 then
        let r ← storeU8 (AccountView.dataPtr mkt) MktOff.deficitMode 0
        jp r
      else jp ()) := fun eVal => by
    apply cfs_have; apply cfs_have
    apply cfs_bind0 (cfs_require _ _); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := 352) hMNW (by decide) hMIn); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := 352) hMNW (by decide) hMIn); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := 352) hMNW (by decide) hMIn); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := 352) hMNW (by decide) hMIn); intro _
    apply cfs_bind_le (d1 := 8) (d2 := 56) (by omega) (cfs_deriveAdlU64 _ _); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := 352) hMNW (by decide) hMIn); intro _
    apply cfs_bind_le (d1 := 8) (d2 := 48) (by omega) (cfs_deriveAdlU64 _ _); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := 352) hMNW (by decide) hMIn); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro _
    apply cfs_ite
    · intro _; exact cfs_bind0 (cfs_storeU8_in (sz := 352) hMNW (by decide) hMIn) (fun u => cfs_le (by omega) (hJp u))
    · intro _; exact cfs_le (by omega) (hJp ())
  apply cfs_have
  apply cfs_ite
  · intro _
    apply cfs_have
    apply cfs_bind_le (d1 := 8) (d2 := 72) (by omega) (cfs_deriveAdlU64 _ _); intro _
    apply cfs_bind_le (d1 := 8) (d2 := 64) (by omega) (cfs_deriveAdlU64 _ _); intro _
    apply cfs_ite
    · intro _; apply cfs_have; exact hPostEff _
    · intro _; exact hPostEff _
  · intro _; exact cfs_le (by omega) (hPostEff _)

private def op12SuffixBody (dex mkt pfl tokProg : AccountView) (progId : Ptr)
    (n mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx : UInt64)
    (mode side : UInt8) : SolanaM Unit := do
  if mode == 1 then
    SolanaM.require (shortfall == 0) PErr.insufficientMargin
    SolanaM.require (n >= 9) Err.notEnoughAccountKeys
    let liqPfl ← AccountView.nextCursor tokProg
    let liqOwner ← AccountView.nextCursor liqPfl
    Program.requireNonDup liqPfl; Program.requireNonDup liqOwner
    Program.requireSigner liqOwner; Program.requireWritable liqPfl
    Program.requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
    Program.checkOwnedMagic liqPfl progId PflOff.size MAGIC_PORTFOLIO
    let lData := AccountView.dataPtr liqPfl
    Program.requireKeyEq (AccountView.keyPtr dex) (lData + PflOff.dex) PErr.dexMismatch
    Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
    let oiSide ← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
    SolanaM.require (oiSide > 0) PErr.adlHaircutActive
    let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid
    let liqLp := Program.legPtrAt lData liqSlot
    let liqSide ← loadU8 liqLp LegOff.side
    SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
    let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) lData liqSlot curSlot false false
    if liqSide == SIDE_FLAT then
      storeU8 liqLp LegOff.side side
      storeU64 liqLp LegOff.entryK (← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
      addU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
    addU64At liqLp LegOff.rawBasis rawClose
    Program.syncLegMargins (AccountView.dataPtr mkt) lData liqSlot curSlot
    Program.requirePortfolioIm lData freshCtx curSlot
  else
    let oiL ← loadU64 (AccountView.dataPtr mkt) MktOff.oiLong
    let oiS ← loadU64 (AccountView.dataPtr mkt) MktOff.oiShort
    let rL ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong
    let rS ← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort
    let minOi := if oiL < oiS then oiL else oiS
    let oiSide := if side == SIDE_LONG then oiL else oiS
    let rawSide := if side == SIDE_LONG then rL else rS
    let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
    let mut eff := if effProp < minOi then effProp else minOi
    let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
    let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
    if eff < minOi then
      let remOi := minOi - eff
      if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
        eff := minOi
    let oiL' := oiL - eff
    let oiS' := oiS - eff
    SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
    storeU64 (AccountView.dataPtr mkt) MktOff.oiLong oiL'
    storeU64 (AccountView.dataPtr mkt) MktOff.oiShort oiS'
    storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong rL'
    storeU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort rS'
    storeU64 (AccountView.dataPtr mkt) MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
    storeU64 (AccountView.dataPtr mkt) MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
    if rL' == 0 && rS' == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.totalPosPnl) == 0 then
      storeU8 (AccountView.dataPtr mkt) MktOff.deficitMode 0
  storeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.rawBasis remRaw
  if remRaw == 0 then
    storeU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.side SIDE_FLAT
    subU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
  Program.syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx curSlot
  Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
  log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall

private def op12FeeAndSuffixBody (dex mkt pfl liqTok mint vaultPda tokProg : AccountView) (progId : Ptr)
    (n mid slotIdx curSlot freeCap legLock rawClose remRaw liqFee shortfall freshCtx : UInt64)
    (mode side : UInt8) : SolanaM Unit := do
  if liqFee > 0 then
    let feeFree := if liqFee < freeCap then liqFee else freeCap
    let feeLock := liqFee - feeFree
    if feeFree > 0 then storeU64 (AccountView.dataPtr pfl) PflOff.capital (freeCap - feeFree)
    if feeLock > 0 then
      storeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.lockedMm (legLock - feeLock)
      subU64At (AccountView.dataPtr pfl) PflOff.totalLockedMm feeLock
    subU64At (AccountView.dataPtr dex) DexOff.totalCapital liqFee
    subU64At (AccountView.dataPtr dex) DexOff.vaultBalance liqFee
    let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
    let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
    tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump
  op12SuffixBody dex mkt pfl tokProg progId n mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx mode side

private theorem op12_suffix_spec
    {input : Ptr} {s sA s' : SvmState}
    {dex mkt pfl liqTok mint vaultPda tokProg : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {n mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx : UInt64} {mode side : UInt8}
    (hWf : TxSlotsWellFormed s input)
    (hSlotDisj : ∀ n' acc0 ix' progId', parseIxOnly input s = .ok (n', acc0, ix', progId') s →
      ∀ a b, UserSecurity.AccInTx n' acc0 s a → UserSecurity.AccInTx n' acc0 s b →
        s.mem b = ABI.nonDupMarker → a ≠ b →
        ACC_MEM_LO.toNat ≤ a.toNat ∧
        (a.toNat < b.toNat ∨ b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat + 10240 ≤ a.toNat))
    (h0 : parseIxOnly input s = .ok (n, dex, ix, progId) s)
    (h2 : AccountView.nextCursor dex s = .ok mkt s)
    (h3 : AccountView.nextCursor mkt s = .ok pfl s)
    (h4 : AccountView.nextCursor pfl s = .ok liqTok s)
    (h5 : AccountView.nextCursor liqTok s = .ok mint s)
    (h6 : AccountView.nextCursor mint s = .ok vaultPda s)
    (h7 : AccountView.nextCursor vaultPda s = .ok tokProg s)
    (hRDex : UserSecurity.AccInTx n dex s dex) (hRMkt : UserSecurity.AccInTx n dex s mkt)
    (hRPfl : UserSecurity.AccInTx n dex s pfl) (hRLT : UserSecurity.AccInTx n dex s liqTok)
    (hRVp : UserSecurity.AccInTx n dex s vaultPda) (hRTok : UserSecurity.AccInTx n dex s tokProg)
    (ndDex : s.mem dex = ABI.nonDupMarker) (ndMkt : s.mem mkt = ABI.nonDupMarker)
    (ndPfl : s.mem pfl = ABI.nonDupMarker) (ndLT : s.mem liqTok = ABI.nonDupMarker)
    (ndVp : s.mem vaultPda = ABI.nonDupMarker) (ndTok : s.mem tokProg = ABI.nonDupMarker)
    (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hMktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hALo : 1024 ≤ sA.stackSp.toNat) (hAHi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨
         inSpanNat (AccountView.dataPtr mkt) 352 x ∨
         inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x) →
      ¬ inSpan (AccountView.dataPtr vaultPda + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr liqTok + 64) 8 x →
      ¬ inSpan (vaultPda + 72) 8 x →
      ¬ inSpan (liqTok + 72) 8 x →
      sA.mem x = s.mem x)
    (hTail : op12SuffixBody dex mkt pfl tokProg progId n mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx mode side sA = .ok () s') :
    ∃ mLiqPfl : Option AccountView,
      (∀ lp, mLiqPfl = some lp →
        UserSecurity.AccInTx n dex s lp ∧ s.mem lp = ABI.nonDupMarker ∧
        s.readU64 (lp + ABI.accDataLenOffset) = PflOff.size ∧
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr lp + PflOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex)) ∧
      (mode = 1 → ∃ lp lo, mLiqPfl = some lp ∧ UserSecurity.CursorReachableN dex s 7 lp ∧
        AccountView.nextCursor lp s = .ok lo s ∧ s.mem lp = ABI.nonDupMarker ∧ s.mem lo = ABI.nonDupMarker) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ (inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨
           inSpanNat (AccountView.dataPtr mkt) 352 x ∨
           inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x) →
        (∀ lp, mLiqPfl = some lp → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x) →
        s'.mem x = sA.mem x) ∧
      (∀ lp, mLiqPfl = some lp → liqTok ≠ lp → ∀ x, inSpanNat liqTok 253 x → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x) ∧
      (∀ h2, op12SuffixBody dex mkt pfl tokProg progId n mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx mode side { sA with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) := by
  let R12 : UInt64 → Prop := fun x =>
    inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨
    inSpanNat (AccountView.dataPtr mkt) 352 x ∨
    inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x
  have hInD : ∀ x, inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → R12 x := fun _ h => Or.inl h
  have hInM : ∀ x, inSpanNat (AccountView.dataPtr mkt) 352 x → R12 x := fun _ h => Or.inr (Or.inl h)
  have hInP : ∀ x, inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x → R12 x := fun _ h => Or.inr (Or.inr h)
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId h0).1 dex hRDex ndDex
  have ⟨hMktLo, hMktHi⟩ := (hWf n dex ix progId h0).1 mkt hRMkt ndMkt
  have ⟨hPflLo, hPflHi⟩ := (hWf n dex ix progId h0).1 pfl hRPfl ndPfl
  have ⟨hLTLo, hLTHi⟩ := (hWf n dex ix progId h0).1 liqTok hRLT ndLT
  have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId h0).1 vaultPda hRVp ndVp
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId h0).1 tokProg hRTok ndTok
  have hDD := dataPtr_toNat (a := dex) (by omega)
  have hMD := dataPtr_toNat (a := mkt) (by omega)
  have hPD := dataPtr_toNat (a := pfl) (by omega)
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [hDD]; rw [hDexLen] at hDexHi; omega
  have hMNW : (AccountView.dataPtr mkt).toNat + 352 ≤ 2 ^ 64 := by rw [hMD]; rw [hMktLen] at hMktHi; have : MktOff.size.toNat = 416 := rfl; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hPD]; rw [hPflLen] at hPflHi; omega
  have hSafeAcc : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      ∀ x : UInt64, (inSpanNat a 72 x ∨ inSpanNat (a + 80) 8 x) → sA.mem x = s.mem x := fun a ha nda x hx => by
    have ⟨hALo', hAHi'⟩ := (hWf n dex ix progId h0).1 a ha nda
    have hA80 : (a + 80).toNat = a.toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      rcases hx with h | h
      · unfold inSpanNat at h; omega
      · unfold inSpanNat at h; rw [hA80] at h; omega
    have hNotData : ∀ (b : AccountView) (hb : UserSecurity.AccInTx n dex s b) (ndb : s.mem b = ABI.nonDupMarker)
        (sz : UInt64) (hBLen : s.readU64 (b + ABI.accDataLenOffset) = sz), ¬ inSpanNat (AccountView.dataPtr b) sz.toNat x := fun b hb ndb sz hBLen hin => by
      have ⟨_, hBHi⟩ := (hWf n dex ix progId h0).1 b hb ndb
      have hBD := dataPtr_toNat (a := b) (by omega)
      unfold inSpanNat at hin; rw [hBD] at hin
      by_cases heq : a = b
      · subst heq
        rcases hx with h | h
        · unfold inSpanNat at h; omega
        · unfold inSpanNat at h; rw [hA80] at h; omega
      · have hDisj := ((hWf n dex ix progId h0).2 a b ha hb nda ndb heq).2
        rw [hBLen] at hDisj
        rcases hx with h | h
        · unfold inSpanNat at h; rcases hDisj with h1 | h2 <;> omega
        · unfold inSpanNat at h; rw [hA80] at h; rcases hDisj with h1 | h2 <;> omega
    have hNotSpl : ∀ (b : AccountView) (hb : UserSecurity.AccInTx n dex s b) (ndb : s.mem b = ABI.nonDupMarker)
        (off len : UInt64), (off.toNat = 72 ∧ len.toNat = 8) ∨ (152 ≤ off.toNat ∧ off.toNat + len.toNat ≤ 253) →
        ¬ inSpan (b + off) len x := fun b hb ndb off len hOL hin => by
      have ⟨_, hBHi⟩ := (hWf n dex ix progId h0).1 b hb ndb
      have hBO : (b + off).toNat = b.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      unfold inSpan at hin; rw [hBO] at hin
      by_cases heq : a = b
      · subst heq
        rcases hx with h | h
        · unfold inSpanNat at h; omega
        · unfold inSpanNat at h; rw [hA80] at h; omega
      · have hDisj := ((hWf n dex ix progId h0).2 a b ha hb nda ndb heq).2
        rcases hx with h | h
        · unfold inSpanNat at h; rcases hDisj with h1 | h2 <;> omega
        · unfold inSpanNat at h; rw [hA80] at h; rcases hDisj with h1 | h2 <;> omega
    have hVp64 : AccountView.dataPtr vaultPda + 64 = vaultPda + 152 := by
      unfold AccountView.dataPtr; rw [u64_add_assoc]; rfl
    have hLT64 : AccountView.dataPtr liqTok + 64 = liqTok + 152 := by
      unfold AccountView.dataPtr; rw [u64_add_assoc]; rfl
    apply hAMem x hxLo (fun hIn => hIn.elim (hNotData dex hRDex ndDex DexOff.size hDexLen)
      (fun h' => h'.elim (fun h352 => hNotData mkt hRMkt ndMkt MktOff.size hMktLen (by unfold inSpanNat at h352 ⊢; have : MktOff.size.toNat = 416 := rfl; omega)) (hNotData pfl hRPfl ndPfl PflOff.size hPflLen)))
    · rw [hVp64]; exact hNotSpl vaultPda hRVp ndVp 152 65 (by right; decide)
    · rw [hLT64]; exact hNotSpl liqTok hRLT ndLT 152 8 (by right; decide)
    · exact hNotSpl vaultPda hRVp ndVp 72 8 (by left; decide)
    · exact hNotSpl liqTok hRLT ndLT 72 8 (by left; decide)
  unfold op12SuffixBody at hTail ⊢
  by_cases hMode1 : (mode == 1) = true
  · simp only [hMode1, ↓reduceIte] at hTail
    obtain ⟨_, b1, hb1, hTail⟩ := bind_ok_elim hTail; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb1; subst b1
    obtain ⟨_, b2, hb2, hTail⟩ := bind_ok_elim hTail; have ⟨hnGe9, _⟩ := UserSecurity.require_ok_elim hb2; subst b2
    obtain ⟨liqPfl, b3, hb3, hTail⟩ := bind_ok_elim hTail; have _ := UserSecurity.nextCursor_ok_pure hb3; subst b3
    obtain ⟨liqOwner, b4, hb4, hTail⟩ := bind_ok_elim hTail; have _ := UserSecurity.nextCursor_ok_pure hb4; subst b4
    obtain ⟨_, b5, hb5, hTail⟩ := bind_ok_elim hTail; have ⟨ndLP, _⟩ := perc_requireNonDup_ok hb5; subst b5
    obtain ⟨_, b6, hb6, hTail⟩ := bind_ok_elim hTail; have ⟨ndLO, _⟩ := perc_requireNonDup_ok hb6; subst b6
    obtain ⟨_, b7, hb7, hTail⟩ := bind_ok_elim hTail; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure hb7; subst b7
    obtain ⟨_, b8, hb8, hTail⟩ := bind_ok_elim hTail; have _ := UserSecurity.requireWritable_ok_pure hb8; subst b8
    obtain ⟨_, b9, hb9, hTail⟩ := bind_ok_elim hTail; have ⟨_, hPflNeLPK⟩ := requireKeyNe_ok hb9; subst b9
    obtain ⟨_, b10, hb10, hTail⟩ := bind_ok_elim hTail; have ⟨_, _, hLPLenA, _⟩ := UserSecurity.checkOwnedMagic_ok_pure hb10; subst b10
    obtain ⟨_, b11, hb11, hTail⟩ := bind_ok_elim hTail; have ⟨_, hLPDexA⟩ := requireKeyEq_ok hb11; subst b11
    obtain ⟨_, b12, hb12, hTail⟩ := bind_ok_elim hTail; have ⟨_, _⟩ := requireKeyEq_ok hb12; subst b12
    obtain ⟨oiSide, b13, hb13, hTail⟩ := bind_ok_elim hTail; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb13; subst b13
    obtain ⟨_, b14, hb14, hTail⟩ := bind_ok_elim hTail; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb14; subst b14
    have hTokNextS : AccountView.nextCursor tokProg s = .ok liqPfl s := by
      have hDupEq : sA.mem tokProg = s.mem tokProg :=
        hSafeAcc tokProg hRTok ndTok tokProg (Or.inl (by unfold inSpanNat; omega))
      have hLenEq : sA.readU64 (tokProg + ABI.accDataLenOffset) = s.readU64 (tokProg + ABI.accDataLenOffset) := by
        have h80 : (tokProg + ABI.accDataLenOffset).toNat = tokProg.toNat + 80 :=
          u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        exact readU64_eq_of_memEqRange (by rw [h80]; omega) fun x hx =>
          hSafeAcc tokProg hRTok ndTok x (Or.inr hx)
      unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hb3 ⊢
      simp only [Bind.bind, SolanaM.bind, SvmState.readU8, hDupEq] at hb3 ⊢
      by_cases hnd : (s.mem tokProg == ABI.nonDupMarker) = true
      · simp only [hnd, ↓reduceIte, SolanaM.bind, hLenEq] at hb3 ⊢
        cases hb3; rfl
      · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hb3 ⊢; cases hb3; rfl
    have hn9 : 9 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnGe9)
    have hRLP : UserSecurity.AccInTx n dex s liqPfl :=
      ⟨7, by omega, .next (.next (.next (.next (.next (.next (.next .zero h2) h3) h4) h5) h6) h7) hTokNextS⟩
    have ndLPS : s.mem liqPfl = ABI.nonDupMarker := by
      by_cases hE1 : liqPfl = dex
      · rw [hE1]; exact ndDex
      · by_cases hE2 : liqPfl = mkt
        · rw [hE2]; exact ndMkt
        · by_cases hE3 : liqPfl = pfl
          · rw [hE3]; exact ndPfl
          · by_cases hE4 : liqPfl = vaultPda
            · rw [hE4]; exact ndVp
            · by_cases hE5 : liqPfl = liqTok
              · rw [hE5]; exact ndLT
              · have hOutB : ∀ (b : AccountView) (hb : UserSecurity.AccInTx n dex s b) (ndb : s.mem b = ABI.nonDupMarker) (hne : liqPfl ≠ b),
                    ACC_MEM_LO.toNat ≤ liqPfl.toNat ∧
                    (liqPfl.toNat < b.toNat ∨ b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat + 10240 ≤ liqPfl.toNat) :=
                  fun b hb ndb hne => hSlotDisj n dex ix progId h0 liqPfl b hRLP hb ndb hne
                have h1 := hOutB dex hRDex ndDex hE1
                have h2' := hOutB mkt hRMkt ndMkt hE2
                have h3' := hOutB pfl hRPfl ndPfl hE3
                have h4' := hOutB vaultPda hRVp ndVp hE4
                have h5' := hOutB liqTok hRLT ndLT hE5
                rw [hDexLen] at h1; rw [hMktLen] at h2'; rw [hPflLen] at h3'
                have hVpD := dataPtr_toNat (a := vaultPda) (by omega)
                have hLTD := dataPtr_toNat (a := liqTok) (by omega)
                have hEq : sA.mem liqPfl = s.mem liqPfl := hAMem liqPfl h1.1
                  (fun hIn => hIn.elim
                    (fun h => by unfold inSpanNat at h; rw [hDD] at h; rcases h1.2 with ha | hb <;> omega)
                    (fun h' => h'.elim
                      (fun h => by unfold inSpanNat at h; rw [hMD] at h; rcases h2'.2 with ha | hb <;> omega)
                      (fun h => by unfold inSpanNat at h; rw [hPD] at h; rcases h3'.2 with ha | hb <;> omega)))
                  (fun h => by unfold inSpan at h; rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hVpD] at h; have : (64 : UInt64).toNat = 64 := rfl; have : (65 : UInt64).toNat = 65 := rfl; rcases h4'.2 with ha | hb <;> omega)
                  (fun h => by unfold inSpan at h; rw [u64_add_toNat_noWrap (by rw [hLTD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hLTD] at h; have : (64 : UInt64).toNat = 64 := rfl; have : (8 : UInt64).toNat = 8 := rfl; rcases h5'.2 with ha | hb <;> omega)
                  (fun h => by unfold inSpan at h; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)] at h; have : (72 : UInt64).toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl; rcases h4'.2 with ha | hb <;> omega)
                  (fun h => by unfold inSpan at h; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)] at h; have : (72 : UInt64).toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl; rcases h5'.2 with ha | hb <;> omega)
                rw [← hEq]; exact ndLP
    have ⟨hLPLo, hLPHi⟩ := (hWf n dex ix progId h0).1 liqPfl hRLP ndLPS
    have hLPLenS : s.readU64 (liqPfl + ABI.accDataLenOffset) = PflOff.size := by
      have h80 : (liqPfl + ABI.accDataLenOffset).toNat = liqPfl.toNat + 80 :=
        u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      rw [← readU64_eq_of_memEqRange (s1 := sA) (s2 := s) (by rw [h80]; omega) fun x hx =>
        hSafeAcc liqPfl hRLP ndLPS x (Or.inr hx)]
      exact hLPLenA
    have hLPNextS : AccountView.nextCursor liqPfl s = .ok liqOwner s := by
      have hDupEq : sA.mem liqPfl = s.mem liqPfl :=
        hSafeAcc liqPfl hRLP ndLPS liqPfl (Or.inl (by unfold inSpanNat; omega))
      have hLenEq : sA.readU64 (liqPfl + ABI.accDataLenOffset) = s.readU64 (liqPfl + ABI.accDataLenOffset) := by
        have h80 : (liqPfl + ABI.accDataLenOffset).toNat = liqPfl.toNat + 80 :=
          u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        exact readU64_eq_of_memEqRange (by rw [h80]; omega) fun x hx =>
          hSafeAcc liqPfl hRLP ndLPS x (Or.inr hx)
      unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hb4 ⊢
      simp only [Bind.bind, SolanaM.bind, SvmState.readU8, hDupEq] at hb4 ⊢
      by_cases hnd : (s.mem liqPfl == ABI.nonDupMarker) = true
      · simp only [hnd, ↓reduceIte, SolanaM.bind, hLenEq] at hb4 ⊢; cases hb4; rfl
      · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hb4 ⊢; cases hb4; rfl
    have hRLO : UserSecurity.AccInTx n dex s liqOwner :=
      ⟨8, by omega, .next (.next (.next (.next (.next (.next (.next (.next .zero h2) h3) h4) h5) h6) h7) hTokNextS) hLPNextS⟩
    have ndLOS : s.mem liqOwner = ABI.nonDupMarker := by
      by_cases hE1 : liqOwner = dex
      · rw [hE1]; exact ndDex
      · by_cases hE2 : liqOwner = mkt
        · rw [hE2]; exact ndMkt
        · by_cases hE3 : liqOwner = pfl
          · rw [hE3]; exact ndPfl
          · by_cases hE4 : liqOwner = vaultPda
            · rw [hE4]; exact ndVp
            · by_cases hE5 : liqOwner = liqTok
              · rw [hE5]; exact ndLT
              · have hOutB : ∀ (b : AccountView) (hb : UserSecurity.AccInTx n dex s b) (ndb : s.mem b = ABI.nonDupMarker) (hne : liqOwner ≠ b),
                    ACC_MEM_LO.toNat ≤ liqOwner.toNat ∧
                    (liqOwner.toNat < b.toNat ∨ b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat + 10240 ≤ liqOwner.toNat) :=
                  fun b hb ndb hne => hSlotDisj n dex ix progId h0 liqOwner b hRLO hb ndb hne
                have h1 := hOutB dex hRDex ndDex hE1; have h2' := hOutB mkt hRMkt ndMkt hE2
                have h3' := hOutB pfl hRPfl ndPfl hE3; have h4' := hOutB vaultPda hRVp ndVp hE4
                have h5' := hOutB liqTok hRLT ndLT hE5
                rw [hDexLen] at h1; rw [hMktLen] at h2'; rw [hPflLen] at h3'
                have hVpD := dataPtr_toNat (a := vaultPda) (by omega); have hLTD := dataPtr_toNat (a := liqTok) (by omega)
                have hEq : sA.mem liqOwner = s.mem liqOwner := hAMem liqOwner h1.1
                  (fun hIn => hIn.elim
                    (fun h => by unfold inSpanNat at h; rw [hDD] at h; rcases h1.2 with ha | hb <;> omega)
                    (fun h' => h'.elim
                      (fun h => by unfold inSpanNat at h; rw [hMD] at h; rcases h2'.2 with ha | hb <;> omega)
                      (fun h => by unfold inSpanNat at h; rw [hPD] at h; rcases h3'.2 with ha | hb <;> omega)))
                  (fun h => by unfold inSpan at h; rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hVpD] at h; have : (64 : UInt64).toNat = 64 := rfl; have : (65 : UInt64).toNat = 65 := rfl; rcases h4'.2 with ha | hb <;> omega)
                  (fun h => by unfold inSpan at h; rw [u64_add_toNat_noWrap (by rw [hLTD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hLTD] at h; have : (64 : UInt64).toNat = 64 := rfl; have : (8 : UInt64).toNat = 8 := rfl; rcases h5'.2 with ha | hb <;> omega)
                  (fun h => by unfold inSpan at h; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)] at h; have : (72 : UInt64).toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl; rcases h4'.2 with ha | hb <;> omega)
                  (fun h => by unfold inSpan at h; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)] at h; have : (72 : UInt64).toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl; rcases h5'.2 with ha | hb <;> omega)
                rw [← hEq]; exact ndLO
    have hLPD := dataPtr_toNat (a := liqPfl) (by omega)
    have hLPNW : (AccountView.dataPtr liqPfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hLPD]; rw [hLPLenS] at hLPHi; omega
    have hLPDexS : LeanSVM.Verify.readPubkey s (AccountView.dataPtr liqPfl + PflOff.dex) =
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) := by
      have hDexK : LeanSVM.Verify.readPubkey sA (AccountView.keyPtr dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) := by
        have hK := keyPtr_toNat (a := dex) (by omega)
        exact readPubkey_eq_of_mem_agree (by rw [hK]; omega) (by rw [hK]; omega) fun x _ hx =>
          hSafeAcc dex hRDex ndDex x (Or.inl (by unfold inSpanNat at hx ⊢; rw [hK] at hx; omega))
      have hLPNeDex : liqPfl ≠ dex := fun heq => by rw [heq, hDexLen] at hLPLenS; cases hLPLenS
      have hLPNeMkt : liqPfl ≠ mkt := fun heq => by rw [heq, hMktLen] at hLPLenS; cases hLPLenS
      have hLPNePfl : liqPfl ≠ pfl := fun heq => by subst heq; exact hPflNeLPK rfl
      have hLP8 : (AccountView.dataPtr liqPfl + PflOff.dex).toNat = liqPfl.toNat + 112 := by
        rw [u64_add_toNat_noWrap (by rw [hLPD]; have : PflOff.dex.toNat = 24 := rfl; omega), hLPD]; rfl
      have hLP8Eq : LeanSVM.Verify.readPubkey sA (AccountView.dataPtr liqPfl + PflOff.dex) =
          LeanSVM.Verify.readPubkey s (AccountView.dataPtr liqPfl + PflOff.dex) := by
        apply readPubkey_eq_of_mem_agree (by rw [hLP8]; omega) (by rw [hLP8]; omega); intro x hxLo hx
        have hx253 : inSpanNat liqPfl 253 x := by unfold inSpanNat at hx ⊢; rw [hLP8] at hx; omega
        have hVpD := dataPtr_toNat (a := vaultPda) (by omega)
        have hLTD := dataPtr_toNat (a := liqTok) (by omega)
        apply hAMem x hxLo
          (fun hIn => hIn.elim (not_inSpanNat_data_of_ne_acc hWf h0 hRLP hRDex ndLPS ndDex hLPNeDex hDexLen x hx253)
            (fun h' => h'.elim (fun h352 => not_inSpanNat_data_of_ne_acc hWf h0 hRLP hRMkt ndLPS ndMkt hLPNeMkt hMktLen x hx253
                (by unfold inSpanNat at h352 ⊢; have : MktOff.size.toNat = 416 := rfl; omega))
              (not_inSpanNat_data_of_ne_acc hWf h0 hRLP hRPfl ndLPS ndPfl hLPNePfl hPflLen x hx253)))
        · intro h; unfold inSpan at h; unfold inSpanNat at hx; rw [hLP8] at hx
          rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hVpD] at h
          have : (64 : UInt64).toNat = 64 := rfl; have : (65 : UInt64).toNat = 65 := rfl
          by_cases heq : liqPfl = vaultPda
          · subst heq; omega
          · have hDisj := ((hWf n dex ix progId h0).2 liqPfl vaultPda hRLP hRVp ndLPS ndVp heq).2; rcases hDisj with ha | hb <;> omega
        · intro h; unfold inSpan at h; unfold inSpanNat at hx; rw [hLP8] at hx
          rw [u64_add_toNat_noWrap (by rw [hLTD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hLTD] at h
          have : (64 : UInt64).toNat = 64 := rfl; have : (8 : UInt64).toNat = 8 := rfl
          by_cases heq : liqPfl = liqTok
          · subst heq; omega
          · have hDisj := ((hWf n dex ix progId h0).2 liqPfl liqTok hRLP hRLT ndLPS ndLT heq).2; rcases hDisj with ha | hb <;> omega
        · intro h; unfold inSpan at h; unfold inSpanNat at hx; rw [hLP8] at hx
          rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)] at h
          have : (72 : UInt64).toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl
          by_cases heq : liqPfl = vaultPda
          · subst heq; omega
          · have hDisj := ((hWf n dex ix progId h0).2 liqPfl vaultPda hRLP hRVp ndLPS ndVp heq).2; rcases hDisj with ha | hb <;> omega
        · intro h; unfold inSpan at h; unfold inSpanNat at hx; rw [hLP8] at hx
          rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)] at h
          have : (72 : UInt64).toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl
          by_cases heq : liqPfl = liqTok
          · subst heq; omega
          · have hDisj := ((hWf n dex ix progId h0).2 liqPfl liqTok hRLP hRLT ndLPS ndLT heq).2; rcases hDisj with ha | hb <;> omega
      rw [← hLP8Eq, ← hDexK]; exact hLPDexA.symm
    let R12LP : UInt64 → Prop := fun x => R12 x ∨ inSpanNat (AccountView.dataPtr liqPfl) PflOff.size.toNat x
    obtain ⟨liqSlot, sLS, hLS, hTail⟩ := bind_ok_elim hTail
    have hLSLt := findOrAllocLegSlot_lt_max hLS
    have hCfsLS := cfs_findOrAllocLegSlot_in (R := R12LP) (pflData := AccountView.dataPtr liqPfl) (mktKey := AccountView.keyPtr mkt) (mid := mid) hLPNW (fun _ h => Or.inr h)
    have hFLS := hCfsLS.2 sA liqSlot sLS (Nat.zero_le _) hAHi hLS
    have hM1Rest := op12_mode1_rest_cfs (R := R12LP) dex mkt liqPfl liqSlot curSlot rawClose freshCtx side
      (fun _ => do
        storeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.rawBasis remRaw
        if remRaw == 0 then
          storeU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.side SIDE_FLAT
          subU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
        Program.syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx curSlot
        Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
        log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall)
      hDNW hMNW hLPNW hLSLt (fun x h => Or.inl (hInD x h)) (fun x h => Or.inl (hInM x h)) (fun _ h => Or.inr h)
      (fun _ => op12_end_cfs mkt pfl slotIdx mid curSlot rawClose remRaw liqFee shortfall mode hMNW hPNW hSlotLt
        (fun x h => Or.inl (hInM x h)) (fun x h => Or.inl (hInP x h)))
    have ⟨_, _, _, _, hM1Mem⟩ := hM1Rest.2 sLS () s' (by have := hFLS.2.2.2.1; omega) (Nat.le_trans hFLS.2.2.1 hAHi) hTail
    refine ⟨some liqPfl, fun lp h => by cases h; exact ⟨hRLP, ndLPS, hLPLenS, hLPDexS⟩,
      fun _ => ⟨liqPfl, liqOwner, rfl, .next (.next (.next (.next (.next (.next (.next .zero h2) h3) h4) h5) h6) h7) hTokNextS, hLPNextS, ndLPS, ndLOS⟩,
      fun x hxLo hNR hNLP => (hM1Mem x hxLo (fun h => h.elim hNR (hNLP liqPfl rfl))).trans (hFLS.2.2.2.2 x hxLo (fun h => h.elim hNR (hNLP liqPfl rfl))),
      fun lp h hNe x hx => by cases h; exact not_inSpanNat_data_of_ne_acc hWf h0 hRLT hRLP ndLT ndLPS hNe hLPLenS x hx,
      fun h2 => ?_⟩
    simp only [hMode1, ↓reduceIte]
    refine bind_ok_intro (cpiFree_require _ _ h2 sA sA () hb1) ?_
    refine bind_ok_intro (cpiFree_require _ _ h2 sA sA () hb2) ?_
    refine bind_ok_intro ((cfs_nextCursor (R := fun _ => False) tokProg).1 h2 sA sA liqPfl hb3) ?_
    refine bind_ok_intro ((cfs_nextCursor (R := fun _ => False) liqPfl).1 h2 sA sA liqOwner hb4) ?_
    refine bind_ok_intro ((cfs_requireNonDup (R := fun _ => False) liqPfl).1 h2 sA sA () hb5) ?_
    refine bind_ok_intro ((cfs_requireNonDup (R := fun _ => False) liqOwner).1 h2 sA sA () hb6) ?_
    refine bind_ok_intro ((cfs_requireSigner (R := fun _ => False) liqOwner).1 h2 sA sA () hb7) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) liqPfl).1 h2 sA sA () hb8) ?_
    refine bind_ok_intro ((cfs_requireKeyNe (R := fun _ => False) _ _ _).1 h2 sA sA () hb9) ?_
    refine bind_ok_intro ((cfs_checkOwnedMagic (R := fun _ => False) liqPfl progId PflOff.size MAGIC_PORTFOLIO).1 h2 sA sA () hb10) ?_
    refine bind_ok_intro ((cfs_requireKeyEq (R := fun _ => False) _ _ _).1 h2 sA sA () hb11) ?_
    refine bind_ok_intro ((cfs_requireKeyEq (R := fun _ => False) _ _ _).1 h2 sA sA () hb12) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ h2 sA sA oiSide hb13) ?_
    refine bind_ok_intro (cpiFree_require _ _ h2 sA sA () hb14) ?_
    exact bind_ok_intro (hCfsLS.1 h2 sA sLS liqSlot hLS) (hM1Rest.1 h2 sLS s' () hTail)
  · simp only [hMode1, Bool.false_eq_true, ↓reduceIte] at hTail
    have hM0Cfs := op12_mode0_cfs (R := R12) mkt rawClose side
      (fun _ => do
        storeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.rawBasis remRaw
        if remRaw == 0 then
          storeU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.side SIDE_FLAT
          subU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
        Program.syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx curSlot
        Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
        log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall)
      hMNW hInM (fun _ => op12_end_cfs mkt pfl slotIdx mid curSlot rawClose remRaw liqFee shortfall mode hMNW hPNW hSlotLt hInM hInP)
    have ⟨_, _, _, _, hM0Mem⟩ := hM0Cfs.2 sA () s' (by omega) hAHi hTail
    refine ⟨none, (fun _ h => by cases h),
      (fun hm1 => absurd (beq_iff_eq.mpr hm1) hMode1),
      fun x hxLo hNR _ => hM0Mem x hxLo hNR, (fun _ h => by cases h), fun h2 => ?_⟩
    simp only [hMode1, Bool.false_eq_true, ↓reduceIte]
    exact hM0Cfs.1 h2 sA s' () hTail

theorem op12_swap_or_general
    {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 4096 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input)
    (hSlotDisj : ∀ n acc0 ix progId, parseIxOnly input s = .ok (n, acc0, ix, progId) s →
      ∀ a b, UserSecurity.AccInTx n acc0 s a → UserSecurity.AccInTx n acc0 s b →
        s.mem b = ABI.nonDupMarker → a ≠ b →
        ACC_MEM_LO.toNat ≤ a.toNat ∧
        (a.toNat < b.toNat ∨ b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat + 10240 ≤ a.toNat))
    (hCall : Program.handleLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl liqTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (mLiqPfl : Option AccountView),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧
      UserSecurity.AccInTx n dex s pfl ∧ UserSecurity.AccInTx n dex s liqTok ∧
      UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧
      s.mem pfl = ABI.nonDupMarker ∧ s.mem liqTok = ABI.nonDupMarker ∧
      s.mem vaultPda = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr mkt + MktOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr pfl + PflOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr vaultPda) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      (∀ lp, mLiqPfl = some lp →
        UserSecurity.AccInTx n dex s lp ∧ s.mem lp = ABI.nonDupMarker ∧
        s.readU64 (lp + ABI.accDataLenOffset) = PflOff.size ∧
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr lp + PflOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex)) ∧
      ((if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0) = 1 →
        ∃ lp lo, mLiqPfl = some lp ∧ UserSecurity.CursorReachableN dex s 7 lp ∧
          AccountView.nextCursor lp s = .ok lo s ∧ s.mem lp = ABI.nonDupMarker ∧ s.mem lo = ABI.nonDupMarker) ∧
      (∀ dexKey vaultPdaKey,
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey →
        s.readU32 (AccountView.dataPtr vaultPda + 109) = 0 →
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey →
        s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
        vaultPda ≠ dex → vaultPda ≠ mkt → vaultPda ≠ pfl →
        Program.handleLiquidate input { s with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } =
          .ok () { s' with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey }) ∧
      ((∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
          ¬ inSpanNat (AccountView.dataPtr mkt) 352 x →
          ¬ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x →
          (∀ lp, mLiqPfl = some lp → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x) →
          s'.mem x = s.mem x) ∨
       (LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey s (AccountView.ownerPtr liqTok) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr liqTok) = splTokenProgId ∧
        (∀ (percProgId dexKey vaultPdaKey : LeanSVM.Verify.Pubkey) (vaultBump : UInt8),
          PercolatorTCB percProgId dexKey vaultPdaKey vaultBump →
          s.callerProgramId = pubkeyToBytes percProgId →
          vaultPda ≠ dex → vaultPda ≠ mkt → vaultPda ≠ pfl →
          LeanSVM.Verify.readPubkey s (AccountView.dataPtr vaultPda + 32) = vaultPdaKey →
          s.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
          s.mem (vaultPda + ABI.accIsSignerOffset) = 0 →
          LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex) = dexKey) ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
          ¬ inSpanNat (AccountView.dataPtr mkt) 352 x →
          ¬ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x →
          (∀ lp, mLiqPfl = some lp → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x) →
          ¬ inSpanNat vaultPda 253 x →
          ¬ inSpanNat liqTok 253 x →
          s'.mem x = s.mem x) ∧
        (s.readU32 (AccountView.dataPtr liqTok + 109) = 0 →
          liqTok ≠ dex → liqTok ≠ mkt → liqTok ≠ pfl →
          (∀ lp, mLiqPfl = some lp → liqTok ≠ lp) →
          UserSecurity.splBalance s liqTok ≤ UserSecurity.splBalance s' liqTok ∧
          (∀ x : UInt64, inSpanNat liqTok 253 x →
            ¬ inSpan (AccountView.dataPtr liqTok + 64) 8 x → s'.mem x = s.mem x)))) := by
  unfold Program.handleLiquidate at hCall
  obtain ⟨⟨n, dex, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨hnGe7, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨mkt, s2, h2, k2⟩ := bind_ok_elim k1; have _ := UserSecurity.nextCursor_ok_pure h2; subst s2
  obtain ⟨pfl, s3, h3, k3⟩ := bind_ok_elim k2; have _ := UserSecurity.nextCursor_ok_pure h3; subst s3
  obtain ⟨liqTok, s4, h4, k4⟩ := bind_ok_elim k3; have _ := UserSecurity.nextCursor_ok_pure h4; subst s4
  obtain ⟨mint, s5, h5, k5⟩ := bind_ok_elim k4; have _ := UserSecurity.nextCursor_ok_pure h5; subst s5
  obtain ⟨vaultPda, s6, h6, k6⟩ := bind_ok_elim k5; have _ := UserSecurity.nextCursor_ok_pure h6; subst s6
  obtain ⟨tokProg, s7, h7, k7⟩ := bind_ok_elim k6; have _ := UserSecurity.nextCursor_ok_pure h7; subst s7
  have hn7 : 7 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnGe7)
  have hRDex : UserSecurity.AccInTx n dex s dex := ⟨0, by omega, .zero⟩
  have hRMkt : UserSecurity.AccInTx n dex s mkt := ⟨1, by omega, .next .zero h2⟩
  have hRPfl : UserSecurity.AccInTx n dex s pfl := ⟨2, by omega, .next (.next .zero h2) h3⟩
  have hRLT : UserSecurity.AccInTx n dex s liqTok := ⟨3, by omega, .next (.next (.next .zero h2) h3) h4⟩
  have hRMint : UserSecurity.AccInTx n dex s mint := ⟨4, by omega, .next (.next (.next (.next .zero h2) h3) h4) h5⟩
  have hRVp : UserSecurity.AccInTx n dex s vaultPda := ⟨5, by omega, .next (.next (.next (.next (.next .zero h2) h3) h4) h5) h6⟩
  have hRTok : UserSecurity.AccInTx n dex s tokProg := ⟨6, by omega, .next (.next (.next (.next (.next (.next .zero h2) h3) h4) h5) h6) h7⟩
  obtain ⟨_, a1, ha1, k⟩ := bind_ok_elim k7; have ⟨ndDex, _⟩ := perc_requireNonDup_ok ha1; subst a1
  obtain ⟨_, a2, ha2, k⟩ := bind_ok_elim k; have ⟨ndMkt, _⟩ := perc_requireNonDup_ok ha2; subst a2
  obtain ⟨_, a3, ha3, k⟩ := bind_ok_elim k; have ⟨ndPfl, _⟩ := perc_requireNonDup_ok ha3; subst a3
  obtain ⟨_, a4, ha4, k⟩ := bind_ok_elim k; have ⟨ndLT, _⟩ := perc_requireNonDup_ok ha4; subst a4
  obtain ⟨_, a5, ha5, k⟩ := bind_ok_elim k; have ⟨ndMint, _⟩ := perc_requireNonDup_ok ha5; subst a5
  obtain ⟨_, a6, ha6, k⟩ := bind_ok_elim k; have ⟨ndVp, _⟩ := perc_requireNonDup_ok ha6; subst a6
  obtain ⟨_, a7, ha7, k⟩ := bind_ok_elim k; have ⟨ndTok, _⟩ := perc_requireNonDup_ok ha7; subst a7
  obtain ⟨mode, a8, ha8, k⟩ := bind_ok_elim k
  have ⟨hModeEqS, hsa8⟩ : mode = (if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0) ∧ a8 = s := by
    unfold Program.loadOptU8 at ha8
    by_cases hc : ix.len > 1
    · simp only [hc, ↓reduceIte] at ha8 ⊢; have ⟨hv, hs⟩ := UserSecurity.loadU8_ok_pure ha8; exact ⟨hv, hs⟩
    · simp only [hc, ↓reduceIte, Pure.pure, SolanaM.pure] at ha8 ⊢; cases ha8; exact ⟨rfl, rfl⟩
  subst a8
  obtain ⟨_, a9, ha9, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha9; subst a9
  obtain ⟨reqQty, a10, ha10, k⟩ := bind_ok_elim k
  have hsa10 : a10 = s := by
    unfold Program.loadOptU64 at ha10
    by_cases hc : ix.len >= 2 + 8
    · simp only [hc, ↓reduceIte] at ha10; exact (UserSecurity.loadU64_ok_pure ha10).2
    · simp only [hc, ↓reduceIte] at ha10; cases ha10; rfl
  subst a10
  obtain ⟨_, a11, ha11, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure ha11; subst a11
  obtain ⟨_, a12, ha12, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure ha12; subst a12
  obtain ⟨_, a13, ha13, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure ha13; subst a13
  obtain ⟨_, a14, ha14, k⟩ := bind_ok_elim k; have ⟨_, _, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ha14; subst a14
  obtain ⟨_, a15, ha15, k⟩ := bind_ok_elim k; have ⟨_, _, hMktLen, hMktMag⟩ := UserSecurity.checkOwnedMagic_ok_pure ha15; subst a15
  obtain ⟨_, a16, ha16, k⟩ := bind_ok_elim k; have ⟨_, _, hPflLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ha16; subst a16
  obtain ⟨_, a17, ha17, k⟩ := bind_ok_elim k; have ⟨_, hMktDex⟩ := requireKeyEq_ok ha17; subst a17
  obtain ⟨_, a18, ha18, k⟩ := bind_ok_elim k; have ⟨_, hPflDex⟩ := requireKeyEq_ok ha18; subst a18
  obtain ⟨_, a19, ha19, k⟩ := bind_ok_elim k; have ⟨_, _, hVpKey, hTokKey⟩ := checkDexVaultAndMint_ok ha19; subst a19
  obtain ⟨_, a20, ha20, k⟩ := bind_ok_elim k; have ⟨_, hLTNeVpK⟩ := requireKeyNe_ok ha20; subst a20
  obtain ⟨mSt, a21, ha21, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure ha21; subst a21
  obtain ⟨_, a22, ha22, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha22; subst a22
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId h0).1 dex hRDex ndDex
  have ⟨hMktLo, hMktHi⟩ := (hWf n dex ix progId h0).1 mkt hRMkt ndMkt
  have ⟨hPflLo, hPflHi⟩ := (hWf n dex ix progId h0).1 pfl hRPfl ndPfl
  have ⟨hLTLo, hLTHi⟩ := (hWf n dex ix progId h0).1 liqTok hRLT ndLT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId h0).1 mint hRMint ndMint
  have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId h0).1 vaultPda hRVp ndVp
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId h0).1 tokProg hRTok ndTok
  have hDD := dataPtr_toNat (a := dex) (by omega)
  have hMD := dataPtr_toNat (a := mkt) (by omega)
  have hPD := dataPtr_toNat (a := pfl) (by omega)
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [hDD]; rw [hDexLen] at hDexHi; omega
  have hMNW : (AccountView.dataPtr mkt).toNat + 352 ≤ 2 ^ 64 := by rw [hMD]; rw [hMktLen] at hMktHi; have : MktOff.size.toNat = 416 := rfl; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hPD]; rw [hPflLen] at hPflHi; omega
  let R12 : UInt64 → Prop := fun x =>
    inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨
    inSpanNat (AccountView.dataPtr mkt) 352 x ∨
    inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x
  have hInD : ∀ x, inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → R12 x := fun _ h => Or.inl h
  have hInM : ∀ x, inSpanNat (AccountView.dataPtr mkt) 352 x → R12 x := fun _ h => Or.inr (Or.inl h)
  have hInP : ∀ x, inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x → R12 x := fun _ h => Or.inr (Or.inr h)
  -- Peel `getClockSlot` .. `liqFee` computation (100% `CpiFreeSpec R12`!):
  obtain ⟨curSlot, p1, hp1, k⟩ := bind_ok_elim k
  have hF1 := (cfs_getClockSlot (R := R12)).2 s curSlot p1 (by omega) hSpHi hp1
  obtain ⟨_, p2, hp2, k⟩ := bind_ok_elim k
  have hF2 := (cfs_checkOracleFresh (R := R12) (AccountView.dataPtr mkt) curSlot).2 p1 () p2 (Nat.zero_le _) (Nat.le_trans hF1.2.2.1 hSpHi) hp2
  obtain ⟨mid, p3, hp3, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hp3; subst p3
  obtain ⟨slotIdx, p4, hp4, k⟩ := bind_ok_elim k
  have hF4 := (cfs_findLegLoop (R := R12) (AccountView.dataPtr pfl) mid 8 0 (by decide)).2 p2 slotIdx p4 (Nat.zero_le _) (Nat.le_trans hF2.2.2.1 (Nat.le_trans hF1.2.2.1 hSpHi)) hp4
  obtain ⟨_, p5, hp5, k⟩ := bind_ok_elim k; have ⟨hSlotB, _⟩ := UserSecurity.require_ok_elim hp5; subst p5
  have hSlotLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotB)
  have ⟨hLegNW, hLegInP⟩ := legPtrAt_in_pfl_op12 hPNW hSlotLt
  have hInLeg : ∀ x, inSpanNat (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) PflOff.legStride.toNat x → R12 x := fun x hx => hInP x (hLegInP x hx)
  obtain ⟨_, p6, hp6, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := requireKeyEq_ok hp6; subst p6
  obtain ⟨side, p7, hp7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hp7; subst p7
  obtain ⟨rawB, p8, hp8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hp8; subst p8
  obtain ⟨_, p9, hp9, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim hp9; subst p9
  have hSp4Hi : p4.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF4.2.2.1 (Nat.le_trans hF2.2.2.1 (Nat.le_trans hF1.2.2.1 hSpHi))
  have hSp4Lo : 3900 ≤ p4.stackSp.toNat := by have := hF1.2.2.2.1; have := hF2.2.2.2.1; have := hF4.2.2.2.1; omega
  obtain ⟨shortfall, p10, hp10, k⟩ := bind_ok_elim k
  have hCfsSettle := cfs_settleAndRefreshLeg_in (R := R12) (dData := AccountView.dataPtr dex) (mData := AccountView.dataPtr mkt) (fData := AccountView.dataPtr pfl) (slotIdx := slotIdx) (curSlot := curSlot) false true hDNW hMNW hPNW hSlotLt hInD hInM hInP
  have hF10 := hCfsSettle.2 p4 shortfall p10 (by omega) hSp4Hi hp10
  obtain ⟨freeCap, p11, hp11, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hp11; subst p11
  obtain ⟨legLock, p12, hp12, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hp12; subst p12
  obtain ⟨legMm, p13, hp13, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hp13; subst p13
  obtain ⟨posPnl, p14, hp14, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hp14; subst p14
  have hSp10Hi : p10.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF10.2.2.1 hSp4Hi
  have hSp10Lo : 3800 ≤ p10.stackSp.toNat := by have := hF10.2.2.2.1; omega
  obtain ⟨mktArr, p15, hp15, k⟩ := bind_ok_elim k
  have hAl8 : ((8 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 8 := by decide
  have ⟨hArrEq, hp15Eq⟩ : mktArr = p10.stackSp - 8 ∧ p15 = { p10 with stackSp := p10.stackSp - 8 } := by
    unfold stackAlloc rawStackAlloc at hp15; rw [hAl8] at hp15; cases hp15; exact ⟨rfl, rfl⟩
  have hSub8 : (p10.stackSp - 8).toNat = p10.stackSp.toNat - 8 :=
    u64_sub_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hC15 : p15.cpiHandler = p10.cpiHandler := by rw [hp15Eq]
  have hP15 : p15.callerProgramId = p10.callerProgramId := by rw [hp15Eq]
  have hLe15 : p15.stackSp.toNat ≤ p10.stackSp.toNat := by rw [hp15Eq]; dsimp only; rw [hSub8]; omega
  have hM15 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x → p15.mem x = p10.mem x := fun _ _ _ => by rw [hp15Eq]
  have hSM : STACK_MEM_HI.toNat + 1024 < ACC_MEM_LO.toNat := by decide
  have hStArr : CpiFreeSpec R12 0 (storeU64 mktArr 0 mkt) :=
    cfs_storeU64_stack (base := mktArr) (off := 0) (v := mkt) (by rw [hArrEq, hSub8]; have : (0 : UInt64).toNat = 0 := rfl; omega)
  obtain ⟨_, p16, hp16, k⟩ := bind_ok_elim k
  have hF16 := hStArr.2 p15 () p16 (Nat.zero_le _) (Nat.le_trans hLe15 hSp10Hi) hp16
  -- Peel `let (trailStart, trailCnt) ← if mode == 1 then ... else ...` join point cleanly:
  have hPeelTr12 : ∀ (jp : UInt64 × UInt64 → SolanaM Unit),
      (if (mode == 1) = true then
          (do SolanaM.require (n >= 9) Err.notEnoughAccountKeys
              let lpTmp ← AccountView.nextCursor tokProg
              let loTmp ← AccountView.nextCursor lpTmp
              let tc := if n > 9 then n - 9 else 0
              let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure 0
              let r ← pure (ts, tc)
              jp r)
        else
          (do let tc := if n > 7 then n - 7 else 0
              let ts ← if tc > 0 then AccountView.nextCursor tokProg else pure 0
              let r ← pure (ts, tc)
              jp r)) p16 = .ok () s' →
      ∃ (trailStart trailCnt : UInt64),
        jp (trailStart, trailCnt) p16 = .ok () s' ∧
        (∀ hCpi2, jp (trailStart, trailCnt) { p16 with cpiHandler := hCpi2 } = .ok () { s' with cpiHandler := hCpi2 } →
          (if (mode == 1) = true then
              (do SolanaM.require (n >= 9) Err.notEnoughAccountKeys
                  let lpTmp ← AccountView.nextCursor tokProg
                  let loTmp ← AccountView.nextCursor lpTmp
                  let tc := if n > 9 then n - 9 else 0
                  let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure 0
                  let r ← pure (ts, tc)
                  jp r)
            else
              (do let tc := if n > 7 then n - 7 else 0
                  let ts ← if tc > 0 then AccountView.nextCursor tokProg else pure 0
                  let r ← pure (ts, tc)
                  jp r)) { p16 with cpiHandler := hCpi2 } = .ok () { s' with cpiHandler := hCpi2 }) := by
    intro jp hIf
    by_cases hM1 : (mode == 1) = true
    · simp only [hM1, ↓reduceIte] at hIf
      obtain ⟨_, q1, hq1, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim hq1; subst q1
      obtain ⟨lpTmp, q2, hq2, hIf⟩ := bind_ok_elim hIf; have _ := UserSecurity.nextCursor_ok_pure hq2; subst q2
      obtain ⟨loTmp, q3, hq3, hIf⟩ := bind_ok_elim hIf; have _ := UserSecurity.nextCursor_ok_pure hq3; subst q3
      by_cases hTc : (if n > 9 then n - 9 else 0) > 0
      · simp only [hTc, ↓reduceIte] at hIf
        obtain ⟨ts, q4, hq4, hIf⟩ := bind_ok_elim hIf; have _ := UserSecurity.nextCursor_ok_pure hq4; subst q4
        obtain ⟨r, q5, hq5, kJp⟩ := bind_ok_elim hIf; cases hq5
        refine ⟨ts, if n > 9 then n - 9 else 0, kJp, fun hCpi2 hJp2 => ?_⟩
        simp only [hM1, ↓reduceIte]
        refine bind_ok_intro (cpiFree_require _ _ hCpi2 p16 p16 () hq1) ?_
        refine bind_ok_intro ((cfs_nextCursor (R := fun _ => False) tokProg).1 hCpi2 p16 p16 lpTmp hq2) ?_
        refine bind_ok_intro ((cfs_nextCursor (R := fun _ => False) lpTmp).1 hCpi2 p16 p16 loTmp hq3) ?_
        simp only [hTc, ↓reduceIte]
        refine bind_ok_intro ((cfs_nextCursor (R := fun _ => False) loTmp).1 hCpi2 p16 p16 ts hq4) ?_
        exact bind_ok_intro rfl hJp2
      · simp only [hTc, ↓reduceIte] at hIf
        obtain ⟨ts, q4, hq4, hIf⟩ := bind_ok_elim hIf; cases hq4
        obtain ⟨r, q5, hq5, kJp⟩ := bind_ok_elim hIf; cases hq5
        refine ⟨0, if n > 9 then n - 9 else 0, kJp, fun hCpi2 hJp2 => ?_⟩
        simp only [hM1, ↓reduceIte]
        refine bind_ok_intro (cpiFree_require _ _ hCpi2 p16 p16 () hq1) ?_
        refine bind_ok_intro ((cfs_nextCursor (R := fun _ => False) tokProg).1 hCpi2 p16 p16 lpTmp hq2) ?_
        refine bind_ok_intro ((cfs_nextCursor (R := fun _ => False) lpTmp).1 hCpi2 p16 p16 loTmp hq3) ?_
        simp only [hTc, ↓reduceIte]
        refine bind_ok_intro rfl (bind_ok_intro rfl hJp2)
    · simp only [hM1, Bool.false_eq_true, ↓reduceIte] at hIf
      by_cases hTc : (if n > 7 then n - 7 else 0) > 0
      · simp only [hTc, ↓reduceIte] at hIf
        obtain ⟨ts, q4, hq4, hIf⟩ := bind_ok_elim hIf; have _ := UserSecurity.nextCursor_ok_pure hq4; subst q4
        obtain ⟨r, q5, hq5, kJp⟩ := bind_ok_elim hIf; cases hq5
        refine ⟨ts, if n > 7 then n - 7 else 0, kJp, fun hCpi2 hJp2 => ?_⟩
        simp only [hM1, Bool.false_eq_true, ↓reduceIte, hTc]
        refine bind_ok_intro ((cfs_nextCursor (R := fun _ => False) tokProg).1 hCpi2 p16 p16 ts hq4) ?_
        exact bind_ok_intro rfl hJp2
      · simp only [hTc, ↓reduceIte] at hIf
        obtain ⟨ts, q4, hq4, hIf⟩ := bind_ok_elim hIf; cases hq4
        obtain ⟨r, q5, hq5, kJp⟩ := bind_ok_elim hIf; cases hq5
        refine ⟨0, if n > 7 then n - 7 else 0, kJp, fun hCpi2 hJp2 => ?_⟩
        simp only [hM1, Bool.false_eq_true, ↓reduceIte, hTc]
        exact bind_ok_intro rfl (bind_ok_intro rfl hJp2)
  obtain ⟨trailStart, trailCnt, k, hSwapTr12⟩ := hPeelTr12 _ k
  have hSp16Hi : p16.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF16.2.2.1 (Nat.le_trans hLe15 hSp10Hi)
  have hSp16Lo : 3700 ≤ p16.stackSp.toNat := by have := hF16.2.2.2.1; rw [hp15Eq] at this; dsimp only at this; rw [hSub8] at this; omega
  obtain ⟨freshCtx, p18, hp18, k⟩ := bind_ok_elim k
  have hAl40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  have ⟨hCtxEq, hp18Eq⟩ : freshCtx = p16.stackSp - 40 ∧ p18 = { p16 with stackSp := p16.stackSp - 40 } := by
    unfold stackAlloc rawStackAlloc at hp18; rw [hAl40] at hp18; cases hp18; exact ⟨rfl, rfl⟩
  have hSub40 : (p16.stackSp - 40).toNat = p16.stackSp.toNat - 40 :=
    u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hC18 : p18.cpiHandler = p16.cpiHandler := by rw [hp18Eq]
  have hP18 : p18.callerProgramId = p16.callerProgramId := by rw [hp18Eq]
  have hLe18 : p18.stackSp.toNat ≤ p16.stackSp.toNat := by rw [hp18Eq]; dsimp only; rw [hSub40]; omega
  have hM18 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x → p18.mem x = p16.mem x := fun _ _ _ => by rw [hp18Eq]
  have hSp18Hi : p18.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hLe18 hSp16Hi
  have hStCtx : ∀ (off v : UInt64), off.toNat + 8 ≤ 40 → CpiFreeSpec R12 0 (storeU64 freshCtx off v) := fun off v hf =>
    cfs_storeU64_stack (base := freshCtx) (off := off) (v := v) (by rw [hCtxEq, hSub40]; omega)
  obtain ⟨_, p19, hp19, k⟩ := bind_ok_elim k; have hF19 := (hStCtx 0 progId (by decide)).2 p18 () p19 (Nat.zero_le _) hSp18Hi hp19
  obtain ⟨_, p20, hp20, k⟩ := bind_ok_elim k; have hF20 := (hStCtx 8 mktArr (by decide)).2 p19 () p20 (Nat.zero_le _) (Nat.le_trans hF19.2.2.1 hSp18Hi) hp20
  obtain ⟨_, p21, hp21, k⟩ := bind_ok_elim k; have hF21 := (hStCtx 16 1 (by decide)).2 p20 () p21 (Nat.zero_le _) (Nat.le_trans hF20.2.2.1 (Nat.le_trans hF19.2.2.1 hSp18Hi)) hp21
  obtain ⟨_, p22, hp22, k⟩ := bind_ok_elim k; have hF22 := (hStCtx 24 trailStart (by decide)).2 p21 () p22 (Nat.zero_le _) (Nat.le_trans hF21.2.2.1 (Nat.le_trans hF20.2.2.1 (Nat.le_trans hF19.2.2.1 hSp18Hi))) hp22
  obtain ⟨_, p23, hp23, k⟩ := bind_ok_elim k; have hF23 := (hStCtx 32 trailCnt (by decide)).2 p22 () p23 (Nat.zero_le _) (Nat.le_trans hF22.2.2.1 (Nat.le_trans hF21.2.2.1 (Nat.le_trans hF20.2.2.1 (Nat.le_trans hF19.2.2.1 hSp18Hi)))) hp23
  have hSp23Hi : p23.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF23.2.2.1 (Nat.le_trans hF22.2.2.1 (Nat.le_trans hF21.2.2.1 (Nat.le_trans hF20.2.2.1 (Nat.le_trans hF19.2.2.1 hSp18Hi))))
  have hSp23Lo : 3600 ≤ p23.stackSp.toNat := by
    have h19 := hF19.2.2.2.1; rw [hp18Eq] at h19; dsimp only at h19; rw [hSub40] at h19
    have := hF20.2.2.2.1; have := hF21.2.2.2.1; have := hF22.2.2.2.1; have := hF23.2.2.2.1; omega
  obtain ⟨_, p24, hp24, k⟩ := bind_ok_elim k
  have hF24 := (cfs_checkAllLegsFreshLoop (R := R12) (AccountView.dataPtr pfl) freshCtx curSlot false 8 0 (by decide)).2 p23 () p24 (by omega) hSp23Hi hp24
  obtain ⟨availCap, p25, hp25, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkedAdd64_ok_pure hp25; subst p25
  obtain ⟨eq, p26, hp26, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkedAdd64_ok_pure hp26; subst p26
  obtain ⟨_, p27, hp27, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim hp27; subst p27
  obtain ⟨markP, p28, hp28, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hp28; subst p28
  obtain ⟨adlSide, p29, hp29, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hp29; subst p29
  have hSp24Hi : p24.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF24.2.2.1 hSp23Hi
  have hSp24Lo : 3300 ≤ p24.stackSp.toNat := by have := hF24.2.2.2.1; omega
  obtain ⟨closeEff, p30, hp30, k⟩ := bind_ok_elim k; have hF30 := (cfs_mulDiv64 (R := R12) _ _ _).2 p24 closeEff p30 (by omega) hSp24Hi hp30
  obtain ⟨notional, p31, hp31, k⟩ := bind_ok_elim k; have hF31 := (cfs_mulDiv64Ceil (R := R12) _ _ _).2 p30 notional p31 (by have := hF30.2.2.2.1; omega) (Nat.le_trans hF30.2.2.1 hSp24Hi) hp31
  obtain ⟨lfb, p32, hp32, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hp32; subst p32
  obtain ⟨maxFee, p33, hp33, k⟩ := bind_ok_elim k; have hF33 := (cfs_mulDiv64 (R := R12) _ _ _).2 p31 maxFee p33 (by have := hF30.2.2.2.1; have := hF31.2.2.2.1; omega) (Nat.le_trans hF31.2.2.1 (Nat.le_trans hF30.2.2.1 hSp24Hi)) hp33
  have hSp33Hi : p33.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF33.2.2.1 (Nat.le_trans hF31.2.2.1 (Nat.le_trans hF30.2.2.1 hSp24Hi))
  have hSp33Lo : 3200 ≤ p33.stackSp.toNat := by have := hF30.2.2.2.1; have := hF31.2.2.2.1; have := hF33.2.2.2.1; omega
  -- Peel `if remRaw > 0` join point cleanly:
  let rawClose := if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB else reqQty
  let remRaw := rawB - rawClose
  let deficit := if legMm > eq then legMm - eq else 0
  let feeFloor := maxFee >>> 2
  let targetFee := if shortfall > 0 then maxFee else let g := if deficit > feeFloor then deficit else feeFloor; if g < maxFee then g else maxFee
  let liqFee := if targetFee < availCap then targetFee else availCap
  have hPeelRem : ∀ (rRaw lFee : UInt64) (jp : Unit → SolanaM Unit),
      (if rRaw > 0 then
          (do let minMm ← loadU64 (AccountView.dataPtr mkt) MktOff.minMm
              let mmBps ← loadU64 (AccountView.dataPtr mkt) MktOff.mmBps
              let remEff ← mulDiv64 rRaw adlSide ADL_ONE
              let remMm ← Program.computeMarginWithFloor remEff markP mmBps minMm
              let postAvail := availCap - lFee
              let postEq ← checkedAdd64 postAvail posPnl
              let r ← SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
              jp r)
        else jp ()) p33 = .ok () s' →
      ∃ p34 : SvmState,
        p34.cpiHandler = p33.cpiHandler ∧ p34.callerProgramId = p33.callerProgramId ∧
        3000 ≤ p34.stackSp.toNat ∧ p34.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → p34.mem x = p33.mem x) ∧
        jp () p34 = .ok () s' ∧
        (∀ h2, jp () { p34 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } →
          (if rRaw > 0 then
              (do let minMm ← loadU64 (AccountView.dataPtr mkt) MktOff.minMm
                  let mmBps ← loadU64 (AccountView.dataPtr mkt) MktOff.mmBps
                  let remEff ← mulDiv64 rRaw adlSide ADL_ONE
                  let remMm ← Program.computeMarginWithFloor remEff markP mmBps minMm
                  let postAvail := availCap - lFee
                  let postEq ← checkedAdd64 postAvail posPnl
                  let r ← SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
                  jp r)
            else jp ()) { p33 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) := by
    intro rRaw lFee jp hIf
    by_cases hRem : rRaw > 0
    · simp only [hRem, ↓reduceIte] at hIf
      obtain ⟨minMm, b1, hb1, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb1; subst b1
      obtain ⟨mmBps, b2, hb2, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb2; subst b2
      obtain ⟨remEff, b3, hb3, hIf⟩ := bind_ok_elim hIf
      have hB3 := (cfs_mulDiv64 (R := fun _ => False) rRaw adlSide ADL_ONE).2 p33 remEff b3 (by omega) hSp33Hi hb3
      obtain ⟨remMm, b4, hb4, hIf⟩ := bind_ok_elim hIf
      have hB4 := (cfs_computeMarginWithFloor (R := fun _ => False) remEff markP mmBps minMm).2 b3 remMm b4 (by have := hB3.2.2.2.1; omega) (Nat.le_trans hB3.2.2.1 hSp33Hi) hb4
      obtain ⟨postEq, b5, hb5, hIf⟩ := bind_ok_elim hIf; have ⟨_, _, _, _⟩ := UserSecurity.checkedAdd64_ok_pure hb5; subst b5
      obtain ⟨_, b6, hb6, kJp⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb6; subst b6
      refine ⟨b4, hB4.1.trans hB3.1, hB4.2.1.trans hB3.2.1, by have := hB3.2.2.2.1; have := hB4.2.2.2.1; omega,
        Nat.le_trans hB4.2.2.1 (Nat.le_trans hB3.2.2.1 hSp33Hi),
        fun x hx => (hB4.2.2.2.2 x hx id).trans (hB3.2.2.2.2 x hx id), kJp, fun h2 hJp2 => ?_⟩
      simp only [hRem, ↓reduceIte]
      refine bind_ok_intro (cpiFree_loadU64 _ _ h2 p33 p33 minMm hb1) ?_
      refine bind_ok_intro (cpiFree_loadU64 _ _ h2 p33 p33 mmBps hb2) ?_
      refine bind_ok_intro ((cfs_mulDiv64 (R := fun _ => False) rRaw adlSide ADL_ONE).1 h2 p33 b3 remEff hb3) ?_
      refine bind_ok_intro ((cfs_computeMarginWithFloor (R := fun _ => False) remEff markP mmBps minMm).1 h2 b3 b4 remMm hb4) ?_
      refine bind_ok_intro ((cfs_checkedAdd64 (R := fun _ => False) _ _).1 h2 b4 b4 postEq hb5) ?_
      exact bind_ok_intro (cpiFree_require _ _ h2 b4 b4 () hb6) hJp2
    · simp only [hRem, ↓reduceIte] at hIf
      refine ⟨p33, rfl, rfl, by omega, hSp33Hi, fun _ _ => rfl, hIf, fun h2 hJp2 => ?_⟩
      simp only [hRem, ↓reduceIte]; exact hJp2
  obtain ⟨p34, hCpi34, hCall34, hSp34Lo, hSp34Hi, hMem34, k34, hSwapRem⟩ := hPeelRem remRaw liqFee _ k
  -- Summarize `s → p34` prefix!
  have hCpi34S : p34.cpiHandler = defaultCpiHandler := by
    rw [hCpi34, hF33.1, hF31.1, hF30.1, hF24.1, hF23.1, hF22.1, hF21.1, hF20.1, hF19.1, hC18, hF16.1, hC15, hF10.1, hF4.1, hF2.1, hF1.1, hCpi]
  have hCall34S : p34.callerProgramId = s.callerProgramId := by
    rw [hCall34, hF33.2.1, hF31.2.1, hF30.2.1, hF24.2.1, hF23.2.1, hF22.2.1, hF21.2.1, hF20.2.1, hF19.2.1, hP18, hF16.2.1, hP15, hF10.2.1, hF4.2.1, hF2.2.1, hF1.2.1]
  have hMem34S : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x → p34.mem x = s.mem x := fun x hx hNR => by
    rw [hMem34 x hx, hF33.2.2.2.2 x hx hNR, hF31.2.2.2.2 x hx hNR, hF30.2.2.2.2 x hx hNR,
        hF24.2.2.2.2 x hx hNR, hF23.2.2.2.2 x hx hNR, hF22.2.2.2.2 x hx hNR, hF21.2.2.2.2 x hx hNR,
        hF20.2.2.2.2 x hx hNR, hF19.2.2.2.2 x hx hNR, hM18 x hx hNR,
        hF16.2.2.2.2 x hx hNR, hM15 x hx hNR, hF10.2.2.2.2 x hx hNR, hF4.2.2.2.2 x hx hNR,
        hF2.2.2.2.2 x hx hNR, hF1.2.2.2.2 x hx hNR]
  -- Delegate the suffix AFTER `if liqFee > 0` to standalone `op12_suffix_spec`!
  have hSuffix : ∀ (sA : SvmState),
      1024 ≤ sA.stackSp.toNat → sA.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x →
        ¬ inSpan (AccountView.dataPtr vaultPda + 64) 65 x →
        ¬ inSpan (AccountView.dataPtr liqTok + 64) 8 x →
        ¬ inSpan (vaultPda + 72) 8 x → ¬ inSpan (liqTok + 72) 8 x →
        sA.mem x = s.mem x) →
      op12SuffixBody dex mkt pfl tokProg progId n mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx mode side sA = .ok () s' →
      ∃ mLiqPfl : Option AccountView,
        (∀ lp, mLiqPfl = some lp →
          UserSecurity.AccInTx n dex s lp ∧ s.mem lp = ABI.nonDupMarker ∧
          s.readU64 (lp + ABI.accDataLenOffset) = PflOff.size ∧
          LeanSVM.Verify.readPubkey s (AccountView.dataPtr lp + PflOff.dex) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr dex)) ∧
        (mode = 1 → ∃ lp lo, mLiqPfl = some lp ∧ UserSecurity.CursorReachableN dex s 7 lp ∧
          AccountView.nextCursor lp s = .ok lo s ∧ s.mem lp = ABI.nonDupMarker ∧ s.mem lo = ABI.nonDupMarker) ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x →
          (∀ lp, mLiqPfl = some lp → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x) →
          s'.mem x = sA.mem x) ∧
        (∀ lp, mLiqPfl = some lp → liqTok ≠ lp → ∀ x, inSpanNat liqTok 253 x → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x) ∧
        (∀ h2, op12SuffixBody dex mkt pfl tokProg progId n mid slotIdx curSlot rawClose remRaw liqFee shortfall freshCtx mode side { sA with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) :=
    fun sA hALo hAHi hAMem hTail =>
      op12_suffix_spec (mint := mint) hWf hSlotDisj h0 h2 h3 h4 h5 h6 h7 hRDex hRMkt hRPfl hRLT hRVp hRTok
        ndDex ndMkt ndPfl ndLT ndVp ndTok hDexLen hMktLen hPflLen hSlotLt hALo hAHi hAMem hTail
  -- Helper: replay prefix `s → p34` under any `h2`:
  have hReplay34 : ∀ (h2 : UserSecurity.CpiHandler),
      op12FeeAndSuffixBody dex mkt pfl liqTok mint vaultPda tokProg progId n mid slotIdx curSlot
        freeCap legLock rawClose remRaw liqFee shortfall freshCtx mode side
        { p34 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } →
      Program.handleLiquidate input { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } := by
    intro hCpi2 hRest
    unfold op12FeeAndSuffixBody op12SuffixBody at hRest
    unfold Program.handleLiquidate
    refine bind_ok_intro ((cfs_parseIxOnly (R := fun _ => False) input).1 hCpi2 s s _ h0) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () h1) ?_
    refine bind_ok_intro ((cfs_nextCursor (R := fun _ => False) dex).1 hCpi2 s s mkt h2) ?_
    refine bind_ok_intro ((cfs_nextCursor (R := fun _ => False) mkt).1 hCpi2 s s pfl h3) ?_
    refine bind_ok_intro ((cfs_nextCursor (R := fun _ => False) pfl).1 hCpi2 s s liqTok h4) ?_
    refine bind_ok_intro ((cfs_nextCursor (R := fun _ => False) liqTok).1 hCpi2 s s mint h5) ?_
    refine bind_ok_intro ((cfs_nextCursor (R := fun _ => False) mint).1 hCpi2 s s vaultPda h6) ?_
    refine bind_ok_intro ((cfs_nextCursor (R := fun _ => False) vaultPda).1 hCpi2 s s tokProg h7) ?_
    refine bind_ok_intro ((cfs_requireNonDup (R := fun _ => False) dex).1 hCpi2 s s () ha1) ?_
    refine bind_ok_intro ((cfs_requireNonDup (R := fun _ => False) mkt).1 hCpi2 s s () ha2) ?_
    refine bind_ok_intro ((cfs_requireNonDup (R := fun _ => False) pfl).1 hCpi2 s s () ha3) ?_
    refine bind_ok_intro ((cfs_requireNonDup (R := fun _ => False) liqTok).1 hCpi2 s s () ha4) ?_
    refine bind_ok_intro ((cfs_requireNonDup (R := fun _ => False) mint).1 hCpi2 s s () ha5) ?_
    refine bind_ok_intro ((cfs_requireNonDup (R := fun _ => False) vaultPda).1 hCpi2 s s () ha6) ?_
    refine bind_ok_intro ((cfs_requireNonDup (R := fun _ => False) tokProg).1 hCpi2 s s () ha7) ?_
    refine bind_ok_intro ((cfs_loadOptU8 (R := fun _ => False) ix.ptr ix.len 1).1 hCpi2 s s mode ha8) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () ha9) ?_
    refine bind_ok_intro ((cfs_loadOptU64 (R := fun _ => False) ix.ptr ix.len 2).1 hCpi2 s s reqQty ha10) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) dex).1 hCpi2 s s () ha11) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) mkt).1 hCpi2 s s () ha12) ?_
    refine bind_ok_intro ((cfs_requireWritable (R := fun _ => False) pfl).1 hCpi2 s s () ha13) ?_
    refine bind_ok_intro ((cfs_checkOwnedMagic (R := fun _ => False) dex progId DexOff.size MAGIC_DEX).1 hCpi2 s s () ha14) ?_
    refine bind_ok_intro ((cfs_checkOwnedMagic (R := fun _ => False) mkt progId MktOff.size MAGIC_MARKET).1 hCpi2 s s () ha15) ?_
    refine bind_ok_intro ((cfs_checkOwnedMagic (R := fun _ => False) pfl progId PflOff.size MAGIC_PORTFOLIO).1 hCpi2 s s () ha16) ?_
    refine bind_ok_intro ((cfs_requireKeyEq (R := fun _ => False) _ _ _).1 hCpi2 s s () ha17) ?_
    refine bind_ok_intro ((cfs_requireKeyEq (R := fun _ => False) _ _ _).1 hCpi2 s s () ha18) ?_
    refine bind_ok_intro ((cfs_checkDexVaultAndMint (R := fun _ => False) _ _ _ _).1 hCpi2 s s () ha19) ?_
    refine bind_ok_intro ((cfs_requireKeyNe (R := fun _ => False) _ _ _).1 hCpi2 s s () ha20) ?_
    refine bind_ok_intro (cpiFree_loadU8 _ _ hCpi2 s s mSt ha21) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 s s () ha22) ?_
    refine bind_ok_intro ((cfs_getClockSlot (R := R12)).1 hCpi2 s p1 curSlot hp1) ?_
    refine bind_ok_intro ((cfs_checkOracleFresh (R := R12) (AccountView.dataPtr mkt) curSlot).1 hCpi2 p1 p2 () hp2) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 p2 p2 mid hp3) ?_
    refine bind_ok_intro ((cfs_findLegLoop (R := R12) (AccountView.dataPtr pfl) mid 8 0 (by decide)).1 hCpi2 p2 p4 slotIdx hp4) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 p4 p4 () hp5) ?_
    refine bind_ok_intro ((cfs_requireKeyEq (R := fun _ => False) _ _ _).1 hCpi2 p4 p4 () hp6) ?_
    refine bind_ok_intro (cpiFree_loadU8 _ _ hCpi2 p4 p4 side hp7) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 p4 p4 rawB hp8) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 p4 p4 () hp9) ?_
    refine bind_ok_intro (hCfsSettle.1 hCpi2 p4 p10 shortfall hp10) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 p10 p10 freeCap hp11) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 p10 p10 legLock hp12) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 p10 p10 legMm hp13) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 p10 p10 posPnl hp14) ?_
    refine bind_ok_intro (cpiFree_stackAlloc 8 hCpi2 p10 p15 mktArr hp15) ?_
    refine bind_ok_intro (hStArr.1 hCpi2 p15 p16 () hp16) ?_
    apply hSwapTr12 hCpi2
    refine bind_ok_intro (cpiFree_stackAlloc 40 hCpi2 p16 p18 freshCtx hp18) ?_
    refine bind_ok_intro ((hStCtx 0 progId (by decide)).1 hCpi2 p18 p19 () hp19) ?_
    refine bind_ok_intro ((hStCtx 8 mktArr (by decide)).1 hCpi2 p19 p20 () hp20) ?_
    refine bind_ok_intro ((hStCtx 16 1 (by decide)).1 hCpi2 p20 p21 () hp21) ?_
    refine bind_ok_intro ((hStCtx 24 trailStart (by decide)).1 hCpi2 p21 p22 () hp22) ?_
    refine bind_ok_intro ((hStCtx 32 trailCnt (by decide)).1 hCpi2 p22 p23 () hp23) ?_
    refine bind_ok_intro ((cfs_checkAllLegsFreshLoop (R := R12) (AccountView.dataPtr pfl) freshCtx curSlot false 8 0 (by decide)).1 hCpi2 p23 p24 () hp24) ?_
    refine bind_ok_intro ((cfs_checkedAdd64 (R := R12) _ _).1 hCpi2 p24 p24 availCap hp25) ?_
    refine bind_ok_intro ((cfs_checkedAdd64 (R := R12) _ _).1 hCpi2 p24 p24 eq hp26) ?_
    refine bind_ok_intro (cpiFree_require _ _ hCpi2 p24 p24 () hp27) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 p24 p24 markP hp28) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 p24 p24 adlSide hp29) ?_
    refine bind_ok_intro ((cfs_mulDiv64 (R := R12) _ _ _).1 hCpi2 p24 p30 closeEff hp30) ?_
    refine bind_ok_intro ((cfs_mulDiv64Ceil (R := R12) _ _ _).1 hCpi2 p30 p31 notional hp31) ?_
    refine bind_ok_intro (cpiFree_loadU64 _ _ hCpi2 p31 p31 lfb hp32) ?_
    refine bind_ok_intro ((cfs_mulDiv64 (R := R12) _ _ _).1 hCpi2 p31 p33 maxFee hp33) ?_
    exact hSwapRem hCpi2 hRest
  -- Fold `k34` into `op12FeeAndSuffixBody` so `liqFee` and `op12SuffixBody` stay compact:
  have hk34 : op12FeeAndSuffixBody dex mkt pfl liqTok mint vaultPda tokProg progId n mid slotIdx curSlot
      freeCap legLock rawClose remRaw liqFee shortfall freshCtx mode side p34 = .ok () s' := k34
  unfold op12FeeAndSuffixBody at hk34
  -- Now split on `liqFee > 0`:
  by_cases hFee : liqFee > 0
  · simp only [hFee, ↓reduceIte] at hk34
    -- Peel the `if feeFree > 0` and `if feeLock > 0` + 2 `subU64At` updates (all `CpiFreeSpec R12 0`!):
    let feeFree := if liqFee < freeCap then liqFee else freeCap
    let feeLock := liqFee - feeFree
    have hPeelFee : ∀ (jp : Unit → SolanaM Unit),
        (if feeFree > 0 then (do let r ← storeU64 (AccountView.dataPtr pfl) PflOff.capital (freeCap - feeFree); jp r) else jp ()) p34 = .ok () s' →
        ∃ f1 : SvmState, f1.cpiHandler = p34.cpiHandler ∧ f1.callerProgramId = p34.callerProgramId ∧
          f1.stackSp = p34.stackSp ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x → f1.mem x = p34.mem x) ∧
          jp () f1 = .ok () s' ∧
          (∀ h2, jp () { f1 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } →
            (if feeFree > 0 then (do let r ← storeU64 (AccountView.dataPtr pfl) PflOff.capital (freeCap - feeFree); jp r) else jp ()) { p34 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) := by
      intro jp hIf
      by_cases hFF : feeFree > 0
      · simp only [hFF, ↓reduceIte] at hIf
        obtain ⟨_, f1, hf1, kJp⟩ := bind_ok_elim hIf
        have hF := (cfs_storeU64_in (R := R12) (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) hInP).2 p34 () f1 (Nat.zero_le _) hSp34Hi hf1
        refine ⟨f1, hF.1, hF.2.1, UInt64.toNat_inj.mp (by have := hF.2.2.1; have := hF.2.2.2.1; omega), hF.2.2.2.2, kJp, fun h2 hJp2 => ?_⟩
        simp only [hFF, ↓reduceIte]; exact bind_ok_intro (cpiFree_storeU64 _ _ _ h2 p34 f1 () hf1) hJp2
      · simp only [hFF, ↓reduceIte] at hIf
        refine ⟨p34, rfl, rfl, rfl, fun _ _ _ => rfl, hIf, fun h2 hJp2 => ?_⟩
        simp only [hFF, ↓reduceIte]; exact hJp2
    obtain ⟨f1, hCpiF1, hCallF1, hSpF1, hMemF1, kF1, hSwapF1⟩ := hPeelFee _ hk34
    have hPeelLock : ∀ (jp : Unit → SolanaM Unit),
        (if feeLock > 0 then
            (do storeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.lockedMm (legLock - feeLock)
                let r ← subU64At (AccountView.dataPtr pfl) PflOff.totalLockedMm feeLock
                jp r)
          else jp ()) f1 = .ok () s' →
        ∃ f2 : SvmState, f2.cpiHandler = f1.cpiHandler ∧ f2.callerProgramId = f1.callerProgramId ∧
          f2.stackSp = f1.stackSp ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x → f2.mem x = f1.mem x) ∧
          jp () f2 = .ok () s' ∧
          (∀ h2, jp () { f2 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } →
            (if feeLock > 0 then
                (do storeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.lockedMm (legLock - feeLock)
                    let r ← subU64At (AccountView.dataPtr pfl) PflOff.totalLockedMm feeLock
                    jp r)
              else jp ()) { f1 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) := by
      intro jp hIf
      by_cases hFL : feeLock > 0
      · simp only [hFL, ↓reduceIte] at hIf
        obtain ⟨_, f1a, hf1a, hIf⟩ := bind_ok_elim hIf
        obtain ⟨_, f2, hf2, kJp⟩ := bind_ok_elim hIf
        have hC1 := cfs_storeU64_in (R := R12) (base := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) (off := LegOff.lockedMm) (v := legLock - feeLock) (sz := PflOff.legStride.toNat) hLegNW (by decide) hInLeg
        have hC2 := cfs_subU64At_in (R := R12) (base := AccountView.dataPtr pfl) (off := PflOff.totalLockedMm) (delta := feeLock) (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) hInP
        have q1 := hC1.2 f1 () f1a (Nat.zero_le _) (by rw [hSpF1]; exact hSp34Hi) hf1a
        have q2 := hC2.2 f1a () f2 (Nat.zero_le _) (Nat.le_trans q1.2.2.1 (by rw [hSpF1]; exact hSp34Hi)) hf2
        refine ⟨f2, q2.1.trans q1.1, q2.2.1.trans q1.2.1,
          UInt64.toNat_inj.mp (by have := q1.2.2.1; have := q1.2.2.2.1; have := q2.2.2.1; have := q2.2.2.2.1; omega),
          fun x hx hNR => (q2.2.2.2.2 x hx hNR).trans (q1.2.2.2.2 x hx hNR), kJp, fun h2 hJp2 => ?_⟩
        simp only [hFL, ↓reduceIte]; exact bind_ok_intro (hC1.1 h2 f1 f1a () hf1a) (bind_ok_intro (hC2.1 h2 f1a f2 () hf2) hJp2)
      · simp only [hFL, ↓reduceIte] at hIf
        refine ⟨f1, rfl, rfl, rfl, fun _ _ _ => rfl, hIf, fun h2 hJp2 => ?_⟩
        simp only [hFL, ↓reduceIte]; exact hJp2
    obtain ⟨f2, hCpiF2, hCallF2, hSpF2, hMemF2, kF2, hSwapF2⟩ := hPeelLock _ kF1
    obtain ⟨_, f3, hf3, kF2⟩ := bind_ok_elim kF2
    have hFF3 := (cfs_subU64At_in (R := R12) (sz := DexOff.size.toNat) hDNW (by decide) hInD).2 f2 () f3 (Nat.zero_le _) (by rw [hSpF2, hSpF1]; exact hSp34Hi) hf3
    obtain ⟨_, f4, hf4, kF2⟩ := bind_ok_elim kF2
    have hFF4 := (cfs_subU64At_in (R := R12) (sz := DexOff.size.toNat) hDNW (by decide) hInD).2 f3 () f4 (Nat.zero_le _) (Nat.le_trans hFF3.2.2.1 (by rw [hSpF2, hSpF1]; exact hSp34Hi)) hf4
    obtain ⟨dec, f5, hf5, kF2⟩ := bind_ok_elim kF2; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hf5; subst f5
    obtain ⟨bump, f6, hf6, kF2⟩ := bind_ok_elim kF2; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hf6; subst f6
    obtain ⟨_, sX, hX, kX⟩ := bind_ok_elim kF2
    have hCpiF4 : f4.cpiHandler = defaultCpiHandler := hFF4.1.trans (hFF3.1.trans (hCpiF2.trans (hCpiF1.trans hCpi34S)))
    have hCallF4 : f4.callerProgramId = s.callerProgramId := hFF4.2.1.trans (hFF3.2.1.trans (hCallF2.trans (hCallF1.trans hCall34S)))
    have hSpF4Hi : f4.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hFF4.2.2.1 (Nat.le_trans hFF3.2.2.1 (by rw [hSpF2, hSpF1]; exact hSp34Hi))
    have hSpF4Lo : 2500 ≤ f4.stackSp.toNat := by
      have h3 := hFF3.2.2.2.1; rw [hSpF2, hSpF1] at h3; have := hFF4.2.2.2.1; omega
    have hMemF4 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x → f4.mem x = s.mem x := fun x hx hNR => by
      rw [hFF4.2.2.2.2 x hx hNR, hFF3.2.2.2.2 x hx hNR, hMemF2 x hx hNR, hMemF1 x hx hNR, hMem34S x hx hNR]
    have hHdrNotR12 : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        ∀ x : UInt64, inSpanNat a 88 x → ¬ R12 x := fun a ha nda x hx hIn => by
      have ⟨_, hAHi⟩ := (hWf n dex ix progId h0).1 a ha nda
      have hOne : ∀ (b : AccountView) (hb : UserSecurity.AccInTx n dex s b) (ndb : s.mem b = ABI.nonDupMarker)
          (sz : UInt64) (hBLen : s.readU64 (b + ABI.accDataLenOffset) = sz), ¬ inSpanNat (AccountView.dataPtr b) sz.toNat x := fun b hb ndb sz hBLen hin => by
        have ⟨_, hBHi⟩ := (hWf n dex ix progId h0).1 b hb ndb
        have hBD := dataPtr_toNat (a := b) (by omega)
        unfold inSpanNat at hx hin; rw [hBD] at hin
        by_cases heq : a = b
        · subst heq; omega
        · have hDisj := ((hWf n dex ix progId h0).2 a b ha hb nda ndb heq).2; rw [hBLen] at hDisj; rcases hDisj with h1 | h2 <;> omega
      exact hIn.elim (hOne dex hRDex ndDex DexOff.size hDexLen) (fun h' => h'.elim (fun h352 => hOne mkt hRMkt ndMkt MktOff.size hMktLen (by unfold inSpanNat at h352 ⊢; have : MktOff.size.toNat = 416 := rfl; omega)) (hOne pfl hRPfl ndPfl PflOff.size hPflLen))
    have hKeyEq4 : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        LeanSVM.Verify.readPubkey f4 (AccountView.keyPtr a) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) := fun a ha nda => by
      have ⟨hLo, hHi⟩ := (hWf n dex ix progId h0).1 a ha nda
      have hK := keyPtr_toNat (a := a) (by omega)
      exact readPubkey_eq_of_mem_agree (by rw [hK]; omega) (by rw [hK]; omega) fun x hxLo hx =>
        hMemF4 x hxLo (hHdrNotR12 a ha nda x (by unfold inSpanNat at hx ⊢; rw [hK] at hx; omega))
    have hOwnEq4 : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        LeanSVM.Verify.readPubkey f4 (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey s (AccountView.ownerPtr a) := fun a ha nda => by
      have ⟨hLo, hHi⟩ := (hWf n dex ix progId h0).1 a ha nda
      have hO := ownerPtr_toNat (a := a) (by omega)
      exact readPubkey_eq_of_mem_agree (by rw [hO]; omega) (by rw [hO]; omega) fun x hxLo hx =>
        hMemF4 x hxLo (hHdrNotR12 a ha nda x (by unfold inSpanNat at hx ⊢; rw [hO] at hx; omega))
    have hDK := keyPtr_toNat (a := dex) (by omega)
    have hTokKey4 := (hKeyEq4 tokProg hRTok ndTok).trans hTokKey
    have hGen := defaultCpi_tokenTransferCheckedSigned_general_ok tokProg vaultPda mint liqTok vaultPda liqFee dec
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump f4 sX hCpiF4 (by omega) hSpF4Hi
      hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hLTLo (by omega) hVpLo (by omega)
      (by rw [hDK]; omega) (by rw [hDK]; omega) hTokKey4 hX
    have ⟨hVpOwnX, hLTOwnX⟩ := defaultCpi_tokenTransferCheckedSigned_post_owners tokProg vaultPda mint liqTok vaultPda liqFee dec
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump f4 sX hCpiF4 (by omega) hSpF4Hi
      hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hLTLo (by omega) hVpLo (by omega) hTokKey4
      (fun hne => by
        have hVp80 : (vaultPda + ABI.accDataLenOffset).toNat = vaultPda.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        have hLT80 : (liqTok + ABI.accDataLenOffset).toNat = liqTok.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        rw [readU64_eq_of_memEqRange (s2 := s) (by rw [hVp80]; omega) (fun x hx => hMemF4 x (by unfold inSpan at hx; rw [hVp80] at hx; omega) (hHdrNotR12 vaultPda hRVp ndVp x (by unfold inSpan at hx; unfold inSpanNat; rw [hVp80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))),
            readU64_eq_of_memEqRange (s2 := s) (by rw [hLT80]; omega) (fun x hx => hMemF4 x (by unfold inSpan at hx; rw [hLT80] at hx; omega) (hHdrNotR12 liqTok hRLT ndLT x (by unfold inSpan at hx; unfold inSpanNat; rw [hLT80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)))]
        exact (((hWf n dex ix progId h0).2 vaultPda liqTok hRVp hRLT ndVp ndLT hne).2).elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 10240) h)) (fun h => Or.inr (Nat.le_trans (Nat.le_add_right _ 10240) h))) hX
    have hHdrX := defaultCpi_tokenTransferCheckedSigned_hdr_preserved tokProg vaultPda mint liqTok vaultPda liqFee dec
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump f4 sX hCpiF4 (by omega) hSpF4Hi
      hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hLTLo (by omega) hVpLo (by omega) hTokKey4 hX
    have hSub448 : (f4.stackSp - 448).toNat = f4.stackSp.toNat - 448 :=
      u64_sub_toNat_noWrap (by have : (448 : UInt64).toNat = 448 := rfl; omega)
    obtain ⟨mLiqPfl, hLPInfo, hM1Info, hSufMem, hLPDisjLT, hSwapSuf⟩ := hSuffix sX
      (by rw [hGen.2.2.1, hSub448]; omega) (by rw [hGen.2.2.1, hSub448]; omega)
      (fun x hxLo hNR h1 h2 h3 h4 => (hHdrX x hxLo h1 h2 h3 h4).trans (hMemF4 x hxLo hNR)) kX
    have hPostOwn12 : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey sX (AccountView.ownerPtr a) := fun a ha nda => by
      have ⟨hALo, hAHi⟩ := (hWf n dex ix progId h0).1 a ha nda
      have hAO := ownerPtr_toNat (a := a) (by omega)
      exact readPubkey_eq_of_mem_agree (by rw [hAO]; omega) (by rw [hAO]; omega) fun x hxLo hx =>
        hSufMem x hxLo (hHdrNotR12 a ha nda x (by unfold inSpanNat at hx ⊢; rw [hAO] at hx; omega))
          fun lp hlp => by
            have ⟨hRLp, ndLp, hLpLen, _⟩ := hLPInfo lp hlp
            have ⟨_, hLpHi⟩ := (hWf n dex ix progId h0).1 lp hRLp ndLp
            have hLpD := dataPtr_toNat (a := lp) (by omega)
            intro hin; unfold inSpanNat at hx hin; rw [hAO] at hx; rw [hLpD] at hin
            by_cases heq : a = lp
            · subst heq; omega
            · have hDisj := ((hWf n dex ix progId h0).2 a lp ha hRLp nda ndLp heq).2; rw [hLpLen] at hDisj; rcases hDisj with d | d <;> omega
    have hVpNotR12 : vaultPda ≠ dex → vaultPda ≠ mkt → vaultPda ≠ pfl → ∀ x, inSpanNat vaultPda 253 x → ¬ R12 x :=
      fun hD hM hP x hx hIn => hIn.elim
        (not_inSpanNat_data_of_ne_acc hWf h0 hRVp hRDex ndVp ndDex hD hDexLen x hx)
        (fun h' => h'.elim (fun h352 => not_inSpanNat_data_of_ne_acc hWf h0 hRVp hRMkt ndVp ndMkt hM hMktLen x hx
            (by unfold inSpanNat at h352 ⊢; have : MktOff.size.toNat = 416 := rfl; omega))
          (not_inSpanNat_data_of_ne_acc hWf h0 hRVp hRPfl ndVp ndPfl hP hPflLen x hx))
    have hVpMem4 : vaultPda ≠ dex → vaultPda ≠ mkt → vaultPda ≠ pfl → ∀ x, inSpanNat vaultPda 253 x → f4.mem x = s.mem x :=
      fun hD hM hP x hx => hMemF4 x (by unfold inSpanNat at hx; omega) (hVpNotR12 hD hM hP x hx)
    have hVpD := dataPtr_toNat (a := vaultPda) (by omega)
    refine ⟨n, dex, mkt, pfl, liqTok, vaultPda, ix, progId, mLiqPfl, h0,
      hRDex, hRMkt, hRPfl, hRLT, hRVp, ndDex, ndMkt, ndPfl, ndLT, ndVp,
      hDexLen, hMktLen, hMktMag, hPflLen, hMktDex.symm, hPflDex.symm, hVpKey,
      hLPInfo, (fun h1 => hM1Info (hModeEqS.trans h1)), ?_, Or.inr ⟨(hOwnEq4 vaultPda hRVp ndVp).symm.trans hGen.2.2.2.1, (hOwnEq4 liqTok hRLT ndLT).symm.trans hGen.2.2.2.2.1,
        (hPostOwn12 vaultPda hRVp ndVp).trans hVpOwnX, (hPostOwn12 liqTok hRLT ndLT).trans hLTOwnX, ?_, ?_, ?_⟩⟩
    · intro dexKey vaultPdaKey hDexK hVpNat _ hVpDel hVpNeD hVpNeM hVpNeP
      let hCpi2 := safeSplCpiHandler dexKey vaultPdaKey
      change Program.handleLiquidate input { s with cpiHandler := hCpi2 } = .ok () { s' with cpiHandler := hCpi2 }
      have h109 : (AccountView.dataPtr vaultPda + 109).toNat = vaultPda.toNat + 197 := by
        rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (109 : UInt64).toNat = 109 := rfl; omega), hVpD]; rfl
      have h72 : (AccountView.dataPtr vaultPda + 72).toNat = vaultPda.toNat + 160 := by
        rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (72 : UInt64).toNat = 72 := rfl; omega), hVpD]; rfl
      have hVpNat4 : f4.readU32 (AccountView.dataPtr vaultPda + 109) = 0 := by
        rw [readU32_eq_of_mem_agree (s2 := s) (by rw [h109]; omega) (by rw [h109]; omega) fun x _ hx =>
          hVpMem4 hVpNeD hVpNeM hVpNeP x (by unfold inSpanNat at hx ⊢; rw [h109] at hx; omega)]
        exact hVpNat
      have hVpDel4 : f4.readU32 (AccountView.dataPtr vaultPda + 72) = 0 := by
        rw [readU32_eq_of_mem_agree (s2 := s) (by rw [h72]; omega) (by rw [h72]; omega) fun x _ hx =>
          hVpMem4 hVpNeD hVpNeM hVpNeP x (by unfold inSpanNat at hx ⊢; rw [h72] at hx; omega)]
        exact hVpDel
      have hLTNat4 := hGen.2.2.2.2.2.2.2.1.mp hVpNat4
      have hX2 := tokenTransferCheckedSigned_swap_to_safe dexKey vaultPdaKey tokProg vaultPda mint liqTok vaultPda liqFee dec
        TAG_DEX_VAULT (AccountView.keyPtr dex) bump f4 sX hCpiF4 (by omega) hSpF4Hi
        hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hLTLo (by omega) hVpLo (by omega)
        (by rw [hDK]; omega) (by rw [hDK]; omega) hTokKey4 hVpNat4 hLTNat4 hVpDel4
        (fun _ => (hKeyEq4 dex hRDex ndDex).trans hDexK)
        (fun hne => nonAlias_of_wf_mem hWf h0 hRVp hRLT ndVp ndLT hne (hKeyEq4 vaultPda hRVp ndVp) (hKeyEq4 liqTok hRLT ndLT)) hX
      have hX2' : CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump { f4 with cpiHandler := hCpi2 } =
          .ok () { sX with cpiHandler := hCpi2 } := hX2
      apply hReplay34 hCpi2
      unfold op12FeeAndSuffixBody; simp only [hFee, ↓reduceIte]
      apply hSwapF1 hCpi2; apply hSwapF2 hCpi2
      refine bind_ok_intro ((cfs_subU64At_in (R := R12) (sz := DexOff.size.toNat) hDNW (by decide) hInD).1 hCpi2 f2 f3 () hf3) ?_
      refine bind_ok_intro ((cfs_subU64At_in (R := R12) (sz := DexOff.size.toNat) hDNW (by decide) hInD).1 hCpi2 f3 f4 () hf4) ?_
      refine bind_ok_intro (cpiFree_loadU8 _ _ hCpi2 f4 f4 dec hf5) ?_
      refine bind_ok_intro (cpiFree_loadU8 _ _ hCpi2 f4 f4 bump hf6) ?_
      exact bind_ok_intro hX2' (hSwapSuf hCpi2)
    · intro percProgId dexKey vaultPdaKey vaultBump tcb hCaller hVpNeD hVpNeM hVpNeP hOwn hDel hSig
      have h32 : (AccountView.dataPtr vaultPda + 32).toNat = vaultPda.toNat + 120 := by
        rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (32 : UInt64).toNat = 32 := rfl; omega), hVpD]; rfl
      have h72 : (AccountView.dataPtr vaultPda + 72).toNat = vaultPda.toNat + 160 := by
        rw [u64_add_toNat_noWrap (by rw [hVpD]; have : (72 : UInt64).toNat = 72 := rfl; omega), hVpD]; rfl
      have h1 : (vaultPda + ABI.accIsSignerOffset).toNat = vaultPda.toNat + 1 := by
        rw [u64_add_toNat_noWrap (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)]; rfl
      rw [← hKeyEq4 dex hRDex ndDex]
      exact hGen.2.2.2.2.2.1 percProgId dexKey vaultPdaKey vaultBump tcb (hCallF4.trans hCaller) rfl
        (by rw [readPubkey_eq_of_mem_agree (s2 := s) (by rw [h32]; omega) (by rw [h32]; omega) fun x _ hx =>
              hVpMem4 hVpNeD hVpNeM hVpNeP x (by unfold inSpanNat at hx ⊢; rw [h32] at hx; omega)]; exact hOwn)
        (by rw [readU32_eq_of_mem_agree (s2 := s) (by rw [h72]; omega) (by rw [h72]; omega) fun x _ hx =>
              hVpMem4 hVpNeD hVpNeM hVpNeP x (by unfold inSpanNat at hx ⊢; rw [h72] at hx; omega)]; exact hDel)
        (by rw [hVpMem4 hVpNeD hVpNeM hVpNeP _ (by unfold inSpanNat; rw [h1]; omega)]; exact hSig)
    · intro x hxLo hND hNM hNP hNLP hNVp hNLT
      have hNR : ¬ R12 x := fun h => h.elim hND (fun h' => h'.elim hNM hNP)
      rw [hSufMem x hxLo hNR hNLP, hGen.2.2.2.2.2.2.1 x hxLo hNVp hNLT, hMemF4 x hxLo hNR]
    · intro hLTNat hLTNeD hLTNeM hLTNeP hLTNeLP
      have hLTNotR12 : ∀ x, inSpanNat liqTok 253 x → ¬ R12 x := fun x hx hIn => hIn.elim
        (not_inSpanNat_data_of_ne_acc hWf h0 hRLT hRDex ndLT ndDex hLTNeD hDexLen x hx)
        (fun h' => h'.elim (fun h352 => not_inSpanNat_data_of_ne_acc hWf h0 hRLT hRMkt ndLT ndMkt hLTNeM hMktLen x hx
            (by unfold inSpanNat at h352 ⊢; have : MktOff.size.toNat = 416 := rfl; omega))
          (not_inSpanNat_data_of_ne_acc hWf h0 hRLT hRPfl ndLT ndPfl hLTNeP hPflLen x hx))
      have hLTD := dataPtr_toNat (a := liqTok) (by omega)
      have hLT109 : f4.readU32 (AccountView.dataPtr liqTok + 109) = 0 := by
        have h109 : (AccountView.dataPtr liqTok + 109).toNat = liqTok.toNat + 197 := by
          rw [u64_add_toNat_noWrap (by rw [hLTD]; have : (109 : UInt64).toNat = 109 := rfl; omega), hLTD]; rfl
        rw [readU32_eq_of_mem_agree (s2 := s) (by rw [h109]; omega) (by rw [h109]; omega) fun x hxLo hx =>
          hMemF4 x hxLo (hLTNotR12 x (by unfold inSpanNat at hx ⊢; rw [h109] at hx; omega))]
        exact hLTNat
      have ⟨hBalLe, hLTM⟩ := hGen.2.2.2.2.2.2.2.2 hLT109
        (fun hne => nonAlias_of_wf_mem hWf h0 hRVp hRLT ndVp ndLT hne (hKeyEq4 vaultPda hRVp ndVp) (hKeyEq4 liqTok hRLT ndLT))
      have hBalPre := splBalance_eq_of_mem_agree (s1 := f4) (s2 := s) hLTLo (by omega) fun x hxLo hxLT => hMemF4 x hxLo (hLTNotR12 x hxLT)
      have hBalPost := splBalance_eq_of_mem_agree (s1 := s') (s2 := sX) hLTLo (by omega) fun x hxLo hxLT =>
        hSufMem x hxLo (hLTNotR12 x hxLT) (fun lp hlp => hLPDisjLT lp hlp (hLTNeLP lp hlp) x hxLT)
      have hLTNeVp : liqTok ≠ vaultPda := fun heq => hLTNeVpK (by rw [heq])
      have hNotVp : ∀ x, inSpanNat liqTok 253 x → ¬ inSpanNat vaultPda 253 x := fun x hxL hxV => by
        have hDisj := ((hWf n dex ix progId h0).2 liqTok vaultPda hRLT hRVp ndLT ndVp hLTNeVp).2
        unfold inSpanNat at hxL hxV; rcases hDisj with h1 | h2 <;> omega
      refine ⟨by rw [hBalPost, ← hBalPre]; exact hBalLe, fun x hxLT hNotAmt => ?_⟩
      rw [hSufMem x (by unfold inSpanNat at hxLT; omega) (hLTNotR12 x hxLT) (fun lp hlp => hLPDisjLT lp hlp (hLTNeLP lp hlp) x hxLT),
          hLTM x hxLT hNotAmt (Or.inr (hNotVp x hxLT)),
          hMemF4 x (by unfold inSpanNat at hxLT; omega) (hLTNotR12 x hxLT)]
  · -- `liqFee = 0` branch: ZERO CPI!
    simp only [hFee, ↓reduceIte] at hk34
    obtain ⟨mLiqPfl, hLPInfo, hM1Info, hSufMem, _, hSwapSuf⟩ := hSuffix p34 (by omega) hSp34Hi
      (fun x hxLo hNR _ _ _ _ => hMem34S x hxLo hNR) hk34
    refine ⟨n, dex, mkt, pfl, liqTok, vaultPda, ix, progId, mLiqPfl, h0,
      hRDex, hRMkt, hRPfl, hRLT, hRVp, ndDex, ndMkt, ndPfl, ndLT, ndVp,
      hDexLen, hMktLen, hMktMag, hPflLen, hMktDex.symm, hPflDex.symm, hVpKey,
      hLPInfo, (fun h1 => hM1Info (hModeEqS.trans h1)), ?_, Or.inl fun x hxLo hND hNM hNP hNLP => ?_⟩
    · intro dexKey vaultPdaKey _ _ _ _ _ _ _
      apply hReplay34 (safeSplCpiHandler dexKey vaultPdaKey)
      unfold op12FeeAndSuffixBody; simp only [hFee, ↓reduceIte]; exact hSwapSuf (safeSplCpiHandler dexKey vaultPdaKey)
    · have hNR : ¬ R12 x := fun h => h.elim hND (fun h' => h'.elim hNM hNP)
      rw [hSufMem x hxLo hNR hNLP, hMem34S x hxLo hNR]

end Percolator.Verify.ChainOp12Swap

