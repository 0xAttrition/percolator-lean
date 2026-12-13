/-
  Percolator.Verify.TypedWithdrawOpenMultiLeg -- Issue #110:
  constructive Op 7 collateral withdrawal from a live multi-leg portfolio. Every open leg
  sits on a live trailing market, and the requested amount keeps the post-withdrawal IM gate.
-/
import Percolator.Verify.TypedMultiMarketOutageExit
import Percolator.Verify.TypedLiqMultiLegExists
import Percolator.Verify.TypedWindDownLosingLeg
import LeanSVM.Verify.ConstructiveChainAuto

namespace Percolator.Verify.TypedWithdrawOpenMultiLeg

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify TxBuilderAuto TxForward WireAuto TxCommitFrame FrameAuto ConstructiveChainAuto
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedOutageExit Percolator.TypedAccounts Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownLosingLeg (nextCursor_of_hdrUnchanged)
open Percolator.Verify.TypedMultiMarketOutageExit (load_sideSel)

private theorem op7_core_withdraw_open_multiLeg {input : Ptr} {dex pfl owner destTok mint vaultPda tokProg :
  AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64} {trailStart trailCnt : Ptr} {s : SvmState}
    (hParse : parseStrict7Trail input PErr.aliasedAccounts s = .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg,
      trailStart, trailCnt, ix, progId) s)
    (hBase : s.cpiBaselineMem = none) (hLinked : s.linkedCalleeProgs = [])
    (hSlots : ∀ a ∈ [vaultPda, mint, destTok], CallerAccount s a)
    (hVD : spansDisjoint vaultPda 253 destTok 253)
    (hVM : spansDisjoint vaultPda 253 mint 170) (hDM : spansDisjoint destTok 253 mint 170)
    (hVaultCallerW : accCallerWritable s vaultPda = true) (hDestCallerW : accCallerWritable s destTok = true)
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSpLo : 1024 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hTxAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hCallerL :
    s.callerProgramId.length = 32) (hDexHi : STACK_MEM_HI.toNat ≤ dex.toNat) (hDexNW : dex.toNat + 88 +
    DexOff.size.toNat ≤ 2 ^ 64) (hPflHi : STACK_MEM_HI.toNat ≤ pfl.toNat) (hPflNW : pfl.toNat + 88 + PflOff.size.toNat
    ≤ 2 ^ 64) (hTokHi : STACK_MEM_HI.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hVaultHi :
    STACK_MEM_HI.toNat ≤ vaultPda.toNat) (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64) (hMintHi : STACK_MEM_HI.toNat ≤
    mint.toNat) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64) (hDestHi : STACK_MEM_HI.toNat ≤ destTok.toNat) (hDestNW :
    destTok.toNat + 88 + 165 < 2 ^ 64) (hDisjDP : spansDisjoint dex (88 + DexOff.size) pfl (88 + PflOff.size))
    (hDisjDV : spansDisjoint dex (88 + DexOff.size) vaultPda (88 + 165)) (hDisjDM : spansDisjoint dex (88 + DexOff.size)
    mint (88 + 82)) (hDisjDD : spansDisjoint dex (88 + DexOff.size) destTok (88 + 165)) (hDisjDT : spansDisjoint dex (88
    + DexOff.size) tokProg 88) (hDisjPV : spansDisjoint pfl (88 + PflOff.size) vaultPda (88 + 165)) (hDisjPM :
    spansDisjoint pfl (88 + PflOff.size) mint (88 + 82)) (hDisjPD : spansDisjoint pfl (88 + PflOff.size) destTok (88 +
    165)) (hDisjPT : spansDisjoint pfl (88 + PflOff.size) tokProg 88) (hDisjVD : spansDisjoint (AccountView.dataPtr
    vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8) (hIxLen : ix.len ≥ 9) (hAmtLoad : s.readU64 (ix.ptr + 1) =
    amount) (hAmtPos : amount > 0) (hOwnerSig : s.mem (owner + ABI.accIsSignerOffset) ≠ 0) (hDexWr : s.mem (dex +
    ABI.accIsWritableOffset) ≠ 0) (hPflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0) (_hVaultWr : s.mem (vaultPda +
    ABI.accIsWritableOffset) ≠ 0) (_hDestWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0) (hDexOwn : accOwner s dex =
    readPubkey s progId) (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size) (hDexMagic : s.readU32
    (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX) (hPflOwn : accOwner s pfl = readPubkey s progId) (hPflLen :
    s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size) (hPflMagic : s.readU32 (AccountView.dataPtr pfl +
    PflOff.magic) = MAGIC_PORTFOLIO) (hPflDex : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hPflOwner : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner)) (hTokND : s.mem tokProg =
    ABI.nonDupMarker) (hMintND : s.mem mint = ABI.nonDupMarker) (hVaultND : s.mem vaultPda = ABI.nonDupMarker) (hTokId :
    accKey s tokProg = splTokenProgId) (hDexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex +
    DexOff.quoteMint)) (hDexVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (hDestNeV : accKey s destTok ≠ accKey s vaultPda) (hMintNeD : accKey s mint ≠ accKey s destTok) (hSpAlign :
    s.stackSp.toNat % 8 = 0) (hTrailCnt : trailCnt > 0) (hLoop : ∀ (fc : Ptr) (sF0 : SvmState), fc.toNat =
      s.stackSp.toNat - 80 → (∀ x : UInt64,
    STACK_MEM_HI.toNat ≤ x.toNat → sF0.mem x = s.mem x) → sF0.readU64 (fc + 0) = progId → sF0.readU64 (fc + 8) = 0 →
    sF0.readU64 (fc + 16) = 0 → sF0.readU64 (fc + 24) = trailStart → sF0.readU64 (fc + 32) = trailCnt → sF0.stackSp
      = fc →
    sF0.cpiHandler = s.cpiHandler → sF0.callerProgramId = s.callerProgramId → sF0.txDataAllocated = s.txDataAllocated →
    sF0.callerSlotPrivileges = s.callerSlotPrivileges → sF0.cpiBaselineMem = s.cpiBaselineMem →
    sF0.linkedCalleeProgs = s.linkedCalleeProgs →
    ∃ sF : SvmState, Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) fc s.slot 0 true sF0 = .ok () sF ∧ 512
    ≤ sF.stackSp.toNat ∧ sF.stackSp.toNat ≤ fc.toNat ∧ (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sF.mem x = sF0.mem
    x) ∧ sF.cpiHandler = sF0.cpiHandler ∧ sF.callerProgramId = sF0.callerProgramId ∧ sF.txDataAllocated =
    sF0.txDataAllocated ∧ sF.callerSlotPrivileges = sF0.callerSlotPrivileges ∧
    sF.cpiBaselineMem = sF0.cpiBaselineMem ∧ sF.linkedCalleeProgs = sF0.linkedCalleeProgs) (hCapGe : amount.toNat ≤
      (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat)
    (hNoOvTot : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) + (s.readU64
    (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64) (hImOk : (s.readU64 (AccountView.dataPtr pfl +
    PflOff.totalIm)).toNat ≤ ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) + (s.readU64
    (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat) (hTotCapGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr
    dex + DexOff.totalCapital)).toNat) (hVaultBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex +
    DexOff.vaultBalance)).toNat) (hVaultOwn : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint =
    splTokenProgId) (hDestOwn : accOwner s destTok = splTokenProgId) (hVaultSz : s.readU64 (vaultPda +
    ABI.accDataLenOffset) = 165) (hMintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82) (hDestSz : s.readU64
    (destTok + ABI.accDataLenOffset) = 165) (hMintInit : s.mem (AccountView.dataPtr mint + 45) = 1) (hMintDec : s.mem
    (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals)) (hVaultSt : s.mem
    (AccountView.dataPtr vaultPda + 108) = 1) (hDestSt : s.mem (AccountView.dataPtr destTok + 108) = 1) (hVaultMint :
    readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint) (hDestMint : readPubkey s
    (AccountView.dataPtr destTok) = accKey s mint) (hVaultNN : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0)
    (hDestNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0) (hVaultDelegate : s.readU32 (vaultPda.dataPtr + 72)
      = 1 →
      readPubkey s (vaultPda.dataPtr + 76) ≠ accKey s vaultPda) (hVaultAuth : readPubkey s (AccountView.dataPtr
    vaultPda + 32) = accKey s vaultPda) (hSplBal : amount.toNat ≤ (splBalance s vaultPda).toNat) (hSplNoOv : (splBalance
    s destTok).toNat + amount.toNat < 2 ^ 64) (hPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex) (s.mem
    (AccountView.dataPtr dex + DexOff.vaultBump))) s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) : ∃ s', Core.VaultOps.handleWithdrawCollateral input s =
    .ok () s' ∧ s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) = s.readU64 (AccountView.dataPtr pfl +
    PflOff.capital) - amount ∧ s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) = s.readU64
    (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧ s'.readU64 (AccountView.dataPtr dex +
    DexOff.vaultBalance) = s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧ splBalance s' vaultPda =
    splBalance s vaultPda - amount ∧ splBalance s' destTok = splBalance s destTok + amount ∧ (∀ x : UInt64,
    STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x → ¬ inSpan
    (AccountView.dataPtr dex + DexOff.totalCapital) 8 x → ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x
    → ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x → ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x =
    s.mem x) := by
  have ⟨hiN, c0, c8, c16, c24, c32, c40, c64, c82, c88, c165, cD, cP, hDsz, hPsz, hCapOff, hTcOff, hVbOff⟩ :
      STACK_MEM_HI.toNat = 12884901888 ∧ (0 : UInt64).toNat = 0 ∧ (8 : UInt64).toNat = 8 ∧ (16 : UInt64).toNat = 16 ∧
      (24 : UInt64).toNat = 24 ∧ (32 : UInt64).toNat = 32 ∧ (40 : UInt64).toNat = 40 ∧ (64 : UInt64).toNat = 64 ∧
      (82 : UInt64).toNat = 82 ∧ (88 : UInt64).toNat = 88 ∧ (165 : UInt64).toNat = 165 ∧ (88 + DexOff.size).toNat =
      224 ∧ (88 + PflOff.size).toNat = 1064 ∧ DexOff.size.toNat = 136 ∧ PflOff.size.toNat = 976 ∧ PflOff.capital.toNat
      = 88 ∧ DexOff.totalCapital.toNat = 96 ∧ DexOff.vaultBalance.toNat = 88 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ⟨dPtrD, dPtrF, dPtrV, dPtrT⟩ := And.intro (dataPtr_toNat_of_lt (a := dex) (by omega)) (And.intro
    (dataPtr_toNat_of_lt (a := pfl) (by omega)) (And.intro (dataPtr_toNat_of_lt (a := vaultPda) (by omega))
      (dataPtr_toNat_of_lt (a := destTok) (by omega))))
  have uDj {t : SvmState} {a p v : UInt64} (h : a.toNat + 8 ≤ 2 ^ 64 ∧ p.toNat + 8 ≤ 2 ^ 64 ∧
      (a.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ a.toNat)) : (t.writeU64 a v).readU64 p = t.readU64 p :=
    readU64_writeU64_disjoint_span t a p v h.1 h.2.1 h.2.2
  obtain ⟨sClk, hClkOk, hClkSp, hClkCpi, hClkCid, hClkAl, hClkPriv, hClkBase, hClkLinked, hClkHi⟩ := op7_clock s (by
    omega) hSpHi hSpAlign
  have hClkN : sClk.stackSp.toNat = s.stackSp.toNat - 40 :=
    (congrArg UInt64.toNat hClkSp).trans ((u64_sub_toNat_noWrap (by omega)).trans (by omega))
  obtain ⟨fc, hfc⟩ : ∃ p, p = sClk.stackSp - 40 := ⟨_, rfl⟩
  have hFcNat : fc.toNat = s.stackSp.toNat - 80 := by
    rw [hfc]
    exact (u64_sub_toNat_noWrap (by omega)).trans (by omega)
  obtain ⟨sFc0, hsFc0⟩ : ∃ t : SvmState, t = { sClk with stackSp := fc } := ⟨_, rfl⟩
  obtain ⟨sFc5, hsFc5⟩ : ∃ t, t = ((((sFc0.writeU64 (fc + 0) progId).writeU64 (fc + 8) 0).writeU64
      (fc + 16) 0).writeU64 (fc + 24) trailStart).writeU64 (fc + 32) trailCnt := ⟨_, rfl⟩
  have fOff (o : UInt64) (ho : o.toNat + 8 ≤ 40) : (fc + o).toNat = fc.toNat + o.toNat ∧
      (fc + o).toNat + 8 ≤ STACK_MEM_HI.toNat :=
    ⟨u64_add_toNat_noWrap (by omega), by
      rw [u64_add_toNat_noWrap (by omega)]
      omega⟩
  have freshFr : MemStackOr sFc0 sFc5 (fun _ => False) := by
    rw [hsFc5]
    exact (CpiBufAuto.stackOnly_writeU64 progId (fOff 0 (by decide)).2).trans_same
      ((CpiBufAuto.stackOnly_writeU64 0 (fOff 8 (by decide)).2).trans_same ((CpiBufAuto.stackOnly_writeU64 0
        (fOff 16 (by decide)).2).trans_same ((CpiBufAuto.stackOnly_writeU64 trailStart
          (fOff 24 (by decide)).2).trans_same (CpiBufAuto.stackOnly_writeU64 trailCnt (fOff 32 (by decide)).2))))
  have ⟨r0, r8, r16, r24, r32⟩ : sFc5.readU64 (fc + 0) = progId ∧ sFc5.readU64 (fc + 8) = 0 ∧
      sFc5.readU64 (fc + 16) = 0 ∧ sFc5.readU64 (fc + 24) = trailStart ∧ sFc5.readU64 (fc + 32) = trailCnt := by
    have ⟨a0, a8, a16, a24, a32⟩ := And.intro (fOff 0 (by decide)) (And.intro (fOff 8 (by decide))
      (And.intro (fOff 16 (by decide)) (And.intro (fOff 24 (by decide)) (fOff 32 (by decide)))))
    rw [hsFc5]
    exact ⟨(uDj (by omega)).trans ((uDj (by omega)).trans ((uDj (by omega)).trans ((uDj (by omega)).trans
        (SvmState.readU64_writeU64_same ..)))),
      (uDj (by omega)).trans ((uDj (by omega)).trans ((uDj (by omega)).trans (SvmState.readU64_writeU64_same ..))),
      (uDj (by omega)).trans ((uDj (by omega)).trans (SvmState.readU64_writeU64_same ..)),
      (uDj (by omega)).trans (SvmState.readU64_writeU64_same ..), SvmState.readU64_writeU64_same ..⟩
  have ⟨hF0Sp, hF0Cpi, hF0Cid, hF0Al⟩ : sFc5.stackSp = fc ∧ sFc5.cpiHandler = s.cpiHandler ∧
      sFc5.callerProgramId = s.callerProgramId ∧ sFc5.txDataAllocated = s.txDataAllocated := by
    rw [hsFc5, hsFc0]
    exact ⟨rfl, hClkCpi, hClkCid, hClkAl⟩
  have hFc (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) :=
    ((CpiBufAuto.stackOnly_iff.mp freshFr x hx).trans (by rw [hsFc0])).trans (hClkHi x hx)
  have hF0Priv : sFc5.callerSlotPrivileges = s.callerSlotPrivileges := by
    rw [hsFc5, hsFc0]
    exact hClkPriv
  have hF0Base : sFc5.cpiBaselineMem = s.cpiBaselineMem := by
    rw [hsFc5, hsFc0]
    exact hClkBase
  have hF0Linked : sFc5.linkedCalleeProgs = s.linkedCalleeProgs := by
    rw [hsFc5, hsFc0]
    exact hClkLinked
  obtain ⟨sF, hFreshOk, hFSpLo, hFSpHi, hFHi, hFCpi, hFCid, hFAl, hFPriv, hFBase, hFLinked⟩ :=
    hLoop fc sFc5 hFcNat hFc r0 r8 r16 r24 r32 hF0Sp hF0Cpi hF0Cid hF0Al hF0Priv hF0Base hF0Linked
  have hF (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sF.mem x = s.mem x := (hFHi x hx).trans (hFc x hx)
  let cap := AccountView.dataPtr pfl + PflOff.capital
  let tc := AccountView.dataPtr dex + DexOff.totalCapital
  let vb := AccountView.dataPtr dex + DexOff.vaultBalance
  have ⟨hCapN, hTcN, hVbN, dDP⟩ : cap.toNat = pfl.toNat + 176 ∧ tc.toNat = dex.toNat + 184 ∧
      vb.toNat = dex.toNat + 176 ∧ (pfl.toNat + 1064 ≤ dex.toNat ∨ dex.toNat + 224 ≤ pfl.toNat) :=
    ⟨(u64_add_toNat_noWrap (by omega)).trans (by omega), (u64_add_toNat_noWrap (by omega)).trans (by omega),
      (u64_add_toNat_noWrap (by omega)).trans (by omega), by
        unfold spansDisjoint at hDisjDP
        omega⟩
  obtain ⟨sW1, hsW1⟩ : ∃ t, t = sF.writeU64 cap (s.readU64 cap - amount) := ⟨_, rfl⟩
  obtain ⟨sW2, hsW2⟩ : ∃ t, t = sW1.writeU64 tc (sW1.readU64 tc - amount) := ⟨_, rfl⟩
  obtain ⟨sW3, hsW3⟩ : ∃ t, t = sW2.writeU64 vb (sW2.readU64 vb - amount) := ⟨_, rfl⟩
  have tcEq : sW1.readU64 tc = s.readU64 tc := by
    rw [hsW1]
    exact (uDj (by omega)).trans (op7_readU64_of_eqHi hF (by omega) (by omega))
  have vbEq : sW2.readU64 vb = s.readU64 vb := by
    rw [hsW2, hsW1]
    exact (uDj (by omega)).trans ((uDj (by omega)).trans (op7_readU64_of_eqHi hF (by omega) (by omega)))
  have capW : sW3.readU64 cap = s.readU64 cap - amount := by
    rw [hsW3, hsW2, hsW1]
    exact (uDj (by omega)).trans ((uDj (by omega)).trans (SvmState.readU64_writeU64_same ..))
  have tcW : sW3.readU64 tc = s.readU64 tc - amount := by
    rw [hsW3, hsW2, tcEq]
    exact (uDj (by omega)).trans (SvmState.readU64_writeU64_same ..)
  have hW : MemStackOr s sW3 (fun x => ((False ∨ inSpan cap 8 x) ∨ inSpan tc 8 x) ∨ inSpan vb 8 x) := by
    rw [hsW3, hsW2, hsW1]
    exact (((CpiBufAuto.stackOnly_of_forall hF).trans (CpiBufAuto.memStackOr_writeU64 _ (by omega))).trans
      (CpiBufAuto.memStackOr_writeU64 _ (by omega))).trans (CpiBufAuto.memStackOr_writeU64 _ (by omega))
  have unch {a : AccountView} (sz : UInt64) (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hi : a.toNat + 88 + sz.toNat < 2 ^ 64)
      (dD : spansDisjoint dex (88 + DexOff.size) a (88 + sz))
      (dP : spansDisjoint pfl (88 + PflOff.size) a (88 + sz)) :
      CpiBufAuto.HdrEq s sW3 a ∧ AccMemUnchanged s sW3 (AccountView.dataPtr a) sz ∧
        SpanValid (AccountView.dataPtr a) sz := by
    have nw : (88 + sz).toNat = 88 + sz.toNat := u64_add_toNat_noWrap (by omega)
    have hu : AccMemUnchanged s sW3 a (88 + sz) := hW.accMemUnchanged ⟨lo, by omega⟩ fun x hx hh => by
      unfold spansDisjoint at dD dP
      simp only [inSpan, false_or] at hx hh
      omega
    have dpA := dataPtr_toNat_of_lt (a := a) (by omega)
    exact ⟨CpiBufAuto.HdrEq.of_unchanged ⟨lo, by omega⟩
      (by simpa only [u64_add_0] using hu.subspan ⟨lo, by omega⟩ (off := 0) (subSz := 88) (by simp [nw])),
      hu.subspan ⟨lo, by omega⟩ (off := 88) (subSz := sz) (by simp [nw]), ⟨by omega, by omega⟩⟩
  have uX : AccMemUnchanged s sW3 dex 88 := hW.accMemUnchanged ⟨hDexHi, by omega⟩ fun x hx hh => by
    simp only [inSpan, false_or] at hx hh
    omega
  obtain ⟨hV, dV, vV⟩ := unch 165 hVaultHi hVaultNW hDisjDV hDisjPV
  obtain ⟨hT, dT, vT⟩ := unch 165 hDestHi hDestNW hDisjDD hDisjPD
  obtain ⟨hM, dM, vM⟩ := unch 82 hMintHi hMintNW hDisjDM hDisjPM
  obtain ⟨hK, -, -⟩ := unch 0 hTokHi (by simpa using hTokNW) hDisjDT hDisjPT
  have ⟨hW3Sp, hW3Cpi, hW3Al, hW3Cid⟩ : sW3.stackSp = sF.stackSp ∧ sW3.cpiHandler = sF.cpiHandler ∧
      sW3.txDataAllocated = sF.txDataAllocated ∧ sW3.callerProgramId = sF.callerProgramId := by
    rw [hsW3, hsW2, hsW1]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have balV : splBalance sW3 vaultPda = splBalance s vaultPda := (dV.readU64 vV (off := 64) (by decide)).symm
  have balT : splBalance sW3 destTok = splBalance s destTok := (dT.readU64 vT (off := 64) (by decide)).symm
  have dexKey : accKey sW3 dex = accKey s dex :=
    (uX.readPubkey ⟨hDexHi, by omega⟩ (off := ABI.accKeyOffset) (by decide)).symm
  have vmV : readPubkey sW3 (AccountView.dataPtr vaultPda) = accKey s mint := by
    have := (dV.readPubkey vV (off := 0) (by decide)).symm
    simp only [u64_add_0] at this
    exact this.trans hVaultMint
  have dmT : readPubkey sW3 (AccountView.dataPtr destTok) = accKey s mint := by
    have := (dT.readPubkey vT (off := 0) (by decide)).symm
    simp only [u64_add_0] at this
    exact this.trans hDestMint
  have privW : sW3.callerSlotPrivileges = s.callerSlotPrivileges := by
    rw [hsW3, hsW2, hsW1]
    exact hFPriv.trans hF0Priv
  have baseW : sW3.cpiBaselineMem = none := by
    rw [hsW3, hsW2, hsW1]
    exact hFBase.trans (hF0Base.trans hBase)
  have linkedW : sW3.linkedCalleeProgs = [] := by
    rw [hsW3, hsW2, hsW1]
    exact hFLinked.trans (hF0Linked.trans hLinked)
  obtain ⟨sCpi, hCpiRun, hCpiVBal, hCpiDBal, hCpiFrame⟩ :=
    tokenTransferCheckedSigned_succeeds_agave (tokProg := tokProg) (vaultPda := vaultPda) (mint := mint) (destTok :=
    destTok) (dex := dex) (amount := amount) (dec := s.mem (AccountView.dataPtr dex + DexOff.decimals)) (bump := s.mem
    (AccountView.dataPtr dex + DexOff.vaultBump)) (tagU32 := TAG_DEX_VAULT) (s := sW3)
    (hW3Cpi.trans (hFCpi.trans (hF0Cpi.trans hCpi))) baseW linkedW
    (by
      intro a ha
      obtain ⟨lo, nw, slot⟩ := hSlots a ha
      exact ⟨lo, nw, by simpa only [privW] using slot⟩) (hW3Sp ▸ hFSpLo) (hW3Sp ▸ Nat.le_trans hFSpHi (by omega))
    ((hW3Al.trans (hFAl.trans hF0Al)) ▸ hTxAlloc) ((hW3Cid.trans (hFCid.trans hF0Cid)) ▸ hCallerL) hDexHi (by omega)
    hTokHi hTokNW hVaultHi hVaultNW hMintHi hMintNW hDestHi hDestNW ((op7_callerWritable_eq privW
      hV.isWritable).trans hVaultCallerW)
    ((op7_callerWritable_eq privW hT.isWritable).trans hDestCallerW) (hK.key.trans hTokId) (hV.owner.trans hVaultOwn)
    (hM.owner.trans hMintOwn) (hT.owner.trans hDestOwn) (hV.dataLen.trans hVaultSz) (hM.dataLen.trans hMintSz)
    (hT.dataLen.trans hDestSz) ((dM.readU8 vM (off := 45) (by decide)).symm.trans hMintInit)
    ((dM.readU8 vM (off := 44) (by decide)).symm.trans hMintDec)
    ((dV.readU8 vV (off := 108) (by decide)).symm.trans hVaultSt)
    ((dT.readU8 vT (off := 108) (by decide)).symm.trans hDestSt) (vmV.trans hM.key.symm) (dmT.trans hM.key.symm)
    ((dV.readU32 vV (off := 109) (by decide)).symm.trans hVaultNN)
    ((dT.readU32 vT (off := 109) (by decide)).symm.trans hDestNN)
    (by
      intro tag eq
      exact hVaultDelegate (((dV.readU32 vV (off := 72) (by decide)).trans tag))
        ((dV.readPubkey vV (off := 76) (by decide)).trans (eq.trans hV.key)))
    ((dV.readPubkey vV (off := 32) (by decide)).symm.trans (hVaultAuth.trans hV.key.symm))
    (fun e => hDestNeV (hT.key.symm.trans (e.symm.trans hV.key)))
    (fun e => hMintNeD (hM.key.symm.trans (e.trans hT.key))) hDisjVD hVD hVM hDM (balV.symm ▸ hSplBal) (balT.symm ▸
      hSplNoOv)
    (by
      rw [dexKey, hV.key, hW3Cid, hFCid, hF0Cid]
      exact hPda)
    (hV.key.symm ▸ hPdaOffCurve)
  have cpiRd (a : AccountView) (n p : UInt64) (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hV' : spansDisjoint a n vaultPda
      (88 + 165)) (hD' : spansDisjoint a n destTok (88 + 165)) (sub : a.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ a.toNat +
      n.toNat) (hi : p.toNat + 8 ≤ 2 ^ 64) : sCpi.readU64 p = sW3.readU64 p := by
    have c253 : ((88 : UInt64) + 165).toNat = 253 := rfl
    have v64 := u64_add_toNat_noWrap (a := AccountView.dataPtr vaultPda) (b := 64) (by omega)
    have d64 := u64_add_toNat_noWrap (a := AccountView.dataPtr destTok) (b := 64) (by omega)
    unfold spansDisjoint at hV' hD'
    exact readU64_eq_of_memEqRange hi fun x hx => by
      unfold inSpan at hx
      refine hCpiFrame x (by omega) ?_ ?_
      · unfold inSpan
        omega
      · unfold inSpan
        omega
  refine ⟨sCpi, ?_, (cpiRd pfl _ cap hPflHi hDisjPV hDisjPD ⟨by omega, by omega⟩ (by omega)).trans capW,
    (cpiRd dex _ tc hDexHi hDisjDV hDisjDD ⟨by omega, by omega⟩ (by omega)).trans tcW,
    (cpiRd dex _ vb hDexHi hDisjDV hDisjDD ⟨by omega, by omega⟩ (by omega)).trans (by
      rw [hsW3, vbEq]
      exact SvmState.readU64_writeU64_same ..),
    hCpiVBal.trans (congrArg (· - amount) balV), hCpiDBal.trans (congrArg (· + amount) balT),
    fun x hx h1 h2 h3 h4 h5 => (hCpiFrame x hx h4 h5).trans (hW x (by
      simp only [stackOrRegion, not_or, Nat.not_lt]
      exact ⟨hx, ⟨⟨⟨not_false, h1⟩, h2⟩, h3⟩⟩))⟩
  unfold Core.VaultOps.handleWithdrawCollateral
  refine bind_step hParse (op7_req (by simp [hIxLen]) (bind_step ((requireSigner_ok_iff ..).mpr ⟨hOwnerSig, rfl⟩)
    (bind_step ((requireWritable_ok_iff ..).mpr ⟨hDexWr, rfl⟩) (bind_step ((requireWritable_ok_iff ..).mpr
    ⟨hPflWr, rfl⟩) (bind_step (op7_checkOwnedMagic hDexOwn hDexLen (by simpa [DexOff.magic, u64_add_0] using hDexMagic))
    (bind_step (op7_checkOwnedMagic hPflOwn hPflLen (by simpa [PflOff.magic, u64_add_0] using hPflMagic)) (bind_step
    ((requireKeyEq_ok_iff ..).mpr ⟨hPflDex, rfl⟩) (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflOwner, rfl⟩) (bind_step
    (op7_checkDexVault hTokND hMintND hVaultND hTokId hDexMint hDexVault hMintOwn hVaultOwn)
    (bind_step ((requireKeyNe_ok_iff ..).mpr
    ⟨hDestNeV, rfl⟩) (op7_ld64 ?_)))))))))))
  rw [hAmtLoad]
  refine op7_req (by simpa using hAmtPos) (bind_step hClkOk (bind_step ((stackAlloc_ok_iff 40 fc sClk sFc0).mpr
    ⟨hfc, hsFc0⟩) ?_))
  unfold Core.Kernels.FreshCtx.set_progId Core.Kernels.FreshCtx.set_mktArr Core.Kernels.FreshCtx.set_nArr
    Core.Kernels.FreshCtx.set_trailStart Core.Kernels.FreshCtx.set_trailCnt
  rw [ite_eq_left hTrailCnt]
  refine op7_st64 (op7_st64 (op7_st64 (op7_st64 (op7_st64 ?_))))
  rw [← hsFc5]
  refine bind_step hFreshOk (op7_ld64 ?_)
  have rdP (off : UInt64) (fit : off.toNat + 8 ≤ 976) :
      sF.readU64 (AccountView.dataPtr pfl + off) = s.readU64 (AccountView.dataPtr pfl + off) := by
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl) (b := off) (by omega)
    exact op7_readU64_of_eqHi hF (by omega) (by omega)
  have ⟨rCap, rLm, rIm, remN⟩ := And.intro (rdP PortfolioHeader.capitalOff (by decide)) (And.intro
    (rdP PortfolioHeader.totalLockedMmOff (by decide)) (And.intro (rdP PortfolioHeader.totalImOff (by decide))
      (u64_sub_toNat_noWrap hCapGe)))
  rw [rCap]
  refine bind_step (checkedSub64_succeeds _ amount _ sF (rCap ▸ hCapGe)) ?_
  unfold PortfolioHeader.get_totalLockedMm PortfolioHeader.get_totalIm PortfolioHeader.set_capital
    Dex.get_decimals Dex.get_vaultBump
  refine op7_ld64 (bind_step (checkedAdd64_succeeds _ _ _ (rLm.symm ▸ remN.symm ▸ hNoOvTot)) (op7_ld64 (op7_req (by
    rw [rLm, rIm]
    simpa [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (remN ▸ hNoOvTot), remN] using hImOk) ?_)))
  have dexByte (off : UInt64) (fit : off.toNat < 8) :
      sW3.readU8 (AccountView.dataPtr dex + off) = s.mem (AccountView.dataPtr dex + off) := hW _ fun h => by
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr dex) (b := off) (by omega)
    simp only [stackOrRegion, inSpan, false_or] at h
    omega
  refine op7_st64 ?_
  rw [← hsW1]
  refine bind_step (fwd_subU64AtErr _ DexOff.totalCapital amount Err.arithmeticOverflow sW1
    (tcEq.symm ▸ hTotCapGe) (by omega : tc.toNat + 8 ≤ 2 ^ 64)).run ?_
  rw [← hsW2]
  refine bind_step (fwd_subU64AtErr _ DexOff.vaultBalance amount Err.arithmeticOverflow sW2
    (vbEq.symm ▸ hVaultBalGe) (by omega : vb.toNat + 8 ≤ 2 ^ 64)).run ?_
  rw [← hsW3]
  refine op7_ld8 (op7_ld8 ?_)
  rw [dexByte DexOff.decimals (by decide), dexByte DexOff.vaultBump (by decide)]
  exact hCpiRun

private theorem findMktInTrailLoop_step7 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {s : SvmState}
    (trailing : List Pubkey) (hLen : n = 7 + trailing.length) (hmLen : metas.length = n)
    (hNd : ∀ i : Fin n, b.nonDup i = true)
    (hHdr : ∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (hKeys : ∀ r : Fin trailing.length, b.key ⟨7 + r.val, by omega⟩ = trailing[r.val])
    (hTrailNd : trailing.Nodup) (lpKey : Ptr)
    (r : Fin trailing.length) (hMatch : readPubkey s lpKey = trailing[r.val]) :
    ∀ rem k : Nat, k + rem = trailing.length → k ≤ r.val →
      Core.Kernels.findMktInTrailLoop (b.slotPtr (7 + k)) lpKey (UInt64.ofNat rem) s =
        .ok (b.slotPtr (7 + r.val)) s := by
  intro rem
  induction rem with
  | zero =>
    intro k hSum hLe
    omega
  | succ rem' ih =>
    intro k hSum hLe
    have hkLt : k < trailing.length := by omega
    have hSpecsLen : b.specs.length = 7 + trailing.length := by
      simpa only [TxSlotBundle.specs, txAccSpecs_length, hmLen] using hLen
    have h64 : 7 + trailing.length < 2 ^ 64 := hSpecsLen ▸ b.validInput.lenLt64
    have hrk : (UInt64.ofNat (rem' + 1) > 0) := UInt64.lt_iff_toNat_lt.mpr (by
      have hfit : rem' + 1 < 2 ^ 64 := by omega
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfit, UInt64.toNat_zero]
      omega)
    have hremSub : UInt64.ofNat (rem' + 1) - 1 = UInt64.ofNat rem' := by
      apply UInt64.toNat_inj.mp
      have hfit1 : rem' + 1 < 2 ^ 64 := by omega
      have hfit0 : rem' < 2 ^ 64 := Nat.lt_trans (Nat.lt_succ_self _) hfit1
      rw [u64_sub_toNat (UInt64.le_iff_toNat_le.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfit1]
        exact by
          show 1 ≤ rem' + 1
          omega))]
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfit1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfit0]
      rfl
    let idxFin : Fin n := ⟨7 + k, by omega⟩
    have hSlot := b.slot_hdr_info_of_unchanged (hNd idxFin) (hHdr idxFin)
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have h2_2 : (b.slotPtr (7 + k)).toNat + 88 +
        (s.readU64 (b.slotPtr (7 + k) + ABI.accDataLenOffset)).toNat < 2 ^ 64 := hSlot.2.2.2.2
    have hSv88 : SpanValid (b.slotPtr (7 + k)) 88 :=
      ⟨Nat.le_trans hSt hSlot.2.2.2.1, Nat.lt_of_le_of_lt (by
        rw [h88]
        omega) h2_2⟩
    have hMark : s.readU8 (b.slotPtr (7 + k)) = ABI.nonDupMarker := by
      have h0 := ((hHdr idxFin).readU8 hSv88 (off := 0) (by decide)).symm
      rw [u64_add_0] at h0
      exact h0.trans (b.slot_info (hNd idxFin)).2.2.1
    have hKeyAt : readPubkey s (AccountView.keyPtr (b.slotPtr (7 + k))) = trailing[k] :=
      hSlot.1.trans (hKeys ⟨k, hkLt⟩)
    rw [Core.Kernels.findMktInTrailLoop, dite_eq_left hrk]
    refine bind_step ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rw [ite_eq_left (beq_iff_eq.mpr hMark)]
    by_cases heq : k = r.val
    · have hMatchK : readPubkey s (AccountView.keyPtr (b.slotPtr (7 + k))) = readPubkey s lpKey := by
        rw [hKeyAt, hMatch]
        simp only [heq]
      have hPk : pubkeyEq (AccountView.keyPtr (b.slotPtr (7 + k))) lpKey s = .ok true s :=
        (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_true hMatchK).symm, rfl⟩
      exact bind_step hPk (by simp [heq])
    · have hNePk : trailing[k] ≠ trailing[r.val] :=
        (List.pairwise_iff_getElem.mp hTrailNd) k r.val hkLt r.isLt (Nat.lt_of_le_of_ne hLe heq)
      have hPk : pubkeyEq (AccountView.keyPtr (b.slotPtr (7 + k))) lpKey s = .ok false s :=
        (pubkeyEq_ok_iff _ _ _ _ _).mpr
          ⟨(decide_eq_false (fun (e : readPubkey s (AccountView.keyPtr (b.slotPtr (7 + k))) = readPubkey s lpKey) =>
            hNePk (hKeyAt.symm.trans (e.trans hMatch)))).symm, rfl⟩
      have hNext := nextCursor_of_hdrUnchanged (i := idxFin) (by omega) (hNd idxFin) (hHdr idxFin)
      have hIh := ih (k + 1) (by omega) (by omega)
      rw [show (7 + k) + 1 = 7 + (k + 1) from by omega] at hNext
      rw [hremSub]
      exact bind_step hPk (by
        rw [ite_eq_right (by decide)]
        exact bind_step hNext hIh)

/-- `findMktInTrailLoop` resolves any market key present in `trailing` to its exact slot pointer. -/
private theorem findMktInTrailLoop_mem7 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {s : SvmState}
    (trailing : List Pubkey) (hLen : n = 7 + trailing.length) (hmLen : metas.length = n)
    (hNd : ∀ i : Fin n, b.nonDup i = true)
    (hHdr : ∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (hKeys : ∀ r : Fin trailing.length, b.key ⟨7 + r.val, by omega⟩ = trailing[r.val])
    (hTrailNd : trailing.Nodup) (lpKey : Ptr)
    (r : Fin trailing.length) (hMatch : readPubkey s lpKey = trailing[r.val]) :
    Core.Kernels.findMktInTrailLoop (b.slotPtr 7) lpKey (UInt64.ofNat trailing.length) s =
      .ok (b.slotPtr (7 + r.val)) s := by
  simpa only [Nat.add_zero] using findMktInTrailLoop_step7 trailing hLen hmLen hNd hHdr hKeys hTrailNd
    lpKey r hMatch trailing.length 0 (Nat.zero_add _) (Nat.zero_le _)

/-- The arithmetic bounds needed to recompute live MM and IM, including the ADL dust cushion. -/
def LiveMarginFits (L : Leg) (M : Market) : Prop :=
  (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
  marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
    adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
  marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
    adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64

private def env (s : SvmState) :=
  (s.cpiHandler, s.callerProgramId, s.txDataAllocated, s.callerSlotPrivileges,
    s.cpiBaselineMem, s.linkedCalleeProgs)
private def EnvPres {α : Type} (m : SolanaM α) : Prop :=
  ∀ s r t, m s = .ok r t → env t = env s
private theorem EnvPres.pureM {m : SolanaM α} (h : PureM m) : EnvPres m := by
  intro s r t run
  rw [h s r t run]
private theorem EnvPres.bind {m : SolanaM α} {f : α → SolanaM β}
    (hm : EnvPres m) (hf : ∀ a, EnvPres (f a)) : EnvPres (m >>= f) := by
  intro s r t run
  obtain ⟨a, u, h, g⟩ := (bind_ok_iff ..).mp run
  exact (hf a u r t g).trans (hm s a u h)
private theorem EnvPres.ite (q : Prop) [Decidable q] {a b : SolanaM α}
    (ha : EnvPres a) (hb : EnvPres b) : EnvPres (if q then a else b) := by
  split
  · exact ha
  · exact hb
private theorem EnvPres.cond (q : Bool) {a b : SolanaM α}
    (ha : EnvPres a) (hb : EnvPres b) : EnvPres (if q then a else b) := by
  cases q
  · exact hb
  · exact ha
private theorem EnvPres.md (a b d : UInt64) : EnvPres (LeanSVM.Math.mulDiv64 a b d) := by
  intro s r t run
  rcases mulDiv64_state_eq a b d r s t run with rfl | rfl
  all_goals rfl
private theorem EnvPres.mdc (a b d : UInt64) : EnvPres (LeanSVM.Math.mulDiv64Ceil a b d) := by
  unfold LeanSVM.Math.mulDiv64Ceil
  repeat' with_reducible first
    | exact EnvPres.pureM SvmPeel.PureOp.pureM
    | exact EnvPres.md _ _ _
    | apply EnvPres.bind
    | apply EnvPres.ite
    | apply EnvPres.cond
    | intro _
private theorem liveEnv (p lp m pid slot : UInt64) :
    EnvPres (Core.Kernels.verifyLegFreshAgainstMkt p lp m pid slot true) := by
  unfold Core.Kernels.verifyLegFreshAgainstMkt Core.Kernels.effQtyCeil
    Core.Kernels.computeMarginWithAdlFloor Core.Kernels.computeMarginReq
  simp only [Bool.or_true, ↓reduceIte]
  repeat' with_reducible first
    | exact EnvPres.pureM SvmPeel.PureOp.pureM
    | exact EnvPres.mdc _ _ _
    | apply EnvPres.bind
    | apply EnvPres.ite
    | apply EnvPres.cond
    | intro _

private theorem liveFrame {p lp m pid slot : UInt64} {s t : SvmState}
    (room : StackRoom s 40)
    (run : Core.Kernels.verifyLegFreshAgainstMkt p lp m pid slot true s = .ok () t) :
    AccountFrameAuto.StepFrame (fun _ => False) 40 s t := by
  unfold Core.Kernels.verifyLegFreshAgainstMkt at run
  svm_symexec +split run using [Core.Kernels.effQtyCeil, margin_frame]
  all_goals exact ⟨hframe.mem, hstack.mono (by decide), hframe.slotEq⟩

private theorem effQtyCeil_exists_clean (rawB oi raw : UInt64) {s : SvmState} (hSp : StackRoom s 8) :
    ∃ r t, Core.Kernels.effQtyCeil rawB oi raw s = .ok r t ∧ StackStep s t 8 ∧ MemStackOr s t (fun _ => False) := by
  unfold Core.Kernels.effQtyCeil
  split
  · exact ⟨_, _, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
  split
  · exact ⟨_, _, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
  rename_i hge
  have le := UInt64ArithAuto.mulDivCeil_le_left (a := rawB.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)))
  obtain ⟨q, t, run, -, -, step, mem, -⟩ := mulDiv64Ceil_succeeds_full rawB oi raw s
    (by simpa using ‹¬ (raw == 0) = true›) (Nat.lt_of_le_of_lt le rawB.toNat_lt) hSp
  exact ⟨q, t, run, step, memStackOr_false_of_stack mem⟩

private theorem cmaf_exists_clean (eff oi raw mark bps floor : UInt64) {s : SvmState} (hSp : StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h3 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r t, Core.Kernels.computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t ∧
      StackStep s t 16 ∧ MemStackOr s t (fun _ => False) := by
  unfold Core.Kernels.computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, by simp [he], StackStep.refl _ _, MemStackOr.refl _ _⟩
  rw [ite_eq_right he]
  obtain ⟨q1, s1, r1, hq1, -, hs1, hm1, -⟩ := mulDiv64Ceil_succeeds_full eff mark POS_SCALE s (by decide) h1
    (hSp.mono (by omega))
  have hne : eff.toNat ≠ 0 := fun e => he (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
  have hmr : marginReqNat eff.toNat mark.toNat bps.toNat = (q1.toNat * bps.toNat + 10000 - 1) / 10000 := by
    rw [marginReqNat, ite_eq_right hne, hq1]
    rfl
  have h2' : (q1.toNat * bps.toNat + 10000 - 1) / 10000 < 2 ^ 64 := hmr ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h3
  obtain ⟨q2, s2, r2, -, -, hs2, hm2, -⟩ := mulDiv64Ceil_succeeds_full q1 bps BPS_DEN s1 (by decide) h2'
    (StackStep.room_after (need := 8) (k := 8) hSp hs1)
  have hReq : Core.Kernels.computeMarginReq eff mark bps s = .ok q2 s2 := by
    rw [Core.Kernels.computeMarginReq, ite_eq_right he]
    exact bind_step r1 r2
  have hq2 := (computeMarginReq_spec hSp hReq).1
  refine ⟨_, s2, bind_step hReq (bind_step (checkedAdd64_succeeds _ _ s2 (by
    rwa [adlDustMargin_toNat, hq2])) rfl), (hs1.trans hs2).mono (by omega),
    (memStackOr_false_of_stack hm1).trans_same (memStackOr_false_of_stack hm2)⟩

private theorem openMargins_clean {L : Leg} {M : Market} {s : SvmState} (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) (room : StackRoom s 40)
    (notional : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (mm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (im : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64) :
    ∃ eff a nM b nI t,
      Core.Kernels.effQtyCeil L.rawBasis (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) s = .ok eff a ∧
      Core.Kernels.computeMarginWithAdlFloor eff (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.mmBps M.minMm a = .ok nM b ∧
      Core.Kernels.computeMarginWithAdlFloor eff (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.imBps M.minMm b = .ok nI t ∧
      StackStep s t 40 ∧ MemStackOr s t (fun _ => False) ∧
      (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (nM < M.minMm)) = true
        then M.minMm else nM).toNat = newMarginNat L M M.mmBps ∧
      (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (nI < M.minMm)) = true
        then M.minMm else nI).toNat = newMarginNat L M M.imBps := by
  let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨eff, a, run, stA, memA⟩ := effQtyCeil_exists_clean L.rawBasis oi raw (room.mono (by omega))
  obtain ⟨eq, _⟩ := effQtyCeil_spec (room.mono (by omega)) run
  have value : eff.toNat = effNat L M := by simp [eq, effNat, hs, UInt64.pos_iff_ne_zero.mp hr, oi, raw]
  have roomA := StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) stA
  obtain ⟨nM, b, runM, stB, memB⟩ := cmaf_exists_clean eff oi raw M.markPrice M.mmBps M.minMm roomA
    (value ▸ notional) (value ▸ mm)
  obtain ⟨mVal, _⟩ := computeMarginWithAdlFloor_spec roomA runM
  have roomB := StackStep.room_after (need := 16) (k := 24) room (stA.trans stB)
  obtain ⟨nI, t, runI, stC, memC⟩ := cmaf_exists_clean eff oi raw M.markPrice M.imBps M.minMm roomB
    (value ▸ notional) (value ▸ im)
  obtain ⟨iVal, _⟩ := computeMarginWithAdlFloor_spec roomB runI
  exact ⟨eff, a, nM, b, nI, t, run, runM, runI, ((stA.trans stB).trans stC).mono (by omega),
    (memA.trans_same memB).trans_same memC, newMargin_toNat value mVal rfl, newMargin_toNat value iVal rfl⟩

open Core.Kernels in
private theorem liveAgainst_exists {p lp mkt pid slot : Ptr} {s : SvmState}
    (span : SpanValid lp Leg.size)
    (owner : accOwner s mkt = readPubkey s pid)
    (size : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size)
    (magic : (Market.read s (AccountView.dataPtr mkt)).magic = MAGIC_MARKET)
    (hs : (Leg.read s lp).side ≠ SIDE_FLAT) (hr : 0 < (Leg.read s lp).rawBasis.toNat)
    (bk : (Leg.read s lp).bankruptMark = 0)
    (entry : (Leg.read s lp).entryK = (if (Leg.read s lp).side = SIDE_LONG then
      (Market.read s (AccountView.dataPtr mkt)).kLong else (Market.read s (AccountView.dataPtr mkt)).kShort))
    (post : ((Market.read s (AccountView.dataPtr mkt)).lastOracleSlot != slot ||
      (Leg.read s lp).postOracle == 1) = true)
    (mmEq : (Leg.read s lp).cachedMm.toNat = newMarginNat (Leg.read s lp)
      (Market.read s (AccountView.dataPtr mkt)) (Market.read s (AccountView.dataPtr mkt)).mmBps)
    (fits : LiveMarginFits (Leg.read s lp) (Market.read s (AccountView.dataPtr mkt))) (room : StackRoom s 40)
    (imEq : (Leg.read s lp).cachedIm.toNat = newMarginNat (Leg.read s lp)
      (Market.read s (AccountView.dataPtr mkt)) (Market.read s (AccountView.dataPtr mkt)).imBps) :
    ∃ t, verifyLegFreshAgainstMkt p lp mkt pid slot true s = .ok () t ∧ StepOK s t 40 := by
  let L := Leg.read s lp
  let M := Market.read s (AccountView.dataPtr mkt)
  obtain ⟨eff, a, nM, b, nI, e, effRun, mmRun, imRun, step, mem, mm, im⟩ :=
    openMargins_clean hs hr room fits.1 fits.2.1 fits.2.2
  have lb : Leg.read b lp = L := Leg.read_eq_of_memStackOr span
    (by
      have stA := (effQtyCeil_spec (room.mono (by omega)) effRun).2
      have stB := (computeMarginWithAdlFloor_spec
        (StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) stA.1) mmRun).2
      exact stA.2.1.trans_same stB.2.1) (by simp)
  have le : Leg.read e lp = L := Leg.read_eq_of_memStackOr span mem (by simp)
  have mmEq := UInt64.toNat_inj.mp (mmEq.trans mm.symm)
  have imE := UInt64.toNat_inj.mp (imEq.trans im.symm)
  simp only [bne_iff_ne.mpr hs, Bool.true_and] at mmEq imE
  have k := TypedMultiMarketOutageExit.load_sideSel s (AccountView.dataPtr mkt) L.side
    Market.kLongOff Market.kShortOff M.kLong M.kShort rfl rfl
  have oi := TypedMultiMarketOutageExit.load_sideSel s (AccountView.dataPtr mkt) L.side
    Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort rfl rfl
  have raw := TypedMultiMarketOutageExit.load_sideSel s (AccountView.dataPtr mkt) L.side
    Market.rawBasisLongOff Market.rawBasisShortOff M.rawBasisLong M.rawBasisShort rfl rfl
  suffices run : verifyLegFreshAgainstMkt p lp mkt pid slot true s = .ok () e from
    ⟨e, run, ⟨step, mem, (liveFrame room run).slotEq⟩⟩
  unfold verifyLegFreshAgainstMkt
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨owner, rfl⟩) ?_
  have bk := beq_iff_eq.mpr bk
  change (s.readU8 (lp + Leg.bankruptMarkOff) == 0) = true at bk
  have entry := beq_iff_eq.mpr entry
  have cm := beq_iff_eq.mpr mmEq
  have ci := beq_iff_eq.mpr imE
  have magic := beq_iff_eq.mpr magic
  have size := beq_iff_eq.mpr size
  have post := post
  repeat' first
    | exact guard ci
    | exact guard cm
    | refine bind_step (guard (by first | assumption | rfl)) ?_
    | refine bind_step (fieldRun Leg.cachedMm lb) ?_
    | refine bind_step (fieldRun Leg.cachedIm le) ?_
    | refine bind_step (by first | exact k | exact oi | exact raw | exact effRun | exact mmRun | exact imRun) ?_
    | refine bind_step (a := s.readU64 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU8 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU32 _) (t := s) rfl ?_
    | exact (rfl : pure () e = .ok () e)
  simp only [bk, Bool.or_true, ↓reduceIte]
  repeat' first
    | exact guard ci
    | exact guard cm
    | refine bind_step (guard (by first | assumption | rfl)) ?_
    | refine bind_step (fieldRun Leg.cachedMm lb) ?_
    | refine bind_step (fieldRun Leg.cachedIm le) ?_
    | refine bind_step (by first | exact k | exact oi | exact raw | exact effRun | exact mmRun | exact imRun) ?_
    | refine bind_step (a := s.readU64 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU8 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU32 _) (t := s) rfl ?_
    | exact (rfl : pure () e = .ok () e)

private def LiveTrailFacts (p progId trailStart trailCnt slot : UInt64) (t : SvmState) : Prop :=
  ∀ j : UInt64, j.toNat < 8 →
      (Leg.read t (Core.Kernels.legPtrAt p j)).active = 0 ∨
        (Leg.read t (Core.Kernels.legPtrAt p j)).side = SIDE_FLAT ∨
      ∃ (mkt : UInt64) (M : Market),
        Core.Kernels.findMktInTrailLoop trailStart (Core.Kernels.legPtrAt p j + Leg.marketOff)
            trailCnt t = .ok mkt t ∧
        mkt ≠ 0 ∧ Market.read t (AccountView.dataPtr mkt) = M ∧
        readPubkey t (AccountView.keyPtr mkt) = (Leg.read t (Core.Kernels.legPtrAt p j)).market ∧
        accOwner t mkt = readPubkey t progId ∧
        t.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧ M.magic = MAGIC_MARKET ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).active ≠ 0 ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).side ≠ SIDE_FLAT ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).lastRefreshSlot = slot ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).bankruptMark = 0 ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).cachedMm.toNat ≤
          (Leg.read t (Core.Kernels.legPtrAt p j)).lockedMm.toNat ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).cachedMm.toNat =
          newMarginNat (Leg.read t (Core.Kernels.legPtrAt p j)) M M.mmBps ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).cachedIm.toNat =
          newMarginNat (Leg.read t (Core.Kernels.legPtrAt p j)) M M.imBps ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).entryK =
          (if (Leg.read t (Core.Kernels.legPtrAt p j)).side = SIDE_LONG then M.kLong else M.kShort) ∧
        (M.lastOracleSlot ≠ slot ∨ (Leg.read t (Core.Kernels.legPtrAt p j)).postOracle = 1) ∧
        0 < (Leg.read t (Core.Kernels.legPtrAt p j)).rawBasis.toNat ∧
        LiveMarginFits (Leg.read t (Core.Kernels.legPtrAt p j)) M ∧
        (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
        M.status = STATUS_ACTIVE

private theorem freshLoop_multi {p ctx progId trailStart trailCnt slot : UInt64} {s : SvmState}
    (hTrailCnt : trailCnt > 0)
    (c0 : s.readU64 (ctx + 0) = progId) (c16 : s.readU64 (ctx + 16) = 0)
    (c24 : s.readU64 (ctx + 24) = trailStart) (c32 : s.readU64 (ctx + 32) = trailCnt)
    (hFc : ctx ≠ 0) (hCtx : ctx = s.stackSp) (hCtxHi : ctx.toNat + 40 < 2 ^ 64)
    (room : StackRoom s 832)
    (span : ∀ j : UInt64, j.toNat < 8 → SpanValid (Core.Kernels.legPtrAt p j) Leg.size)
    (hLeg : ∀ t : SvmState, (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) →
      LiveTrailFacts p progId trailStart trailCnt slot t) :
    ∃ t, Core.Kernels.checkAllLegsFreshLoop p ctx slot 0 true s = .ok () t ∧
      AccountFrameAuto.StepFrame (fun _ => False) 320 s t ∧ env t = env s := by
  suffices go : ∀ (j : UInt64) (t : SvmState),
      AccountFrameAuto.StepFrame (fun _ => False) (40 * j.toNat) s t → env t = env s →
      ∃ u, Core.Kernels.checkAllLegsFreshLoop p ctx slot j true t = .ok () u ∧
        AccountFrameAuto.StepFrame (fun _ => False) (40 * max j.toNat 8) s u ∧ env u = env s by
    simpa using go 0 s (AccountFrameAuto.StepFrame.refl _ _ _) rfl
  intro j
  induction j using Core.Kernels.checkAllLegsFreshLoop.induct p with
  | case1 j hj =>
    intro t fr he
    refine ⟨t, ?_, ?_, he⟩
    · rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_left hj]
      rfl
    · exact fr.mono (by simp) (by omega)
  | case2 j hj next =>
    intro t fr he
    have hj8 : j.toNat < 8 := Nat.lt_of_not_le fun e => hj (UInt64.le_iff_toNat_le.mpr e)
    have hn : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add]
      change (j.toNat + 1) % 2 ^ 64 = j.toNat + 1
      omega
    have high (x : UInt64) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : t.mem x = s.mem x :=
      fr.mem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans room.2 hx), id⟩)
    have rd (o : UInt64) (ho : o.toNat + 8 ≤ 40) : t.readU64 (ctx + o) = s.readU64 (ctx + o) := by
      have nw : (ctx + o).toNat = ctx.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
      refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
      have lo : s.stackSp.toNat ≤ x.toNat := by
        have := hx.1
        rw [nw, hCtx] at this
        omega
      exact fr.mem x (not_or.mpr ⟨Nat.not_lt.mpr lo, id⟩)
    have roomT : StackRoom t 40 := by
      have := fr.stack.1
      have := room.1
      exact ⟨by omega, Nat.le_trans fr.stack.2 room.2⟩
    have nextBound : 40 * j.toNat + 40 ≤ 40 * (j + 1).toNat := by
      rw [hn]
      omega
    have finish (v : SvmState)
        (fv : AccountFrameAuto.StepFrame (fun _ => False) 40 t v) (ev : env v = env t) :
        ∃ u, Core.Kernels.checkAllLegsFreshLoop p ctx slot (j + 1) true v = .ok () u ∧
          AccountFrameAuto.StepFrame (fun _ => False) (40 * max j.toNat 8) s u ∧ env u = env s := by
      have comp := fr.trans_same fv
      have comp' := comp.mono (fun _ h => h) nextBound
      obtain ⟨u, runNext, fu, eu⟩ := next v comp' (ev.trans he)
      have budget : 40 * max (j + 1).toNat 8 = 40 * max j.toNat 8 := by
        rw [hn]
        omega
      exact ⟨u, runNext, budget ▸ fu, eu⟩
    have skip := finish t (AccountFrameAuto.StepFrame.refl _ _ _) rfl
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_right hj]
    rcases hLeg t high j hj8 with hFlat | hFlat | ⟨mkt, M, hFind, hmNe, hM, hKey, hOwn, hSz, hMag,
      hAct, hSide, hFresh, hBk, hLock, hCm, hCi, hK, hOra, hRaw, hFits, _, _⟩
    · obtain ⟨u, run, fu, eu⟩ := skip
      refine ⟨u, bind_step rfl ?_, fu, eu⟩
      change t.readU8 _ = 0 at hFlat
      rw [ite_eq_right (fun e => bne_iff_ne.mp e hFlat)]
      exact run
    · obtain ⟨u, run, fu, eu⟩ := skip
      refine ⟨u, bind_step rfl ?_, fu, eu⟩
      by_cases hA : (t.readU8 (Core.Kernels.legPtrAt p j + Leg.activeOff) != 0) = true
      · rw [ite_eq_left hA]
        refine bind_step rfl ?_
        change t.readU8 _ = SIDE_FLAT at hFlat
        rw [ite_eq_right (fun e => bne_iff_ne.mp e hFlat)]
        exact run
      · rw [ite_eq_right hA]
        exact run
    · have mag : (Market.read t (AccountView.dataPtr mkt)).magic = MAGIC_MARKET := hM ▸ hMag
      obtain ⟨v, against, _⟩ := liveAgainst_exists (p := p) (span j hj8) hOwn hSz mag hSide hRaw hBk
        (by simpa [hM] using hK) (by
          rw [hM]
          exact (Bool.or_eq_true _ _).mpr (hOra.imp bne_iff_ne.mpr beq_iff_eq.mpr))
        (by simpa [hM] using hCm) (by simpa [hM] using hFits) roomT (by simpa [hM] using hCi)
      have verify : Core.Kernels.verifyLegMktFresh p (Core.Kernels.legPtrAt p j) ctx slot true t = .ok () v := by
        unfold Core.Kernels.verifyLegMktFresh Core.Kernels.FreshCtx.get_progId
          Core.Kernels.FreshCtx.get_mktArr Core.Kernels.FreshCtx.get_nArr
          Core.Kernels.FreshCtx.get_trailStart Core.Kernels.FreshCtx.get_trailCnt
        refine bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl ?_))))
        rw [(rd 0 (by decide)).trans c0, (rd 16 (by decide)).trans c16,
          (rd 24 (by decide)).trans c24, (rd 32 (by decide)).trans c32]
        rw [ite_eq_right (by decide : ¬ ((0 : UInt64) > 0))]
        refine bind_step (a := (0 : UInt64)) rfl ?_
        dsimp only
        rw [ite_eq_right (by decide : ¬ ((0 : UInt64) != 0) = true), ite_eq_left hTrailCnt]
        exact bind_step hFind (bind_step (guard (bne_iff_ne.mpr hmNe)) against)
      obtain ⟨u, run, fu, eu⟩ := finish v (liveFrame roomT against) (liveEnv _ _ _ _ _ t () v against)
      refine ⟨u, bind_step rfl ?_, fu, eu⟩
      rw [ite_eq_left (bne_iff_ne.mpr hAct :
        (t.readU8 (Core.Kernels.legPtrAt p j + Leg.activeOff) != 0) = true)]
      refine bind_step rfl ?_
      rw [ite_eq_left (bne_iff_ne.mpr hSide :
        (t.readU8 (Core.Kernels.legPtrAt p j + Leg.sideOff) != SIDE_FLAT) = true)]
      refine bind_step rfl (bind_step (guard (beq_iff_eq.mpr hFresh))
        (bind_step rfl (bind_step rfl (bind_step rfl (bind_step (guard
          ((Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr hBk,
            decide_eq_true (UInt64.le_iff_toNat_le.mpr hLock)⟩)) ?_)))))
      rw [ite_eq_left (bne_iff_ne.mpr hFc)]
      exact bind_step verify run

/-- Op 7 account metas: the seven base accounts followed by one read-only trailing
    market account per open leg. -/
def withdrawMultiMetas (dexKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (trailKeys : List Pubkey) : List TxAccMeta :=
  withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey ++
    trailKeys.map fun k => ⟨k, false⟩

/-- The total-capital field is the `u64` at offset 96 of the dex data. -/
private theorem dex_totalCapital_readBytes (data : ByteArray) :
    (Dex.readBytes data).totalCapital = byteArrayReadU64 data 96 := rfl

/-- The vault-balance field is the `u64` at offset 88 of the dex data. -/
private theorem dex_vaultBalance_readBytes (data : ByteArray) :
    (Dex.readBytes data).vaultBalance = byteArrayReadU64 data 88 := rfl

/-- The capital field is the `u64` at offset 88 of the portfolio data. -/
private theorem pf_capital_readBytes (data : ByteArray) :
    (PortfolioHeader.readBytes data).capital = byteArrayReadU64 data 88 := rfl

/-- Exact total-capital field of the committed dex account after Op 7. -/
private theorem op7_amt_totalCapital (c : Chain) (ix : ByteArray)
    (pid dexKey _pflKey ownerKey _destKey _mintKey _vaultKey _tokKey : Pubkey)
    (trailKeys : List Pubkey) (d : ChainAcct) (amount : UInt64)
    (metas : List TxAccMeta)
    (b : TxSlotBundle c metas [ownerKey] ix pid (7 + trailKeys.length)) (t : SvmState)
    (hAcct0 : b.acct ⟨0, by omega⟩ = d) (hk0 : b.key ⟨0, by omega⟩ = dexKey)
    (rb0 : SlotReadback b t ⟨0, by omega⟩)
    (g0 : Dex.size.toNat ≤ (b.acct ⟨0, by omega⟩).data.size)
    (nd0 : b.nonDup ⟨0, by omega⟩ = true)
    (totalOut : t.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.totalCapital) =
      b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.totalCapital) - amount) :
    (Dex.readBytes ((commitTx c metas [ownerKey] t).acctOrEmpty dexKey).data).totalCapital =
      (Dex.readBytes d.data).totalCapital - amount := by
  rw [← hk0]
  have h1 : byteArrayReadU64 ((commitTx c metas [ownerKey] t).acctOrEmpty (b.key ⟨0, by omega⟩)).data 96 =
      t.readU64 (b.dataPtr 0 + 96) :=
    commitSlot_readU64 (off := 96) rb0 (Nat.le_trans (by decide) g0)
  have h2 : b.sPre.readU64 (b.dataPtr 0 + 96) =
      byteArrayReadU64 (b.acct ⟨0, by omega⟩).data 96 :=
    (slotFacts b (show 0 < 7 + trailKeys.length by omega) nd0).readU64 96
      (Nat.le_trans (by decide) g0)
  rw [dex_totalCapital_readBytes, dex_totalCapital_readBytes]
  have h3 : byteArrayReadU64 (b.acct ⟨0, by omega⟩).data 96 =
      byteArrayReadU64 d.data 96 := by
    simp only [hAcct0]
  exact h1.trans (totalOut.trans (congrArg (· - amount) (h2.trans h3)))

/-- Exact vault-balance field of the committed dex account after Op 7. -/
private theorem op7_amt_vaultBalance (c : Chain) (ix : ByteArray)
    (pid dexKey _pflKey ownerKey _destKey _mintKey _vaultKey _tokKey : Pubkey)
    (trailKeys : List Pubkey) (d : ChainAcct) (amount : UInt64)
    (metas : List TxAccMeta)
    (b : TxSlotBundle c metas [ownerKey] ix pid (7 + trailKeys.length)) (t : SvmState)
    (hAcct0 : b.acct ⟨0, by omega⟩ = d) (hk0 : b.key ⟨0, by omega⟩ = dexKey)
    (rb0 : SlotReadback b t ⟨0, by omega⟩)
    (g0 : Dex.size.toNat ≤ (b.acct ⟨0, by omega⟩).data.size)
    (nd0 : b.nonDup ⟨0, by omega⟩ = true)
    (vaultOut : t.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.vaultBalance) =
      b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.vaultBalance) - amount) :
    (Dex.readBytes ((commitTx c metas [ownerKey] t).acctOrEmpty dexKey).data).vaultBalance =
      (Dex.readBytes d.data).vaultBalance - amount := by
  rw [← hk0]
  have h1 : byteArrayReadU64 ((commitTx c metas [ownerKey] t).acctOrEmpty (b.key ⟨0, by omega⟩)).data 88 =
      t.readU64 (b.dataPtr 0 + 88) :=
    commitSlot_readU64 (off := 88) rb0 (Nat.le_trans (by decide) g0)
  have h2 : b.sPre.readU64 (b.dataPtr 0 + 88) =
      byteArrayReadU64 (b.acct ⟨0, by omega⟩).data 88 :=
    (slotFacts b (show 0 < 7 + trailKeys.length by omega) nd0).readU64 88
      (Nat.le_trans (by decide) g0)
  rw [dex_vaultBalance_readBytes, dex_vaultBalance_readBytes]
  have h3 : byteArrayReadU64 (b.acct ⟨0, by omega⟩).data 88 =
      byteArrayReadU64 d.data 88 := by
    simp only [hAcct0]
  exact h1.trans (vaultOut.trans (congrArg (· - amount) (h2.trans h3)))

/-- Exact capital field of the committed portfolio account after Op 7. -/
private theorem op7_amt_capital (c : Chain) (ix : ByteArray)
    (pid _dexKey pflKey ownerKey _destKey _mintKey _vaultKey _tokKey : Pubkey)
    (trailKeys : List Pubkey) (f : ChainAcct) (amount : UInt64)
    (metas : List TxAccMeta)
    (b : TxSlotBundle c metas [ownerKey] ix pid (7 + trailKeys.length)) (t : SvmState)
    (hAcct1 : b.acct ⟨1, by omega⟩ = f) (hk1 : b.key ⟨1, by omega⟩ = pflKey)
    (rb1 : SlotReadback b t ⟨1, by omega⟩)
    (g1 : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨1, by omega⟩).data.size)
    (nd1 : b.nonDup ⟨1, by omega⟩ = true)
    (capOut : t.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.capital) =
      b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.capital) - amount) :
    (PortfolioHeader.readBytes ((commitTx c metas [ownerKey] t).acctOrEmpty pflKey).data).capital =
      (PortfolioHeader.readBytes f.data).capital - amount := by
  rw [← hk1]
  have h1 : byteArrayReadU64 ((commitTx c metas [ownerKey] t).acctOrEmpty (b.key ⟨1, by omega⟩)).data 88 =
      t.readU64 (b.dataPtr 1 + 88) :=
    commitSlot_readU64 (off := 88) rb1 (Nat.le_trans (by decide) g1)
  have h2 : b.sPre.readU64 (b.dataPtr 1 + 88) =
      byteArrayReadU64 (b.acct ⟨1, by omega⟩).data 88 :=
    (slotFacts b (show 1 < 7 + trailKeys.length by omega) nd1).readU64 88
      (Nat.le_trans (by decide) g1)
  rw [pf_capital_readBytes, pf_capital_readBytes]
  have h3 : byteArrayReadU64 (b.acct ⟨1, by omega⟩).data 88 =
      byteArrayReadU64 f.data 88 := by
    simp only [hAcct1]
  exact h1.trans (capOut.trans (congrArg (· - amount) (h2.trans h3)))

/-- Exact SPL amount of the committed vault token account after Op 7. -/
private theorem op7_amt_src (c : Chain) (ix : ByteArray)
    (pid _dexKey _pflKey ownerKey _destKey _mintKey vaultKey _tokKey : Pubkey)
    (trailKeys : List Pubkey) (vlt : ChainAcct) (amount : UInt64)
    (metas : List TxAccMeta)
    (b : TxSlotBundle c metas [ownerKey] ix pid (7 + trailKeys.length)) (t : SvmState)
    (hAcct5 : b.acct ⟨5, by omega⟩ = vlt) (hk5 : b.key ⟨5, by omega⟩ = vaultKey)
    (rb5 : SlotReadback b t ⟨5, by omega⟩)
    (g5 : 165 ≤ (b.acct ⟨5, by omega⟩).data.size)
    (fitVSpl : 72 ≤ (b.acct ⟨5, by omega⟩).data.size)
    (nd5 : b.nonDup ⟨5, by omega⟩ = true)
    (srcOut : splBalance t (b.slotPtr 5) = splBalance b.sPre (b.slotPtr 5) - amount) :
    ((commitTx c metas [ownerKey] t).acctOrEmpty vaultKey).splAmount = vlt.splAmount - amount := by
  rw [← hk5]
  exact (commitSlot_readU64 (off := 64) rb5 (Nat.le_trans (by decide) g5)).trans (srcOut.trans
    (congrArg (· - amount) (((slotFacts b (show 5 < 7 + trailKeys.length by omega) nd5).splAmount
      fitVSpl).trans (congrArg ChainAcct.splAmount hAcct5))))

/-- Exact SPL amount of the committed destination token account after Op 7. -/
private theorem op7_amt_dst (c : Chain) (ix : ByteArray)
    (pid _dexKey _pflKey ownerKey destKey _mintKey _vaultKey _tokKey : Pubkey)
    (trailKeys : List Pubkey) (dst : ChainAcct) (amount : UInt64)
    (metas : List TxAccMeta)
    (b : TxSlotBundle c metas [ownerKey] ix pid (7 + trailKeys.length)) (t : SvmState)
    (hAcct3 : b.acct ⟨3, by omega⟩ = dst) (hk3 : b.key ⟨3, by omega⟩ = destKey)
    (rb3 : SlotReadback b t ⟨3, by omega⟩)
    (g3 : 165 ≤ (b.acct ⟨3, by omega⟩).data.size)
    (fitDSpl : 72 ≤ (b.acct ⟨3, by omega⟩).data.size)
    (nd3 : b.nonDup ⟨3, by omega⟩ = true)
    (dstOut : splBalance t (b.slotPtr 3) = splBalance b.sPre (b.slotPtr 3) + amount) :
    ((commitTx c metas [ownerKey] t).acctOrEmpty destKey).splAmount = dst.splAmount + amount := by
  rw [← hk3]
  exact (commitSlot_readU64 (off := 64) rb3 (Nat.le_trans (by decide) g3)).trans (dstOut.trans
    (congrArg (· + amount) (((slotFacts b (show 3 < 7 + trailKeys.length by omega) nd3).splAmount
      fitDSpl).trans (congrArg ChainAcct.splAmount hAcct3))))

/-- Every portfolio slot of the committed chain equals the pre-transaction slot. -/
private theorem op7_legs_preserved (c : Chain) (ix : ByteArray)
    (pid _dexKey pflKey ownerKey _destKey _mintKey _vaultKey _tokKey : Pubkey)
    (trailKeys : List Pubkey) (f : ChainAcct)
    (metas : List TxAccMeta)
    (b : TxSlotBundle c metas [ownerKey] ix pid (7 + trailKeys.length)) (t : SvmState)
    (hAcct1 : b.acct ⟨1, by omega⟩ = f) (hk1 : b.key ⟨1, by omega⟩ = pflKey)
    (legPres : ∀ j : Nat, j < 8 →
      portfolioLayout.readSlotBytes
        (((commitTx c metas [ownerKey] t)).acctOrEmpty (b.key ⟨1, by omega⟩)).data j =
        portfolioLayout.readSlotBytes (b.acct ⟨1, by omega⟩).data j) :
    ∀ j : UInt64, j.toNat < 8 →
      portfolioLayout.readSlotBytes ((commitTx c metas [ownerKey] t).acctOrEmpty pflKey).data j.toNat =
        portfolioLayout.readSlotBytes f.data j.toNat := fun j hj => by
  rw [← hk1]
  have h3 : portfolioLayout.readSlotBytes (b.acct ⟨1, by omega⟩).data j.toNat =
      portfolioLayout.readSlotBytes f.data j.toNat := by
    simp only [hAcct1]
  exact (legPres j.toNat hj).trans h3

/-- Post-state packaging for Op 7: the committed chain accounts for the dex, portfolio,
    vault and destination slots carry the exact withdrawal amounts and preserved legs. -/
private theorem op7_post_packaging (c : Chain) (ix : ByteArray)
    (pid dexKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (trailKeys : List Pubkey) (d f dst vlt : ChainAcct) (amount : UInt64)
    (metas : List TxAccMeta)
    (b : TxSlotBundle c metas [ownerKey] ix pid (7 + trailKeys.length)) (t : SvmState)
    (hAcct0 : b.acct ⟨0, by omega⟩ = d) (hAcct1 : b.acct ⟨1, by omega⟩ = f)
    (hAcct3 : b.acct ⟨3, by omega⟩ = dst) (hAcct5 : b.acct ⟨5, by omega⟩ = vlt)
    (hk0 : b.key ⟨0, by omega⟩ = dexKey) (hk1 : b.key ⟨1, by omega⟩ = pflKey)
    (hk3 : b.key ⟨3, by omega⟩ = destKey) (hk5 : b.key ⟨5, by omega⟩ = vaultKey)
    (rb0 : SlotReadback b t ⟨0, by omega⟩) (rb1 : SlotReadback b t ⟨1, by omega⟩)
    (rb3 : SlotReadback b t ⟨3, by omega⟩) (rb5 : SlotReadback b t ⟨5, by omega⟩)
    (owner0 : (b.acct ⟨0, by omega⟩).owner = pid) (owner1 : (b.acct ⟨1, by omega⟩).owner = pid)
    (g0 : Dex.size.toNat ≤ (b.acct ⟨0, by omega⟩).data.size)
    (g1 : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨1, by omega⟩).data.size)
    (g3 : 165 ≤ (b.acct ⟨3, by omega⟩).data.size) (g5 : 165 ≤ (b.acct ⟨5, by omega⟩).data.size)
    (fitVSpl : 72 ≤ (b.acct ⟨5, by omega⟩).data.size)
    (fitDSpl : 72 ≤ (b.acct ⟨3, by omega⟩).data.size)
    (capOut : t.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.capital) =
      b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.capital) - amount)
    (totalOut : t.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.totalCapital) =
      b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.totalCapital) - amount)
    (vaultOut : t.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.vaultBalance) =
      b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.vaultBalance) - amount)
    (srcOut : splBalance t (b.slotPtr 5) = splBalance b.sPre (b.slotPtr 5) - amount)
    (dstOut : splBalance t (b.slotPtr 3) = splBalance b.sPre (b.slotPtr 3) + amount)
    (legPres : ∀ j : Nat, j < 8 →
      portfolioLayout.readSlotBytes
        ((commitTx c metas [ownerKey] t).acctOrEmpty (b.key ⟨1, by omega⟩)).data j =
        portfolioLayout.readSlotBytes (b.acct ⟨1, by omega⟩).data j)
    (nd0 : b.nonDup ⟨0, by omega⟩ = true) (nd1 : b.nonDup ⟨1, by omega⟩ = true)
    (nd3 : b.nonDup ⟨3, by omega⟩ = true) (nd5 : b.nonDup ⟨5, by omega⟩ = true) :
    ∃ d' f' vlt' dst',
      (commitTx c metas [ownerKey] t).accts dexKey = some d' ∧
      (commitTx c metas [ownerKey] t).accts pflKey = some f' ∧
      (commitTx c metas [ownerKey] t).accts vaultKey = some vlt' ∧
      (commitTx c metas [ownerKey] t).accts destKey = some dst' ∧
      d'.owner = pid ∧ f'.owner = pid ∧ vlt'.owner = vlt.owner ∧ dst'.owner = dst.owner ∧
      d'.data.size = d.data.size ∧ f'.data.size = f.data.size ∧
      vlt'.data.size = vlt.data.size ∧ dst'.data.size = dst.data.size ∧
      (Dex.readBytes d'.data).totalCapital = (Dex.readBytes d.data).totalCapital - amount ∧
      (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d.data).vaultBalance - amount ∧
      (PortfolioHeader.readBytes f'.data).capital =
        (PortfolioHeader.readBytes f.data).capital - amount ∧
      vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount ∧
      (∀ j : UInt64, j.toNat < 8 → portfolioLayout.readSlotBytes f'.data j.toNat =
        portfolioLayout.readSlotBytes f.data j.toNat) := by
  let post := commitTx c metas [ownerKey] t
  have lk0 : post.accts dexKey = some (post.acctOrEmpty dexKey) := by
    rw [← hk0]
    exact rb0.lookup
  have lk1 : post.accts pflKey = some (post.acctOrEmpty pflKey) := by
    rw [← hk1]
    exact rb1.lookup
  have lk5 : post.accts vaultKey = some (post.acctOrEmpty vaultKey) := by
    rw [← hk5]
    exact rb5.lookup
  have lk3 : post.accts destKey = some (post.acctOrEmpty destKey) := by
    rw [← hk3]
    exact rb3.lookup
  have own0 : (post.acctOrEmpty dexKey).owner = pid := by
    rw [← hk0]
    exact rb0.owner_eq.trans owner0
  have own1 : (post.acctOrEmpty pflKey).owner = pid := by
    rw [← hk1]
    exact rb1.owner_eq.trans owner1
  have own5 : (post.acctOrEmpty vaultKey).owner = vlt.owner := by
    rw [← hk5]
    exact rb5.owner_eq.trans (congrArg ChainAcct.owner hAcct5)
  have own3 : (post.acctOrEmpty destKey).owner = dst.owner := by
    rw [← hk3]
    exact rb3.owner_eq.trans (congrArg ChainAcct.owner hAcct3)
  have sz0 : (post.acctOrEmpty dexKey).data.size = d.data.size := by
    rw [← hk0]
    exact rb0.data_size_eq.trans (congrArg (fun a => a.data.size) hAcct0)
  have sz1 : (post.acctOrEmpty pflKey).data.size = f.data.size := by
    rw [← hk1]
    exact rb1.data_size_eq.trans (congrArg (fun a => a.data.size) hAcct1)
  have sz5 : (post.acctOrEmpty vaultKey).data.size = vlt.data.size := by
    rw [← hk5]
    exact rb5.data_size_eq.trans (congrArg (fun a => a.data.size) hAcct5)
  have sz3 : (post.acctOrEmpty destKey).data.size = dst.data.size := by
    rw [← hk3]
    exact rb3.data_size_eq.trans (congrArg (fun a => a.data.size) hAcct3)
  have amtTc := op7_amt_totalCapital c ix pid dexKey pflKey ownerKey destKey mintKey vaultKey
    tokKey trailKeys d amount metas b t hAcct0 hk0 rb0 g0 nd0 totalOut
  have amtVb := op7_amt_vaultBalance c ix pid dexKey pflKey ownerKey destKey mintKey vaultKey
    tokKey trailKeys d amount metas b t hAcct0 hk0 rb0 g0 nd0 vaultOut
  have amtCap := op7_amt_capital c ix pid dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
    trailKeys f amount metas b t hAcct1 hk1 rb1 g1 nd1 capOut
  have amtSrc := op7_amt_src c ix pid dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
    trailKeys vlt amount metas b t hAcct5 hk5 rb5 g5 fitVSpl nd5 srcOut
  have amtDst := op7_amt_dst c ix pid dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
    trailKeys dst amount metas b t hAcct3 hk3 rb3 g3 fitDSpl nd3 dstOut
  have hLegs := op7_legs_preserved c ix pid dexKey pflKey ownerKey destKey mintKey vaultKey
    tokKey trailKeys f metas b t hAcct1 hk1 legPres
  exact ⟨post.acctOrEmpty dexKey, post.acctOrEmpty pflKey, post.acctOrEmpty vaultKey,
    post.acctOrEmpty destKey, lk0, lk1, lk5, lk3, own0, own1, own5, own3, sz0, sz1, sz5, sz3,
    amtTc, amtVb, amtCap, amtSrc, amtDst, hLegs⟩

/-- A key all of whose metas are read-only is not writable. -/
private theorem metaNotWritable_of_key_readonly (metas : List TxAccMeta) (k : Pubkey)
    (h : ∀ m ∈ metas, m.key = k → m.isWritable = false) :
    metaIsWritable metas k = false := by
  unfold metaIsWritable
  rw [List.any_eq_false]
  intro m hm
  show ¬(m.key == k && m.isWritable)
  by_cases hmk : m.key = k
  · rw [h m hm hmk]
    simp
  · rw [beq_false_of_ne hmk]
    simp

/-- Assemble the Op 7 conclusion components for a committed state satisfying the
    dispatch and handler equations, the not-writable condition and the post packaging. -/
private theorem op7_final_components (c : Chain) (ix : ByteArray)
    (pid dexKey pflKey ownerKey destKey vaultKey : Pubkey) (metas : List TxAccMeta)
    (t : SvmState) (d f dst vlt : ChainAcct) (amount : UInt64) (n : Nat)
    (b : TxSlotBundle c metas [ownerKey] ix pid n)
    (disp : Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerKey] ix pid) = .ok () t)
    (run : Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO
      (serializeTx c metas [ownerKey] ix pid) = .ok () t)
    (hNotWrit : ∀ key, key ≠ dexKey → key ≠ pflKey → key ≠ destKey → key ≠ vaultKey →
      (commitTx c metas [ownerKey] t).accts key = c.accts key)
    (hPost : ∃ d' f' vlt' dst', (commitTx c metas [ownerKey] t).accts dexKey = some d' ∧
      (commitTx c metas [ownerKey] t).accts pflKey = some f' ∧
      (commitTx c metas [ownerKey] t).accts vaultKey = some vlt' ∧
      (commitTx c metas [ownerKey] t).accts destKey = some dst' ∧
      d'.owner = pid ∧ f'.owner = pid ∧ vlt'.owner = vlt.owner ∧ dst'.owner = dst.owner ∧
      d'.data.size = d.data.size ∧ f'.data.size = f.data.size ∧
      vlt'.data.size = vlt.data.size ∧ dst'.data.size = dst.data.size ∧
      (Dex.readBytes d'.data).totalCapital = (Dex.readBytes d.data).totalCapital - amount ∧
      (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d.data).vaultBalance - amount ∧
      (PortfolioHeader.readBytes f'.data).capital =
        (PortfolioHeader.readBytes f.data).capital - amount ∧
      vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount ∧
      (∀ j : UInt64, j.toNat < 8 → portfolioLayout.readSlotBytes f'.data j.toNat =
        portfolioLayout.readSlotBytes f.data j.toNat)) :
    Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerKey] ix pid) = .ok () t ∧
    Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO
      (serializeTx c metas [ownerKey] ix pid) = .ok () t ∧
    (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
      (matcherIxGuard : ByteArray → Prop), allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey →
      ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
        matcherIxGuard c (commitTx c metas [ownerKey] t) [ownerKey]) ∧
    (∀ key, key ≠ dexKey → key ≠ pflKey → key ≠ destKey → key ≠ vaultKey →
      (commitTx c metas [ownerKey] t).accts key = c.accts key) ∧
    (∃ d' f' vlt' dst', (commitTx c metas [ownerKey] t).accts dexKey = some d' ∧
      (commitTx c metas [ownerKey] t).accts pflKey = some f' ∧
      (commitTx c metas [ownerKey] t).accts vaultKey = some vlt' ∧
      (commitTx c metas [ownerKey] t).accts destKey = some dst' ∧
      d'.owner = pid ∧ f'.owner = pid ∧ vlt'.owner = vlt.owner ∧ dst'.owner = dst.owner ∧
      d'.data.size = d.data.size ∧ f'.data.size = f.data.size ∧
      vlt'.data.size = vlt.data.size ∧ dst'.data.size = dst.data.size ∧
      (Dex.readBytes d'.data).totalCapital = (Dex.readBytes d.data).totalCapital - amount ∧
      (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d.data).vaultBalance - amount ∧
      (PortfolioHeader.readBytes f'.data).capital =
        (PortfolioHeader.readBytes f.data).capital - amount ∧
      vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount ∧
      (∀ j : UInt64, j.toNat < 8 → portfolioLayout.readSlotBytes f'.data j.toNat =
        portfolioLayout.readSlotBytes f.data j.toNat)) :=
  ⟨disp, run, fun _ _ _ _ _ h => AgaveConstructiveStep.target_of_ok b
    (fun _ hk => (List.mem_singleton.mp hk) ▸ h) disp, hNotWrit, hPost⟩

private theorem serialized_liveTrailFacts {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {trailKeys : List Pubkey}
    (b : TxSlotBundle c metas sg ix pid (7 + trailKeys.length)) (mktAcct : Nat → ChainAcct)
    (hLenM : metas.length = 7 + trailKeys.length)
    (nd : ∀ i : Fin (7 + trailKeys.length), b.nonDup i = true)
    (fs : (b.acct ⟨1, by omega⟩).data.size = portfolioLayout.totalSize.toNat)
    (hAcctM : ∀ r (hr : r < trailKeys.length), b.acct ⟨7 + r, by omega⟩ = mktAcct r)
    (hKeyM : ∀ r (hr : r < trailKeys.length), b.key ⟨7 + r, by omega⟩ = trailKeys[r])
    (trailNd : trailKeys.Nodup)
    (mktOwn : ∀ r, r < trailKeys.length → (mktAcct r).owner = pid)
    (mktSz : ∀ r, r < trailKeys.length → (mktAcct r).data.size = Market.size.toNat)
    (mktMagic : ∀ r, r < trailKeys.length → (Market.readBytes (mktAcct r).data).magic = MAGIC_MARKET)
    (openLegs : ∀ i : Fin 8,
      let l := portfolioLayout.readSlotBytes (b.acct ⟨1, by omega⟩).data i.val
      l.active = 0 ∨ l.side = SIDE_FLAT ∨ ∃ r : Fin trailKeys.length,
      let M := Market.readBytes (mktAcct r.val).data
      l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = trailKeys[r.val] ∧ l.lastRefreshSlot = b.sPre.slot ∧
      l.bankruptMark = 0 ∧ l.cachedMm.toNat ≤ l.lockedMm.toNat ∧ l.cachedMm.toNat = newMarginNat l M M.mmBps ∧
      l.cachedIm.toNat = newMarginNat l M M.imBps ∧ l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ b.sPre.slot ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
      LiveMarginFits l M ∧
      (if b.sPre.slot ≥ M.lastOracleSlot then b.sPre.slot - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
      M.status = STATUS_ACTIVE)
    (sF0 : SvmState) (hAg : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sF0.mem x = b.sPre.mem x) :
    LiveTrailFacts (b.dataPtr 1) b.progIdPtr (b.slotPtr 7) (UInt64.ofNat trailKeys.length) b.sPre.slot sF0 := by
  have fF (i : Fin (7 + trailKeys.length)) := slotFacts b i.isLt (nd i)
  have g1 : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨1, by omega⟩).data.size := Nat.le_of_eq fs.symm
  obtain ⟨_, preL, _⟩ := portfolioLayout.readBytes_pre b (nd ⟨1, by omega⟩) g1
  have gM (r : Nat) (hr : r < trailKeys.length) :
      Market.size.toNat ≤ (b.acct ⟨7 + r, by omega⟩).data.size := by
    rw [hAcctM r hr, mktSz r hr]
    exact Nat.le_refl _
  have preM (r : Nat) (hr : r < trailKeys.length) :
      Market.readBytes (mktAcct r).data = Market.read b.sPre (b.dataPtr (7 + r)) := by
    have h := Market.readBytes_eq_read_pre b (nd ⟨7 + r, by omega⟩) (gM r hr)
    rwa [hAcctM r hr] at h
  have frame : MemStackOr b.sPre sF0 (fun _ => False) := fun x h => hAg x (Nat.le_of_not_gt (h ∘ Or.inl))
  have fSpan : SpanValid (b.dataPtr 1) portfolioLayout.totalSize := by
    have v := (b.slot_spanValid (nd ⟨1, by omega⟩)).1
    rwa [fs] at v
  have hL (j : UInt64) (hj : j.toNat < 8) :
      Leg.read sF0 (Core.Kernels.legPtrAt (b.dataPtr 1) j) =
        portfolioLayout.readSlotBytes (b.acct ⟨1, by omega⟩).data j.toNat :=
    (leg_read_of_frame fSpan hj frame).trans
      (by simpa only [UInt64.ofNat_toNat] using (preL j.toNat hj).symm)
  have hHdr : ∀ i : Fin (7 + trailKeys.length), AccMemUnchanged b.sPre sF0 (b.slotPtr i.val) 88 :=
    fun i x hx => (hAg x (Nat.le_trans (fF i).above hx.1)).symm
  have hKeysM : ∀ r : Fin trailKeys.length,
      b.key ⟨7 + r.val, by omega⟩ = trailKeys[r.val] := fun r => hKeyM r.val r.isLt
  intro j hj8
  have hLj := hL j hj8
  rcases openLegs ⟨j.toNat, hj8⟩ with hFlat | hFlat | ⟨r, hOpen⟩
  · exact Or.inl ((congrArg Leg.active hLj).trans hFlat)
  · exact Or.inr (Or.inl ((congrArg Leg.side hLj).trans hFlat))
  · right
    right
    have hMatch : readPubkey sF0 (Core.Kernels.legPtrAt (b.dataPtr 1) j + Leg.marketOff) =
        trailKeys[r.val] := (congrArg Leg.market hLj).trans hOpen.2.2.1
    have hFind := findMktInTrailLoop_mem7 trailKeys rfl hLenM nd hHdr hKeysM trailNd
      (Core.Kernels.legPtrAt (b.dataPtr 1) j + Leg.marketOff) r hMatch
    have hNe : b.slotPtr (7 + r.val) ≠ 0 := by
      intro e
      have h : STACK_MEM_HI.toNat ≤ (b.slotPtr (7 + r.val)).toNat := (fF (⟨7 + r.val, by omega⟩ : Fin (7 +
        trailKeys.length))).above
      rw [e] at h
      exact absurd h (by decide)
    have hMktRead : Market.read sF0 (AccountView.dataPtr (b.slotPtr (7 + r.val))) =
        Market.readBytes (mktAcct r.val).data :=
      (Market.read_eq_of_memStackOr ((fF (⟨7 + r.val, by omega⟩ : Fin (7 + trailKeys.length))).spanValid (gM
        r.val r.isLt)) frame
        (fun _ _ h => h)).trans (preM r.val r.isLt).symm
    have spanJ : SpanValid (b.slotPtr (7 + r.val)) 88 := by
      have sJ := (b.slot_spanValid (nd (⟨7 + r.val, by omega⟩ : Fin (7 + trailKeys.length)))).2
      rw [hAcctM r.val r.isLt, mktSz r.val r.isLt] at sJ
      exact SpanValid.mono (by decide) sJ
    have hdrJ := CpiBufAuto.HdrEq.of_unchanged spanJ
      (fun x hx => (hAg x (Nat.le_trans spanJ.1 hx.1)).symm)
    have hKeyEq : readPubkey sF0 (AccountView.keyPtr (b.slotPtr (7 + r.val))) =
        (Leg.read sF0 (Core.Kernels.legPtrAt (b.dataPtr 1) j)).market :=
      (hdrJ.key.trans (fF (⟨7 + r.val, by omega⟩ : Fin (7 + trailKeys.length))).key).trans ((hKeyM r.val r.isLt).trans
        (hOpen.2.2.1.symm.trans (congrArg Leg.market hLj).symm))
    have disP := b.disj_progId (nd (⟨7 + r.val, by omega⟩ : Fin (7 + trailKeys.length)))
    have hiPJ : STACK_MEM_HI.toNat ≤ b.progIdPtr.toNat ∧ b.progIdPtr.toNat + 32 ≤ 2 ^ 64 :=
      ⟨Nat.le_trans (fF (⟨7 + r.val, by omega⟩ : Fin (7 + trailKeys.length))).above (by omega), by omega⟩
    have hSizeJ : (b.acct (⟨7 + r.val, by omega⟩ : Fin (7 + trailKeys.length))).data.size = Market.size.toNat := by
      rw [hAcctM r.val r.isLt]
      exact mktSz r.val r.isLt
    refine ⟨b.slotPtr (7 + r.val), Market.readBytes (mktAcct r.val).data, hFind, hNe, hMktRead,
      hKeyEq, ?_, ?_, mktMagic r.val r.isLt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hdrJ.owner.trans (((fF (⟨7 + r.val, by omega⟩ : Fin (7 + trailKeys.length))).owner.trans
        ((congrArg ChainAcct.owner (hAcctM r.val r.isLt)).trans
        ((mktOwn r.val r.isLt).trans b.lift_progId.symm))).trans
        (op7_readPubkey_of_eqHi hAg hiPJ.1 hiPJ.2).symm)
    · exact hdrJ.dataLen.trans ((fF (⟨7 + r.val, by omega⟩ : Fin (7 + trailKeys.length))).dataLen.trans (congrArg
      UInt64.ofNat hSizeJ))
    · rw [hLj]
      exact hOpen.1
    · rw [hLj]
      exact hOpen.2.1
    · rw [hLj]
      exact hOpen.2.2.2.1
    · rw [hLj]
      exact hOpen.2.2.2.2.1
    · rw [hLj]
      exact hOpen.2.2.2.2.2.1
    · rw [hLj]
      exact hOpen.2.2.2.2.2.2.1
    · rw [hLj]
      exact hOpen.2.2.2.2.2.2.2.1
    · rw [hLj]
      exact hOpen.2.2.2.2.2.2.2.2.1
    · rw [hLj]
      exact hOpen.2.2.2.2.2.2.2.2.2.1
    · rw [hLj]
      exact hOpen.2.2.2.2.2.2.2.2.2.2.1
    · rw [hLj]
      exact hOpen.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hOpen.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hOpen.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Withdrawing excess collateral from a live multi-leg portfolio. For a portfolio
    with arbitrary occupied slots and `k` live trailing markets (`1 ≤ k ≤ 8`),
    matched by key in any order, any amount
    keeping the post-withdrawal IM gate is paid out exactly by Op 7, both through
    `handleWithdrawCollateral` and through `Core.dispatch`, with every leg preserved. -/
theorem op7_withdraw_open_multiLeg_live_constructive (c : Chain) (pid dexKey pflKey ownerKey destKey mintKey
    vaultKey tokKey : Pubkey) (trailKeys : List Pubkey) (d f dst mnt vlt : ChainAcct)
    (mktAcct : Nat → ChainAcct) (ix : ByteArray) (amount : UInt64)
    (bounds : AgaveTxBounds c (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
      trailKeys) [ownerKey] ix)
    (distinct : (dexKey :: pflKey :: ownerKey :: destKey :: mintKey :: vaultKey :: tokKey :: trailKeys).Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f) (hdst : c.accts destKey = some dst)
    (hmnt : c.accts mintKey = some mnt) (hvlt : c.accts vaultKey = some vlt)
    (hmkt : ∀ r (hr : r < trailKeys.length), c.accts trailKeys[r] = some (mktAcct r))
    (ixOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (ixLen : 9 ≤ ix.size)
    (ixAmt : byteArrayReadU64 ix 1 = amount) (amtPos : 0 < amount.toNat)
    (owner : d.owner = pid ∧ f.owner = pid)
    (mktOwn : ∀ r, r < trailKeys.length → (mktAcct r).owner = pid)
    (mktSz : ∀ r, r < trailKeys.length → (mktAcct r).data.size = Market.size.toNat)
    (mktMagic : ∀ r, r < trailKeys.length → (Market.readBytes (mktAcct r).data).magic = MAGIC_MARKET)
    (hk1 : 1 ≤ trailKeys.length) (hk8 : trailKeys.length ≤ 8)
    (size : d.data.size = Dex.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (PortfolioHeader.readBytes f.data).magic =
      MAGIC_PORTFOLIO)
    (linked : (PortfolioHeader.readBytes f.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).owner =
      ownerKey)
    (tokId : tokKey = splTokenProgId) (dexMint : (Dex.readBytes d.data).quoteMint = mintKey)
    (dexVault : (Dex.readBytes d.data).vaultPda = vaultKey)
    (openLegs : ∀ i : Fin 8,
      let l := portfolioLayout.readSlotBytes f.data i.val
      l.active = 0 ∨ l.side = SIDE_FLAT ∨ ∃ r : Fin trailKeys.length,
      let M := Market.readBytes (mktAcct r.val).data
      l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = trailKeys[r.val] ∧ l.lastRefreshSlot = c.slot ∧
      l.bankruptMark = 0 ∧ l.cachedMm.toNat ≤ l.lockedMm.toNat ∧ l.cachedMm.toNat = newMarginNat l M M.mmBps ∧
      l.cachedIm.toNat = newMarginNat l M M.imBps ∧ l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ c.slot ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
      LiveMarginFits l M ∧
      (if c.slot ≥ M.lastOracleSlot then c.slot - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
      M.status = STATUS_ACTIVE)
    (capGe : amount.toNat ≤ (PortfolioHeader.readBytes f.data).capital.toNat)
    (noOv : ((PortfolioHeader.readBytes f.data).capital.toNat - amount.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (PortfolioHeader.readBytes f.data).totalIm.toNat ≤
      ((PortfolioHeader.readBytes f.data).capital.toNat - amount.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (totCapGe : amount.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat)
    (vaultBalGe : amount.toNat ≤ (Dex.readBytes d.data).vaultBalance.toNat)
    (splOwn : vlt.owner = splTokenProgId ∧ mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : vlt.data.size = 165 ∧ mnt.data.size = 82 ∧ dst.data.size = 165)
    (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (Dex.readBytes d.data).decimals)
    (vaultSt : byteArrayRead vlt.data 108 = 1) (destSt : byteArrayRead dst.data 108 = 1)
    (vaultMint : byteArrayReadPubkey vlt.data 0 = mintKey)
    (destMint : byteArrayReadPubkey dst.data 0 = mintKey)
    (vaultNN : byteArrayReadU32 vlt.data 109 = 0) (destNN : byteArrayReadU32 dst.data 109 = 0)
    (vaultAuth : byteArrayReadPubkey vlt.data 32 = vaultKey)
    (splBal : amount.toNat ≤ vlt.splAmount.toNat)
    (splNoOv : dst.splAmount.toNat + amount.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey (Dex.readBytes d.data).vaultBump)
      (pubkeyToBytes pid) = pubkeyToBytes vaultKey)
    (offCurve : ConcreteIsOffCurvePda vaultKey)
    (vaultDelegate : byteArrayReadU32 vlt.data 72 = 1 → byteArrayReadPubkey vlt.data 76 ≠ vaultKey) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey
      vaultKey tokKey trailKeys) [ownerKey] ix pid) = .ok () t ∧
    Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO (serializeTx c (withdrawMultiMetas dexKey pflKey
      ownerKey destKey mintKey vaultKey tokKey trailKeys) [ownerKey] ix pid) = .ok () t ∧
    (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
      (matcherIxGuard : ByteArray → Prop), allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey →
      ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard c (commitTx c (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
        trailKeys) [ownerKey] t) [ownerKey]) ∧
    (∀ key, key ≠ dexKey → key ≠ pflKey → key ≠ destKey → key ≠ vaultKey →
      (commitTx c (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey trailKeys)
        [ownerKey] t).accts key = c.accts key) ∧
    (let post := commitTx c (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
      trailKeys) [ownerKey] t
    ∃ d' f' vlt' dst', post.accts dexKey = some d' ∧ post.accts pflKey = some f' ∧
      post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧ d'.owner = pid ∧
      f'.owner = pid ∧ vlt'.owner = vlt.owner ∧ dst'.owner = dst.owner ∧ d'.data.size = d.data.size ∧
      f'.data.size = f.data.size ∧ vlt'.data.size = vlt.data.size ∧ dst'.data.size = dst.data.size ∧
      (Dex.readBytes d'.data).totalCapital = (Dex.readBytes d.data).totalCapital - amount ∧
      (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d.data).vaultBalance - amount ∧
      (PortfolioHeader.readBytes f'.data).capital = (PortfolioHeader.readBytes f.data).capital - amount ∧
      vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount ∧
      (∀ j : UInt64, j.toNat < 8 → portfolioLayout.readSlotBytes f'.data j.toNat =
        portfolioLayout.readSlotBytes f.data j.toNat)) := by
  let metas := withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey trailKeys
  have hKeysNodup : (metas.map TxAccMeta.key).Nodup := by
    have hEq : metas.map TxAccMeta.key =
        [dexKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey] ++ trailKeys := by
      simp [metas, withdrawMultiMetas, withdrawMetas, List.map_map, Function.comp_def]
    rw [hEq]
    exact distinct
  have hLenM : metas.length = 7 + trailKeys.length := by
    simp only [metas, withdrawMultiMetas, withdrawMetas, List.length_append, List.length_map,
      List.length_cons, List.length_nil]
  let b : TxSlotBundle c metas [ownerKey] ix pid (7 + trailKeys.length) :=
    ⟨bounds, by
      rw [hLenM]
      exact Nat.le_refl _, fun _ => true, fun i _ =>
      ChainLiveness.txAccSpecs_all_nonDup_of_nodup c metas [ownerKey] hKeysNodup i.val
        (by
          rw [hLenM]
          exact i.isLt)⟩
  have nd (i : Fin (7 + trailKeys.length)) : b.nonDup i = true := rfl
  have fF (i : Fin (7 + trailKeys.length)) := slotFacts b i.isLt rfl
  have fne {a b2 : Nat} (ha : a < 7 + trailKeys.length) (hb : b2 < 7 + trailKeys.length)
      (hab : a ≠ b2) : (⟨a, ha⟩ : Fin (7 + trailKeys.length)) ≠ ⟨b2, hb⟩ :=
    fun e => hab (congrArg Fin.val e)
  have hKeyM (r : Nat) (hr : r < trailKeys.length) :
      b.key ⟨7 + r, by omega⟩ = trailKeys[r]'hr := by
    have h2 : (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
        trailKeys)[7 + r]'(by
          show 7 + r < metas.length
          omega) =
        (⟨trailKeys[r]'hr, false⟩ : TxAccMeta) := by
      unfold withdrawMultiMetas
      simp only [List.getElem_append_right (show (withdrawMetas dexKey pflKey ownerKey destKey
          mintKey vaultKey tokKey).length ≤ 7 + r from by
        simp only [withdrawMetas, List.length_cons, List.length_nil]
        omega)]
      simp [withdrawMetas, List.getElem_map]
    exact congrArg TxAccMeta.key h2
  have hAcctM (r : Nat) (hr : r < trailKeys.length) : b.acct ⟨7 + r, by omega⟩ = mktAcct r :=
    slot_acct b (by simpa [hKeyM r hr] using hmkt r hr)
  obtain ⟨hAcct0, hAcct1, hAcct3, hAcct4, hAcct5⟩ : b.acct ⟨0, by omega⟩ = d ∧
      b.acct ⟨1, by omega⟩ = f ∧ b.acct ⟨3, by omega⟩ = dst ∧ b.acct ⟨4, by omega⟩ = mnt ∧
      b.acct ⟨5, by omega⟩ = vlt :=
    ⟨slot_acct b hd, slot_acct b hf, slot_acct b hdst, slot_acct b hmnt, slot_acct b hvlt⟩
  simp only [← hAcct0] at owner size magic dexMint dexVault totCapGe vaultBalGe mintDec pda
  simp only [← hAcct1] at owner size magic linked capGe noOv imOk openLegs
  simp only [← hAcct3] at splOwn splSz destSt destMint destNN splNoOv
  simp only [← hAcct4] at splOwn splSz mintInit mintDec
  simp only [← hAcct5] at splOwn splSz vaultSt vaultMint vaultNN vaultAuth splBal vaultDelegate
  obtain ⟨g0, g1, g3, g4, g5⟩ : Dex.size.toNat ≤ (b.acct ⟨0, by omega⟩).data.size ∧
      portfolioLayout.totalSize.toNat ≤ (b.acct ⟨1, by omega⟩).data.size ∧
      165 ≤ (b.acct ⟨3, by omega⟩).data.size ∧ 82 ≤ (b.acct ⟨4, by omega⟩).data.size ∧
      165 ≤ (b.acct ⟨5, by omega⟩).data.size :=
    ⟨Nat.le_of_eq size.1.symm, Nat.le_of_eq size.2.symm, Nat.le_of_eq splSz.2.2.symm,
      Nat.le_of_eq splSz.2.1.symm, Nat.le_of_eq splSz.1.symm⟩
  have gM (r : Nat) (hr : r < trailKeys.length) :
      Market.size.toNat ≤ (b.acct ⟨7 + r, by omega⟩).data.size := by
    rw [hAcctM r hr]
    exact Nat.le_of_eq (mktSz r hr).symm
  have dis (i j : Fin (7 + trailKeys.length)) (h : i ≠ j) {u v : UInt64}
      (hu : u.toNat ≤ (b.acct i).data.size) (hv : v.toNat ≤ (b.acct j).data.size) :=
    slot_disj88 b h rfl rfl hu hv
  have wr (i : Fin (7 + trailKeys.length))
      (hi : (metas[i.val]'(show i.val < metas.length from by
          rw [hLenM]
          exact i.isLt)).isWritable =
        true := by rfl) :
      metaIsWritable metas (b.key i) = true :=
    metaIsWritable_of_getElem metas (show i.val < metas.length from by
          rw [hLenM]
          exact i.isLt) hi
  have preD := Dex.readBytes_eq_read_pre b (nd ⟨0, by omega⟩) g0
  obtain ⟨preH, preL, -⟩ := portfolioLayout.readBytes_pre b (nd ⟨1, by omega⟩) g1
  have preM (r : Nat) (hr : r < trailKeys.length) :
      Market.readBytes (mktAcct r).data = Market.read b.sPre (b.dataPtr (7 + r)) := by
    have h := Market.readBytes_eq_read_pre b (nd ⟨7 + r, by omega⟩) (gM r hr)
    rwa [hAcctM r hr] at h
  change PortfolioHeader.readBytes (b.acct ⟨1, by omega⟩).data =
    PortfolioHeader.read b.sPre (b.dataPtr 1) at preH
  have k0 : accKey b.sPre (b.slotPtr 0) = dexKey := (fF ⟨0, by omega⟩).key
  have k5 : accKey b.sPre (b.slotPtr 5) = vaultKey := (fF ⟨5, by omega⟩).key
  simp only [preD, preH] at magic linked dexMint dexVault capGe noOv imOk totCapGe vaultBalGe
  simp only [preD, dex_decimals_eq, dex_bump_eq] at mintDec pda
  rw [← k0, ← k5] at pda
  have hSp : b.sPre.stackSp = 0x300000000 := rfl
  have hb := bounds.2.2
  have hIx : (ixSlice b).len.toNat = ix.size := Nat.mod_eq_of_lt (by omega)
  have keys : destKey ≠ vaultKey ∧ mintKey ≠ destKey := by
    have h := distinct
    simp only [List.nodup_cons] at h
    exact ⟨fun e => h.2.2.2.1 (e.symm ▸ (by simp : vaultKey ∈ mintKey :: vaultKey :: tokKey ::
      trailKeys)), fun e => h.2.2.2.1 (e ▸ (by simp : mintKey ∈ mintKey :: vaultKey :: tokKey ::
      trailKeys))⟩
  have trailNd : trailKeys.Nodup := by
    have h := distinct
    simp only [List.nodup_cons] at h
    exact h.2.2.2.2.2.2.2
  let b7 : TxSlotBundle c metas [ownerKey] ix pid 7 := ⟨bounds, by omega,
    fun _ => true, fun i _ => b.hNonDup ⟨i.val, by omega⟩ rfl⟩
  have hparse := parse7_exists b7 (fun _ => rfl)
  have hTrailEq : UInt64.ofNat (metas.length - 7) = UInt64.ofNat trailKeys.length := by
    rw [hLenM]
    simp
  rw [hTrailEq] at hparse
  have fitS (i : Fin (7 + trailKeys.length)) {w : Nat}
      (hw : w ≤ (b.acct ⟨i.val, i.isLt⟩).data.size) :
      (b.slotPtr i.val).toNat + 88 + w < 2 ^ 64 := by
    have := (fF i).fits
    omega
  have fitD5 : (64 : UInt64).toNat + (8 : UInt64).toNat ≤ (b.acct ⟨5, by omega⟩).data.size := by
    have h := splSz.1
    show 64 + 8 ≤ (b.acct ⟨5, by omega⟩).data.size
    omega
  have fitD3 : (64 : UInt64).toNat + (8 : UInt64).toNat ≤ (b.acct ⟨3, by omega⟩).data.size := by
    have h := splSz.2.2
    show 64 + 8 ≤ (b.acct ⟨3, by omega⟩).data.size
    omega
  have fitM45 : (45 : UInt64).toNat + 1 ≤ (b.acct ⟨4, by omega⟩).data.size := by
    have h := splSz.2.1
    show 45 + 1 ≤ (b.acct ⟨4, by omega⟩).data.size
    omega
  have fitM44 : (44 : UInt64).toNat + 1 ≤ (b.acct ⟨4, by omega⟩).data.size := by
    have h := splSz.2.1
    show 44 + 1 ≤ (b.acct ⟨4, by omega⟩).data.size
    omega
  have fitV108 : (108 : UInt64).toNat + 1 ≤ (b.acct ⟨5, by omega⟩).data.size := by
    have h := splSz.1
    show 108 + 1 ≤ (b.acct ⟨5, by omega⟩).data.size
    omega
  have fitD108 : (108 : UInt64).toNat + 1 ≤ (b.acct ⟨3, by omega⟩).data.size := by
    have h := splSz.2.2
    show 108 + 1 ≤ (b.acct ⟨3, by omega⟩).data.size
    omega
  have fitV0 : (0 : UInt64).toNat + 32 ≤ (b.acct ⟨5, by omega⟩).data.size := by
    have h := splSz.1
    show 0 + 32 ≤ (b.acct ⟨5, by omega⟩).data.size
    omega
  have fitD0 : (0 : UInt64).toNat + 32 ≤ (b.acct ⟨3, by omega⟩).data.size := by
    have h := splSz.2.2
    show 0 + 32 ≤ (b.acct ⟨3, by omega⟩).data.size
    omega
  have fitV109 : (109 : UInt64).toNat + 4 ≤ (b.acct ⟨5, by omega⟩).data.size := by
    have h := splSz.1
    show 109 + 4 ≤ (b.acct ⟨5, by omega⟩).data.size
    omega
  have fitD109 : (109 : UInt64).toNat + 4 ≤ (b.acct ⟨3, by omega⟩).data.size := by
    have h := splSz.2.2
    show 109 + 4 ≤ (b.acct ⟨3, by omega⟩).data.size
    omega
  have fitV72 : (72 : UInt64).toNat + 4 ≤ (b.acct ⟨5, by omega⟩).data.size := by
    have h := splSz.1
    show 72 + 4 ≤ (b.acct ⟨5, by omega⟩).data.size
    omega
  have fitV76 : (76 : UInt64).toNat + 32 ≤ (b.acct ⟨5, by omega⟩).data.size := by
    have h := splSz.1
    show 76 + 32 ≤ (b.acct ⟨5, by omega⟩).data.size
    omega
  have fitV32 : (32 : UInt64).toNat + 32 ≤ (b.acct ⟨5, by omega⟩).data.size := by
    have h := splSz.1
    show 32 + 32 ≤ (b.acct ⟨5, by omega⟩).data.size
    omega
  have fitVSpl : 72 ≤ (b.acct ⟨5, by omega⟩).data.size := by
    have h := splSz.1
    omega
  have fitDSpl : 72 ≤ (b.acct ⟨3, by omega⟩).data.size := by
    have h := splSz.2.2
    omega
  have hTrailPos : (0 : UInt64) < UInt64.ofNat trailKeys.length := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show trailKeys.length < 2 ^ 64 by omega)]
    exact hk1
  have hM44 : b.sPre.mem (AccountView.dataPtr (b.slotPtr 4) + 44) =
      b.sPre.mem (AccountView.dataPtr (b.slotPtr 0) + DexOff.decimals) :=
    ((fF ⟨4, by omega⟩).readU8 44 fitM44).trans mintDec
  have hCA : ∀ i : Fin (7 + trailKeys.length), CallerAccount b.sPre (b.slotPtr i.val) :=
    fun i => op7_callerAccount b (nd i)
  have hCW : ∀ i : Fin (7 + trailKeys.length), metaIsWritable metas (b.key i) = true →
      accCallerWritable b.sPre (b.slotPtr i.val) = true :=
    fun i hi => op7_callerWritable b (nd i) hi
  have coreA := op7_core_withdraw_open_multiLeg (dex := b.slotPtr 0) (pfl := b.slotPtr 1)
    (owner := b.slotPtr 2) (destTok := b.slotPtr 3) (mint := b.slotPtr 4) (vaultPda := b.slotPtr 5)
    (tokProg := b.slotPtr 6) (ix := ixSlice b) (progId := b.progIdPtr) (amount := amount)
    (trailStart := b.slotPtr 7) (trailCnt := UInt64.ofNat trailKeys.length) (s := b.sPre)
    hparse rfl rfl (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hCA ⟨5, by omega⟩
      · exact hCA ⟨4, by omega⟩
      · exact hCA ⟨3, by omega⟩)
    (dis ⟨5, by omega⟩ ⟨3, by omega⟩ (fne (by omega) (by omega) (by decide)) (u := 165) (v := 165) g5 g3)
    (dis ⟨5, by omega⟩ ⟨4, by omega⟩ (fne (by omega) (by omega) (by decide)) (u := 165) (v := 82) g5 g4)
    (dis ⟨3, by omega⟩ ⟨4, by omega⟩ (fne (by omega) (by omega) (by decide)) (u := 165) (v := 82) g3 g4)
    (hCW ⟨5, by omega⟩ (wr ⟨5, by omega⟩ rfl))
    (hCW ⟨3, by omega⟩ (wr ⟨3, by omega⟩ rfl)) rfl (hSp ▸ by decide) (hSp ▸ by decide)
    (show (0 : UInt64) ≤ MAX_TX_DATA_ALLOC by decide)
    (show (pubkeyToBytes pid).length = 32 by simp [pubkeyToBytes, u64ToLeBytes])
    (fF ⟨0, by omega⟩).above (Nat.le_of_lt (fitS ⟨0, by omega⟩ g0))
    (fF ⟨1, by omega⟩).above (Nat.le_of_lt (fitS ⟨1, by omega⟩ g1))
    (fF ⟨6, by omega⟩).above (fitS ⟨6, by omega⟩ (Nat.zero_le _))
    (fF ⟨5, by omega⟩).above (fitS ⟨5, by omega⟩ g5)
    (fF ⟨4, by omega⟩).above (fitS ⟨4, by omega⟩ g4)
    (fF ⟨3, by omega⟩).above (fitS ⟨3, by omega⟩ g3)
    (dis ⟨0, by omega⟩ ⟨1, by omega⟩ (fne (by omega) (by omega) (by decide)) g0 g1)
    (dis ⟨0, by omega⟩ ⟨5, by omega⟩ (fne (by omega) (by omega) (by decide)) g0 g5)
    (dis ⟨0, by omega⟩ ⟨4, by omega⟩ (fne (by omega) (by omega) (by decide)) g0 g4)
    (dis ⟨0, by omega⟩ ⟨3, by omega⟩ (fne (by omega) (by omega) (by decide)) g0 g3)
    (dis ⟨0, by omega⟩ ⟨6, by omega⟩ (fne (by omega) (by omega) (by decide)) (v := 0) g0 (Nat.zero_le _))
    (dis ⟨1, by omega⟩ ⟨5, by omega⟩ (fne (by omega) (by omega) (by decide)) g1 g5)
    (dis ⟨1, by omega⟩ ⟨4, by omega⟩ (fne (by omega) (by omega) (by decide)) g1 g4)
    (dis ⟨1, by omega⟩ ⟨3, by omega⟩ (fne (by omega) (by omega) (by decide)) g1 g3)
    (dis ⟨1, by omega⟩ ⟨6, by omega⟩ (fne (by omega) (by omega) (by decide)) (v := 0) g1 (Nat.zero_le _))
    (data_field_disj b (i := ⟨5, by omega⟩) (j := ⟨3, by omega⟩)
      (fne (by omega) (by omega) (by decide)) (nd ⟨5, by omega⟩) (nd ⟨3, by omega⟩)
      fitD5 fitD3)
    (UInt64.le_iff_toNat_le.mpr (hIx ▸ ixLen)) ((readIxWord b 1 ixLen).trans ixAmt)
    (UInt64.lt_iff_toNat_lt.mpr amtPos) ((fF ⟨2, by omega⟩).signer_ne (List.mem_singleton_self _))
    ((fF ⟨0, by omega⟩).writable_ne (wr ⟨0, by omega⟩ rfl))
    ((fF ⟨1, by omega⟩).writable_ne (wr ⟨1, by omega⟩ rfl))
    ((fF ⟨5, by omega⟩).writable_ne (wr ⟨5, by omega⟩ rfl))
    ((fF ⟨3, by omega⟩).writable_ne (wr ⟨3, by omega⟩ rfl))
    ((fF ⟨0, by omega⟩).owned owner.1) ((fF ⟨0, by omega⟩).dataLen.trans (congrArg _ size.1)) magic.1
    ((fF ⟨1, by omega⟩).owned owner.2) ((fF ⟨1, by omega⟩).dataLen.trans (congrArg _ size.2)) magic.2
    (k0.trans linked.1.symm) ((fF ⟨2, by omega⟩).key.trans linked.2.symm)
    (fF ⟨6, by omega⟩).marker (fF ⟨4, by omega⟩).marker (fF ⟨5, by omega⟩).marker
    ((fF ⟨6, by omega⟩).key.trans tokId) ((fF ⟨4, by omega⟩).key.trans dexMint.symm)
    (k5.trans dexVault.symm) (fun e => keys.1 ((fF ⟨3, by omega⟩).key.symm.trans (e.trans k5)))
    (fun e => keys.2 ((fF ⟨4, by omega⟩).key.symm.trans (e.trans (fF ⟨3, by omega⟩).key)))
    (hSp ▸ by decide)
    hTrailPos
  have core := coreA
    ?hLoop capGe noOv imOk totCapGe vaultBalGe
    ((fF ⟨5, by omega⟩).owner.trans splOwn.1) ((fF ⟨4, by omega⟩).owner.trans splOwn.2.1)
    ((fF ⟨3, by omega⟩).owner.trans splOwn.2.2)
    ((fF ⟨5, by omega⟩).dataLen.trans (congrArg _ splSz.1))
    ((fF ⟨4, by omega⟩).dataLen.trans (congrArg _ splSz.2.1))
    ((fF ⟨3, by omega⟩).dataLen.trans (congrArg _ splSz.2.2))
    (((fF ⟨4, by omega⟩).readU8 45 fitM45).trans mintInit)
    hM44
    (((fF ⟨5, by omega⟩).readU8 108 fitV108).trans vaultSt)
    (((fF ⟨3, by omega⟩).readU8 108 fitD108).trans destSt) (by
      have h := ((fF ⟨5, by omega⟩).readPubkey 0 fitV0).trans (vaultMint.trans
        (fF ⟨4, by omega⟩).key.symm)
      simpa only [u64_add_0] using h) (by
      have h := ((fF ⟨3, by omega⟩).readPubkey 0 fitD0).trans (destMint.trans
        (fF ⟨4, by omega⟩).key.symm)
      simpa only [u64_add_0] using h)
    (((fF ⟨5, by omega⟩).readU32 109 fitV109).trans vaultNN)
    (((fF ⟨3, by omega⟩).readU32 109 fitD109).trans destNN)
    (by
      intro tag eq
      exact vaultDelegate ((((fF ⟨5, by omega⟩).readU32 72 fitV72).symm.trans tag))
        (((fF ⟨5, by omega⟩).readPubkey 76 fitV76).symm.trans (eq.trans k5)))
    (((fF ⟨5, by omega⟩).readPubkey 32 fitV32).trans (vaultAuth.trans k5.symm))
    ((fF ⟨5, by omega⟩).splAmount fitVSpl ▸ splBal)
    ((fF ⟨3, by omega⟩).splAmount fitDSpl ▸ splNoOv) pda (k5 ▸ offCurve)
  case hLoop =>
    intro fc sInit hfc hAgInit r0 _ r16 r24 r32 hsp _ _ _ _ _ _
    have hfcNe : fc ≠ 0 := by
      intro e
      rw [e, hSp] at hfc
      simp at hfc
    have roomInit : StackRoom sInit 832 := by
      unfold StackRoom
      rw [hsp, hfc, hSp]
      constructor
      · decide
      · decide
    have ctxHi : fc.toNat + 40 < 2 ^ 64 := by
      rw [hfc, hSp]
      decide
    have spanInit : ∀ j : UInt64, j.toNat < 8 →
        SpanValid (Core.Kernels.legPtrAt (b.dataPtr 1) j) Leg.size := by
      intro j hj
      have v := (b.slot_spanValid (nd ⟨1, by omega⟩)).1
      rw [size.2] at v
      exact portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid v) hj
    have cert : ∀ sF0 : SvmState,
        (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sF0.mem x = sInit.mem x) →
        LiveTrailFacts (b.dataPtr 1) b.progIdPtr (b.slotPtr 7) (UInt64.ofNat trailKeys.length)
          b.sPre.slot sF0 := fun sF0 high =>
      serialized_liveTrailFacts b mktAcct hLenM nd size.2 hAcctM hKeyM trailNd mktOwn mktSz mktMagic
        openLegs sF0 (fun x hx => (high x hx).trans (hAgInit x hx))
    obtain ⟨sEnd, scan, frEnd, envEnd⟩ := freshLoop_multi
      (s := sInit) (p := b.dataPtr 1) (ctx := fc) (slot := b.sPre.slot)
      (trailStart := b.slotPtr 7) (trailCnt := UInt64.ofNat trailKeys.length)
      (progId := b.progIdPtr) hTrailPos r0 r16 r24 r32 hfcNe hsp.symm ctxHi roomInit spanInit cert
    have envEq := envEnd
    change (_, _, _, _, _, _) = (_, _, _, _, _, _) at envEq
    have envEq := Prod.mk.inj envEq
    refine ⟨sEnd, scan, ?_, ?_, ?_, ?_⟩
    · have := frEnd.stack.1
      have := roomInit.1
      omega
    · exact Nat.le_trans frEnd.stack.2 (Nat.le_of_eq (congrArg UInt64.toNat hsp))
    · intro x hx
      exact frEnd.mem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans roomInit.2 hx), id⟩)
    · exact ⟨envEq.1, congrArg Prod.fst envEq.2,
        congrArg (fun x => x.2.1) envEq.2, congrArg (fun x => x.2.2.1) envEq.2,
        congrArg (fun x => x.2.2.2.1) envEq.2, congrArg (fun x => x.2.2.2.2) envEq.2⟩
  obtain ⟨t, run, capOut, totalOut, vaultOut, srcOut, dstOut, frame⟩ := core
  have disp : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    refine (route_serialized bounds (by omega)).trans ?_
    rw [ixOp]
    exact run
  have dIn {i : Fin (7 + trailKeys.length)}
      (hi : i ∈ ([⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩] :
        List (Fin (7 + trailKeys.length)))) {o w : UInt64}
      (fit : o.toNat + w.toNat ≤ (b.acct i).data.size) {x : UInt64}
      (hx : inSpan (b.dataPtr i.val + o) w x) :
      dirtyData b [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩] x :=
    in_dirtyData_padded hi rfl (Nat.le_trans fit (Nat.le_add_right _ _)) hx
  have mem : MemStackOr b.sPre t
      (dirtyData b [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩]) :=
    fun x h => frame x (Nat.le_of_not_gt (not_or.mp h).1)
      (fun hx => (not_or.mp h).2 (dIn (i := ⟨1, by omega⟩) (by simp) (Nat.le_trans (by decide) g1) hx))
      (fun hx => (not_or.mp h).2 (dIn (i := ⟨0, by omega⟩) (by simp) (Nat.le_trans (by decide) g0) hx))
      (fun hx => (not_or.mp h).2 (dIn (i := ⟨0, by omega⟩) (by simp) (Nat.le_trans (by decide) g0) hx))
      (fun hx => (not_or.mp h).2 (dIn (i := ⟨5, by omega⟩) (by simp) (Nat.le_trans (by decide) g5) hx))
      (fun hx => (not_or.mp h).2 (dIn (i := ⟨3, by omega⟩) (by simp) (Nat.le_trans (by decide) g3) hx))
  have ⟨rb0, rb1, rb3, rb5⟩ := And.intro (fwd_commitTx_readback mem ⟨rfl, wr ⟨0, by omega⟩ rfl⟩)
    (And.intro (fwd_commitTx_readback mem ⟨rfl, wr ⟨1, by omega⟩ rfl⟩)
      (And.intro (fwd_commitTx_readback mem ⟨rfl, wr ⟨3, by omega⟩ rfl⟩)
        (fwd_commitTx_readback mem ⟨rfl, wr ⟨5, by omega⟩ rfl⟩)))
  have fSpan : SpanValid (b.dataPtr 1) portfolioLayout.totalSize := by
    have v := (b.slot_spanValid (nd ⟨1, by omega⟩)).1
    rwa [size.2] at v
  have frameT : MemStackOr b.sPre t (fun x => inSpan (b.dataPtr 1 + PflOff.capital) 8 x ∨
      inSpan (b.dataPtr 0 + DexOff.totalCapital) 8 x ∨
      inSpan (b.dataPtr 0 + DexOff.vaultBalance) 8 x ∨ inSpan (b.dataPtr 5 + 64) 8 x ∨
      inSpan (b.dataPtr 3 + 64) 8 x) := fun x h =>
    frame x (Nat.le_of_not_gt (not_or.mp h).1) (fun hx => (not_or.mp h).2 (Or.inl hx))
      (fun hx => (not_or.mp h).2 (Or.inr (Or.inl hx)))
      (fun hx => (not_or.mp h).2 (Or.inr (Or.inr (Or.inl hx))))
      (fun hx => (not_or.mp h).2 (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
      (fun hx => (not_or.mp h).2 (Or.inr (Or.inr (Or.inr (Or.inr hx)))))
  have hFit0 : (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by omega⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (fF ⟨0, by omega⟩).fits
  have hFit1 : (b.slotPtr 1).toNat + 88 + (b.acct ⟨1, by omega⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (fF ⟨1, by omega⟩).fits
  have hFit3 : (b.slotPtr 3).toNat + 88 + (b.acct ⟨3, by omega⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (fF ⟨3, by omega⟩).fits
  have hFit5 : (b.slotPtr 5).toNat + 88 + (b.acct ⟨5, by omega⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (fF ⟨5, by omega⟩).fits
  have hdp0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hdp1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
  have hdp3 : (b.dataPtr 3).toNat = (b.slotPtr 3).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 3) (by omega)
  have hdp5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 5) (by omega)
  have hTotSz : portfolioLayout.totalSize.toNat = 976 := rfl
  have hDexSz : Dex.size.toNat = 136 := rfl
  have hCapOff : PflOff.capital.toNat = 88 := rfl
  have hTcOff : DexOff.totalCapital.toNat = 96 := rfl
  have hVbOff : DexOff.vaultBalance.toNat = 88 := rfl
  have h88dex : (88 + Dex.size).toNat = 224 := by
    rw [u64_add_toNat_noWrap (by decide)]
    rfl
  have h88tot : (88 + portfolioLayout.totalSize).toNat = 1064 := by
    rw [u64_add_toNat_noWrap (by decide)]
    rfl
  have h88spl : (88 + (165 : UInt64)).toNat = 253 := rfl
  have d10 : spansDisjoint (b.slotPtr 1) (88 + portfolioLayout.totalSize) (b.slotPtr 0)
      (88 + Dex.size) :=
    dis ⟨1, by omega⟩ ⟨0, by omega⟩ (fne (by omega) (by omega) (by decide))
      (u := portfolioLayout.totalSize) (v := Dex.size) g1 g0
  have d15 : spansDisjoint (b.slotPtr 1) (88 + portfolioLayout.totalSize) (b.slotPtr 5) (88 + 165) :=
    dis ⟨1, by omega⟩ ⟨5, by omega⟩ (fne (by omega) (by omega) (by decide))
      (u := portfolioLayout.totalSize) (v := 165) g1 g5
  have d13 : spansDisjoint (b.slotPtr 1) (88 + portfolioLayout.totalSize) (b.slotPtr 3) (88 + 165) :=
    dis ⟨1, by omega⟩ ⟨3, by omega⟩ (fne (by omega) (by omega) (by decide))
      (u := portfolioLayout.totalSize) (v := 165) g1 g3
  have legPres (j : Nat) (hj : j < 8) :
      portfolioLayout.readSlotBytes
        ((commitTx c metas [ownerKey] t).acctOrEmpty (b.key ⟨1, by omega⟩)).data j =
        portfolioLayout.readSlotBytes (b.acct ⟨1, by omega⟩).data j := by
    have hjU : (UInt64.ofNat j).toNat < 8 := by
      rw [UInt64.toNat_ofNat']
      omega
    have fr : portfolioLayout.readSlotBytes
        ((commitTx c metas [ownerKey] t).acctOrEmpty (b.key ⟨1, by omega⟩)).data j =
        Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) := by
      simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat] using!
        (TypedArrayAuto.StructArrayLens.slotReadback_codec (L := legLayout) portfolioLayout.elem
          rb1 g1 (by decide) hj).symm
    rw [fr]
    have hvLeg := portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid fSpan) hjU
    have hLegEq : (Core.Kernels.legPtrAt (b.dataPtr 1) (UInt64.ofNat j)).toNat =
        (b.dataPtr 1).toNat + 144 + (UInt64.ofNat j).toNat * 104 := by
      have hjN : (UInt64.ofNat j).toNat = j := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h144 : PortfolioHeader.size.toNat = 144 := rfl
      have h104 : Leg.size.toNat = 104 := rfl
      have hMulLt : (UInt64.ofNat j).toNat * Leg.size.toNat < 2 ^ 64 := by
        rw [hjN, h104]
        omega
      have hNW1 : (b.dataPtr 1).toNat + PortfolioHeader.size.toNat < 2 ^ 64 := by
        have h := fSpan.2
        omega
      have hNW2 : (b.dataPtr 1 + PortfolioHeader.size).toNat +
          ((UInt64.ofNat j) * Leg.size).toNat < 2 ^ 64 := by
        rw [u64_add_toNat_noWrap hNW1, UInt64.toNat_mul, Nat.mod_eq_of_lt hMulLt]
        have h := fSpan.2
        rw [h144, hjN, h104]
        omega
      unfold Core.Kernels.legPtrAt slotAddr
      rw [u64_add_toNat_noWrap hNW2, u64_add_toNat_noWrap hNW1, UInt64.toNat_mul,
        Nat.mod_eq_of_lt hMulLt, h104, h144]
    have hDisj : ∀ x, inSpan (Core.Kernels.legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) Leg.size x →
        ¬ (inSpan (b.dataPtr 1 + PflOff.capital) 8 x ∨
          inSpan (b.dataPtr 0 + DexOff.totalCapital) 8 x ∨
          inSpan (b.dataPtr 0 + DexOff.vaultBalance) 8 x ∨ inSpan (b.dataPtr 5 + 64) 8 x ∨
          inSpan (b.dataPtr 3 + 64) 8 x) := by
      intro x hx hW
      have hx1 := hx.1
      have hx2 := hx.2
      have h104 : Leg.size.toNat = 104 := rfl
      rw [h104] at hx2
      have hCapEq : (b.dataPtr 1 + PflOff.capital).toNat = (b.slotPtr 1).toNat + 176 := by
        rw [u64_add_toNat_noWrap (by omega), hdp1]
        omega
      have hTcEq : (b.dataPtr 0 + DexOff.totalCapital).toNat = (b.slotPtr 0).toNat + 184 := by
        rw [u64_add_toNat_noWrap (by omega), hdp0]
        omega
      have hVbEq : (b.dataPtr 0 + DexOff.vaultBalance).toNat = (b.slotPtr 0).toNat + 176 := by
        rw [u64_add_toNat_noWrap (by omega), hdp0]
        omega
      have hVEq : (b.dataPtr 5 + 64).toNat = (b.slotPtr 5).toNat + 152 := by
        rw [u64_add_toNat_noWrap (by omega), hdp5]
        show (b.slotPtr 5).toNat + 88 + 64 = (b.slotPtr 5).toNat + 152
        omega
      have hDEq : (b.dataPtr 3 + 64).toNat = (b.slotPtr 3).toNat + 152 := by
        rw [u64_add_toNat_noWrap (by omega), hdp3]
        show (b.slotPtr 3).toNat + 88 + 64 = (b.slotPtr 3).toNat + 152
        omega
      have d10' : (b.slotPtr 1).toNat + 1064 ≤ (b.slotPtr 0).toNat ∨
          (b.slotPtr 0).toNat + 224 ≤ (b.slotPtr 1).toNat := by
        have h := d10
        unfold spansDisjoint at h
        rw [h88tot, h88dex] at h
        exact h
      have d15' : (b.slotPtr 1).toNat + 1064 ≤ (b.slotPtr 5).toNat ∨
          (b.slotPtr 5).toNat + 253 ≤ (b.slotPtr 1).toNat := by
        have h := d15
        unfold spansDisjoint at h
        rw [h88tot, h88spl] at h
        exact h
      have d13' : (b.slotPtr 1).toNat + 1064 ≤ (b.slotPtr 3).toNat ∨
          (b.slotPtr 3).toNat + 253 ≤ (b.slotPtr 1).toNat := by
        have h := d13
        unfold spansDisjoint at h
        rw [h88tot, h88spl] at h
        exact h
      rcases hW with h | h | h | h | h
      · have h1 := h.1
        have h2 : x.toNat < (b.dataPtr 1 + PflOff.capital).toNat + 8 := h.2
        omega
      · have h1 := h.1
        have h2 := h.2
        omega
      · have h1 := h.1
        have h2 := h.2
        omega
      · have h1 := h.1
        have h2 := h.2
        omega
      · have h1 := h.1
        have h2 := h.2
        omega
    have hEq : Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) =
        Leg.read b.sPre (Core.Kernels.legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) :=
      Leg.read_eq_of_memStackOr hvLeg frameT hDisj
    rw [hEq]
    exact (preL j hj).symm
  have hk0 : b.key ⟨0, by omega⟩ = dexKey := rfl
  have hk1 : b.key ⟨1, by omega⟩ = pflKey := rfl
  have hk5 : b.key ⟨5, by omega⟩ = vaultKey := rfl
  have hk3 : b.key ⟨3, by omega⟩ = destKey := rfl
  have hPost := op7_post_packaging c ix pid dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
    trailKeys d f dst vlt amount (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
      trailKeys) b t hAcct0 hAcct1 hAcct3 hAcct5 hk0 hk1 hk3 hk5 rb0 rb1 rb3 rb5
    owner.1 owner.2 g0 g1 g3 g5 fitVSpl fitDSpl capOut totalOut vaultOut srcOut dstOut legPres
    (nd ⟨0, by omega⟩) (nd ⟨1, by omega⟩) (nd ⟨3, by omega⟩) (nd ⟨5, by omega⟩)
  have hRO : ∀ (k : Pubkey), k ≠ dexKey → k ≠ pflKey → k ≠ destKey → k ≠ vaultKey →
      ∀ m ∈ (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey trailKeys), m.key = k →
        m.isWritable = false := by
    intro k h0 h1 h3 h5 m hm hmk
    simp only [withdrawMultiMetas, List.mem_append, List.mem_map] at hm
    rcases hm with hm | ⟨x, _, rfl⟩
    · simp [withdrawMetas] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hmk.symm h0
      · exact absurd hmk.symm h1
      · rfl
      · exact absurd hmk.symm h3
      · rfl
      · exact absurd hmk.symm h5
      · rfl
    · rfl
  have hNotWrit : ∀ key, key ≠ dexKey → key ≠ pflKey → key ≠ destKey → key ≠ vaultKey →
      (commitTx c (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey trailKeys) [ownerKey]
        t).accts key = c.accts key :=
    fun k h0 h1 h3 h5 => commitTx_not_writable_eq _ _ _ _
      (metaNotWritable_of_key_readonly (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
        trailKeys) k (hRO k h0 h1 h3 h5))
  refine ⟨t, op7_final_components c ix pid dexKey pflKey ownerKey destKey vaultKey
    (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey trailKeys) t d f dst vlt amount (7 +
      trailKeys.length) b disp run hNotWrit hPost⟩

/-! A concrete long/short cross with two live markets. Token amounts are in the mint's
smallest unit. Slots 0 and 2 hold market IDs 1 and 2, slot 1 is closed, and the
trailing accounts list market 2 before market 1. The vault PDA is the SHA-256 derivation
at bump 254, checked by the kernel. -/

private def twoPid : Pubkey := ⟨10, 0, 0, 0⟩
private def twoDex : Pubkey := ⟨1, 0, 0, 0⟩
private def twoPfl : Pubkey := ⟨2, 0, 0, 0⟩
private def twoOwner : Pubkey := ⟨3, 0, 0, 0⟩
private def twoDest : Pubkey := ⟨4, 0, 0, 0⟩
private def twoMint : Pubkey := ⟨5, 0, 0, 0⟩
private def twoVault : Pubkey :=
  ⟨0x3ffd13eaa3485ed9, 0xc83130eb0316a5b3, 0xc3d9fabf0407cf2e, 0x1cda065669377044⟩
private def twoM0 : Pubkey := ⟨7, 0, 0, 0⟩
private def twoM1 : Pubkey := ⟨8, 0, 0, 0⟩
private def twoMarkets : List Pubkey := [twoM1, twoM0]

private def twoSparseBytes (n : Nat) (cells : List (Nat × UInt8)) : ByteArray :=
  ⟨((List.range n).map fun k => (cells.lookup k).getD 0).toArray⟩

private theorem twoSparseBytes_size (n : Nat) (cells : List (Nat × UInt8)) :
    (twoSparseBytes n cells).size = n := by
  simp [twoSparseBytes, ByteArray.size]

private def twoU32 (off : Nat) (v : UInt32) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8),
   (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8)]

private def twoU64 (off : Nat) (v : UInt64) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8),
   (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8),
   (off + 4, (v >>> 32).toUInt8), (off + 5, (v >>> 40).toUInt8),
   (off + 6, (v >>> 48).toUInt8), (off + 7, (v >>> 56).toUInt8)]

private def twoPubkey (off : Nat) (k : Pubkey) : List (Nat × UInt8) :=
  twoU64 off k.w0 ++ twoU64 (off + 8) k.w1 ++ twoU64 (off + 16) k.w2 ++ twoU64 (off + 24) k.w3


private def twoDexData : ByteArray :=
  twoSparseBytes 136 (twoU32 Dex.magicOff.toNat MAGIC_DEX ++
    twoPubkey Dex.quoteMintOff.toNat twoMint ++ twoPubkey Dex.vaultPdaOff.toNat twoVault ++
    [(Dex.vaultBumpOff.toNat, 254)] ++ twoU64 Dex.vaultBalanceOff.toNat 200 ++
    twoU64 Dex.totalCapitalOff.toNat 100)

private def twoMarketData (marketId price : UInt64) : ByteArray :=
  twoSparseBytes 464 (twoU32 Market.magicOff.toNat MAGIC_MARKET ++
    twoPubkey Market.dexOff.toNat twoDex ++ twoU64 Market.marketIdOff.toNat marketId ++
    twoU64 Market.markPriceOff.toNat price ++
    twoU64 Market.lastOracleSlotOff.toNat 100 ++ twoU64 Market.maxStalenessOff.toNat 10 ++
    twoU64 Market.imBpsOff.toNat 200 ++ twoU64 Market.mmBpsOff.toNat 100 ++
    twoU64 Market.oiLongOff.toNat POS_SCALE ++ twoU64 Market.oiShortOff.toNat POS_SCALE ++
    twoU64 Market.rawBasisLongOff.toNat POS_SCALE ++ twoU64 Market.rawBasisShortOff.toNat POS_SCALE ++
    twoU64 Market.kLongOff.toNat K_ZERO ++ twoU64 Market.kShortOff.toNat K_ZERO ++
    twoU64 Market.adlLongOff.toNat ADL_ONE ++ twoU64 Market.adlShortOff.toNat ADL_ONE ++
    twoU64 Market.activeLegsOff.toNat 1 ++ twoU64 Market.minMmOff.toNat 1)

private def twoLegCells (base : Nat) (key : Pubkey) (marketId : UInt64) (side : UInt8) (mm im : UInt64) :
    List (Nat × UInt8) :=
  [(base + Leg.activeOff.toNat, 1), (base + Leg.sideOff.toNat, side),
    (base + Leg.postOracleOff.toNat, 1)] ++ twoPubkey (base + Leg.marketOff.toNat) key ++
    twoU64 (base + Leg.marketIdOff.toNat) marketId ++ twoU64 (base + Leg.rawBasisOff.toNat) POS_SCALE ++
    twoU64 (base + Leg.entryKOff.toNat) K_ZERO ++
    twoU64 (base + Leg.cachedMmOff.toNat) mm ++ twoU64 (base + Leg.cachedImOff.toNat) im ++
    twoU64 (base + Leg.lockedMmOff.toNat) mm ++ twoU64 (base + Leg.lastRefreshSlotOff.toNat) 100

private def twoPortfolioData : ByteArray :=
  twoSparseBytes 976 (twoU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    [(PortfolioHeader.legCountOff.toNat, 2)] ++ twoPubkey PortfolioHeader.dexOff.toNat twoDex ++
    twoPubkey PortfolioHeader.ownerOff.toNat twoOwner ++ twoU64 PortfolioHeader.capitalOff.toNat 100 ++
    twoU64 PortfolioHeader.totalLockedMmOff.toNat 30 ++ twoU64 PortfolioHeader.totalMmOff.toNat 30 ++
    twoU64 PortfolioHeader.totalImOff.toNat 60 ++ twoLegCells 144 twoM0 1 SIDE_LONG 10 20 ++
    twoLegCells 352 twoM1 2 SIDE_SHORT 20 40)

private def twoTokenData (auth : Pubkey) (amount : UInt64) : ByteArray :=
  twoSparseBytes 165 (twoPubkey 0 twoMint ++ twoPubkey 32 auth ++ twoU64 64 amount ++ [(108, 1)])
private def twoMintData : ByteArray := twoSparseBytes 82 [(45, 1)]

private def twoAccount (key : Pubkey) : ChainAcct :=
  { key := key
    owner := if key = twoDex ∨ key = twoPfl ∨ key = twoM0 ∨ key = twoM1 then twoPid else splTokenProgId
    lamports := 1
    data := if key = twoDex then twoDexData
      else if key = twoPfl then twoPortfolioData
      else if key = twoDest then twoTokenData twoOwner 10
      else if key = twoMint then twoMintData
      else if key = twoVault then twoTokenData twoVault 200
      else if key = twoM0 then twoMarketData 1 1000
      else if key = twoM1 then twoMarketData 2 2000
      else ByteArray.empty
    executable := false }

private def twoKeys : List Pubkey :=
  [twoDex, twoPfl, twoOwner, twoDest, twoMint, twoVault, splTokenProgId, twoM0, twoM1]
private def twoChain : Chain :=
  { slot := 100
    accts := fun key => if key ∈ twoKeys then some (twoAccount key) else none
    keysConsistent := by
      intro key a h
      split at h
      · cases Option.some.inj h
        rfl
      · cases h }
private def twoMetas :=
  withdrawMultiMetas twoDex twoPfl twoOwner twoDest twoMint twoVault splTokenProgId twoMarkets
private def twoIx : ByteArray := ⟨#[7, 5, 0, 0, 0, 0, 0, 0, 0]⟩
private def twoMktAcct (j : Nat) := twoAccount (if j = 0 then twoM1 else twoM0)

private theorem twoLookup (key : Pubkey) (h : key ∈ twoKeys) :
    twoChain.accts key = some (twoAccount key) := by simp [twoChain, h]
private theorem twoSetup : LocalTxSetup twoChain twoMetas [twoOwner] twoIx twoPid := by
  have dataBound (key : Pubkey) : (twoAccount key).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
    dsimp only [twoAccount]
    repeat' split
    all_goals simp [twoDexData, twoPortfolioData, twoTokenData, twoMintData,
      twoMarketData, twoSparseBytes_size, MAX_PERMITTED_DATA_LENGTH]
  refine LocalTxSetup.ofLookups ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro m _ a ha
  dsimp only [twoChain] at ha
  split at ha
  · cases Option.some.inj ha
    exact dataBound m.key
  · cases ha

private theorem twoBump : (Dex.readBytes (twoAccount twoDex).data).vaultBump = 254 := by
  decide +kernel

private theorem twoPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT twoDex 254)
    (pubkeyToBytes twoPid) = pubkeyToBytes twoVault := by decide +kernel
private theorem twoOffCurve : ConcreteIsOffCurvePda twoVault := by
  change ed25519IsOffCurve twoVault = true
  decide +kernel

/-- Non-vacuity through the general constructive theorem and real Op 7 dispatch:
    nine accounts, two non-contiguous refreshed live legs with reversed trailing markets,
    distinct nonzero market IDs, nonzero OI and basis, non-floor MM and IM,
    and an exact five-unit SPL payment. -/
theorem op7_withdraw_two_leg_live_witness :
    twoMetas.length = 9 ∧
    (portfolioLayout.readSlotBytes (twoAccount twoPfl).data 1).active = 0 ∧
    (∀ j : Fin 2, let M := Market.readBytes (twoMktAcct j.val).data
      let L := portfolioLayout.readSlotBytes (twoAccount twoPfl).data (if j.val = 0 then 2 else 0)
      0 < M.oiLong ∧ 0 < M.oiShort ∧ 0 < M.rawBasisLong ∧ 0 < M.rawBasisShort ∧
      M.marketId = (if j.val = 0 then 2 else 1) ∧ L.marketId = M.marketId ∧
      L.market = (if j.val = 0 then twoM1 else twoM0) ∧ 0 < L.rawBasis ∧ M.status = STATUS_ACTIVE ∧
      M.lastOracleSlot = twoChain.slot ∧
      L.lastRefreshSlot = twoChain.slot ∧ M.minMm < L.cachedMm ∧ M.minMm < L.cachedIm) ∧
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx twoChain twoMetas [twoOwner] twoIx twoPid) = .ok () t ∧
      Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO
        (serializeTx twoChain twoMetas [twoOwner] twoIx twoPid) = .ok () t ∧
      (let post := commitTx twoChain twoMetas [twoOwner] t
      (PortfolioHeader.readBytes (post.acctOrEmpty twoPfl).data).capital = 95 ∧
      (post.acctOrEmpty twoVault).splAmount = 195 ∧ (post.acctOrEmpty twoDest).splAmount = 15 ∧
      ∀ j : UInt64, j.toNat < 8 → portfolioLayout.readSlotBytes (post.acctOrEmpty twoPfl).data j.toNat =
        portfolioLayout.readSlotBytes (twoAccount twoPfl).data j.toNat) := by
  have result := op7_withdraw_open_multiLeg_live_constructive twoChain twoPid twoDex twoPfl twoOwner
    twoDest twoMint twoVault splTokenProgId twoMarkets (twoAccount twoDex) (twoAccount twoPfl)
    (twoAccount twoDest) (twoAccount twoMint) (twoAccount twoVault) twoMktAcct twoIx 5
    (bounds := twoSetup.bounds)
    (distinct := by decide +kernel)
    (hd := twoLookup _ (by decide +kernel))
    (hf := twoLookup _ (by decide +kernel))
    (hdst := twoLookup _ (by decide +kernel))
    (hmnt := twoLookup _ (by decide +kernel))
    (hvlt := twoLookup _ (by decide +kernel))
    (hmkt := ?hmkt)
    (ixOp := by decide +kernel)
    (ixLen := by decide +kernel)
    (ixAmt := by decide +kernel)
    (amtPos := by decide +kernel)
    (owner := by decide +kernel)
    (mktOwn := ?mktOwn)
    (mktSz := ?mktSz)
    (mktMagic := ?mktMagic)
    (hk1 := by decide +kernel)
    (hk8 := by decide +kernel)
    (size := by decide +kernel)
    (magic := by decide +kernel)
    (linked := by decide +kernel)
    (tokId := by decide +kernel)
    (dexMint := by decide +kernel)
    (dexVault := by decide +kernel)
    (openLegs := ?openLegs)
    (capGe := by decide +kernel)
    (noOv := by decide +kernel)
    (imOk := by decide +kernel)
    (totCapGe := by decide +kernel)
    (vaultBalGe := by decide +kernel)
    (splOwn := by decide +kernel)
    (splSz := by decide +kernel)
    (mintInit := by decide +kernel)
    (mintDec := by decide +kernel)
    (vaultSt := by decide +kernel)
    (destSt := by decide +kernel)
    (vaultMint := by decide +kernel)
    (destMint := by decide +kernel)
    (vaultNN := by decide +kernel)
    (destNN := by decide +kernel)
    (vaultAuth := by decide +kernel)
    (splBal := by decide +kernel)
    (splNoOv := by decide +kernel)
    (pda := by
      rw [twoBump]
      exact twoPda)
    (offCurve := twoOffCurve)
    (vaultDelegate := by decide +kernel)
  case hmkt =>
    intro r hr
    have cases : r = 0 ∨ r = 1 := by
      change r < 2 at hr
      omega
    rcases cases with rfl | rfl
    all_goals
      simp only [twoMarkets, List.getElem_cons_zero, List.getElem_cons_succ]
      exact twoLookup _ (by decide +kernel)
  case mktOwn =>
    intro r hr
    have cases : r = 0 ∨ r = 1 := by
      change r < 2 at hr
      omega
    rcases cases with rfl | rfl
    all_goals decide +kernel
  case mktSz =>
    intro r hr
    have cases : r = 0 ∨ r = 1 := by
      change r < 2 at hr
      omega
    rcases cases with rfl | rfl
    all_goals decide +kernel
  case mktMagic =>
    intro r hr
    have cases : r = 0 ∨ r = 1 := by
      change r < 2 at hr
      omega
    rcases cases with rfl | rfl
    all_goals decide +kernel
  case openLegs =>
    intro i
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
      omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · right
      right
      refine ⟨⟨1, by decide⟩, ?_⟩
      unfold LiveMarginFits
      decide +kernel
    · left
      decide +kernel
    · right
      right
      refine ⟨⟨0, by decide⟩, ?_⟩
      unfold LiveMarginFits
      decide +kernel
    all_goals
      left
      decide +kernel
  obtain ⟨t, dispatch, handler, _, _, d, f, v, u, hd, hf, hv, hu, _, _, _, _, _, _, _, _, _, _, cap,
    vault, user, legs⟩ := result
  have readP : (commitTx twoChain twoMetas [twoOwner] t).acctOrEmpty twoPfl = f := by
    simp [Chain.acctOrEmpty, twoMetas, hf]
  have readV : (commitTx twoChain twoMetas [twoOwner] t).acctOrEmpty twoVault = v := by
    simp [Chain.acctOrEmpty, twoMetas, hv]
  have readU : (commitTx twoChain twoMetas [twoOwner] t).acctOrEmpty twoDest = u := by
    simp [Chain.acctOrEmpty, twoMetas, hu]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, t, dispatch, handler, ?_⟩
  dsimp only
  rw [readP, readV, readU]
  exact ⟨cap.trans (by decide +kernel), vault.trans (by decide +kernel),
    user.trans (by decide +kernel), legs⟩

end Percolator.Verify.TypedWithdrawOpenMultiLeg

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWithdrawOpenMultiLeg."
