/-
  Percolator.Verify.WindDownReachability.SimpleOps
  Simple & Admin/Vault Opcodes (`Op 4`, `Op 6`, `Op 7`, `Op 8`, `Op 9`, `Op 14`, `Op 16`, `Op 18`, `Op 22`, `Op 24`, `Op 25`).
  Pure Lean 4 kernel ONLY: `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 warnings.
-/
import Percolator.Verify.WindDownReachability.Common

namespace Percolator.Verify.WindDownReachability

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachabilityInternal

private theorem spl_dex_acct1_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    {jSrc jDst : Nat} (h0 : 0 < metas.length) (h1 : 1 < metas.length) (hjSrc : jSrc < metas.length) (hjDst : jDst < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hndSrc : ((txAccSpecs c metas signers)[jSrc]'(by rw [txAccSpecs_length]; exact hjSrc)).isDup = false)
    (hndDst : ((txAccSpecs c metas signers)[jDst]'(by rw [txAccSpecs_length]; exact hjDst)).isDup = false)
    (hne0S : 0 ≠ jSrc) (hne0D : 0 ≠ jDst) (hne1S : 1 ≠ jSrc) (hne1D : 1 ≠ jDst)
    (hWrt0 : metaIsWritable metas (metas[0]'h0).key = true) (hWrt1 : metaIsWritable metas (metas[1]'h1).key = true)
    {dPre a1 : ChainAcct} (hDPre : c.accts (metas[0]'h0).key = some dPre) (hLDPre : isLiveDexAcct df.percProgId dPre)
    (hA1Pre : c.accts (metas[1]'h1).key = some a1)
    {dOff a1Off : UInt64} {isAdd : Bool} {amt : UInt64}
    (hKind : (isLiveMktAcct df.percProgId a1 ∧ acctMktDex a1 = (metas[0]'h0).key ∧
        ((dOff = DexOff.totalInsurance ∧ a1Off = MktOff.insurance) ∨ (dOff = DexOff.totalBuffer ∧ a1Off = MktOff.buffer) ∨ (dOff = DexOff.totalRewards ∧ a1Off = MktOff.rewardAccrued))) ∨
      (isLivePflAcct df.percProgId a1 ∧ acctPflDex a1 = (metas[0]'h0).key ∧ dOff = DexOff.totalCapital ∧ a1Off = PflOff.capital))
    (hSrcSpl : (c.acctOrEmpty (metas[jSrc]'hjSrc).key).owner = splTokenProgId)
    (hDstSpl : (c.acctOrEmpty (metas[jDst]'hjDst).key).owner = splTokenProgId)
    (hSrcSz : (c.acctOrEmpty (metas[jSrc]'hjSrc).key).data.size = 165)
    (hDstSz : (c.acctOrEmpty (metas[jDst]'hjDst).key).data.size = 165)
    (hDDelta : (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + dOff)).toNat =
      if isAdd then (byteArrayReadU64 dPre.data dOff.toNat).toNat + amt.toNat else (byteArrayReadU64 dPre.data dOff.toNat).toNat - amt.toNat)
    (hA1Delta : (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + a1Off)).toNat =
      if isAdd then (byteArrayReadU64 a1.data a1Off.toNat).toNat + amt.toNat else (byteArrayReadU64 a1.data a1Off.toNat).toNat - amt.toNat)
    (hSubLe : isAdd = false → amt.toNat ≤ (byteArrayReadU64 a1.data a1Off.toNat).toNat ∧ amt.toNat ≤ (byteArrayReadU64 dPre.data dOff.toNat).toNat)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + dOff) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + a1Off) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc) + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst) + 64) 8 x →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst + ABI.accLamportsOffset) 8 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key
  let kSrc := (metas[jSrc]'hjSrc).key; let kDst := (metas[jDst]'hjDst).key
  let p0 := accPtr ACC_MEM_LO specs 0; let p1 := accPtr ACC_MEM_LO specs 1
  let pSrc := accPtr ACC_MEM_LO specs jSrc; let pDst := accPtr ACC_MEM_LO specs jDst
  let dData := AccountView.dataPtr p0; let a1Data := AccountView.dataPtr p1
  have hS0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hS1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hSSrc := serializeTx_slot_info c metas signers ix df.percProgId hB hjSrc hndSrc
  have hSDst := serializeTx_slot_info c metas signers ix df.percProgId hB hjDst hndDst
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hp0Lo : ACC_MEM_LO.toNat ≤ p0.toNat := hS0.1
  have hp1Lo : ACC_MEM_LO.toNat ≤ p1.toNat := hS1.1
  have hpSrcLo : ACC_MEM_LO.toNat ≤ pSrc.toNat := hSSrc.1
  have hpDstLo : ACC_MEM_LO.toNat ≤ pDst.toNat := hSDst.1
  have hp0Hi : p0.toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 < 2 ^ 64 := hS0.2.1
  have hp1Hi : p1.toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 < 2 ^ 64 := hS1.2.1
  have hpSrcHi : pSrc.toNat + 88 + 165 + 10240 < 2 ^ 64 := by
    have h := hSSrc.2.1; change (accPtr ACC_MEM_LO specs jSrc).toNat + 88 + (c.acctOrEmpty (metas[jSrc]'hjSrc).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at h
    have hsz : (c.acctOrEmpty (metas[jSrc]'hjSrc).key).data.size = 165 := hSrcSz
    rw [hsz, hMaxP] at h; exact h
  have hpDstHi : pDst.toNat + 88 + 165 + 10240 < 2 ^ 64 := by
    have h := hSDst.2.1; change (accPtr ACC_MEM_LO specs jDst).toNat + 88 + (c.acctOrEmpty (metas[jDst]'hjDst).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at h
    have hsz : (c.acctOrEmpty (metas[jDst]'hjDst).key).data.size = 165 := hDstSz
    rw [hsz, hMaxP] at h; exact h
  have hPD0 : dData.toNat = p0.toNat + 88 := dataPtr_toNat_of_lt (a := p0) (by omega)
  have hPD1 : a1Data.toNat = p1.toNat + 88 := dataPtr_toNat_of_lt (a := p1) (by omega)
  have hPDSrc : (AccountView.dataPtr pSrc).toNat = pSrc.toNat + 88 := dataPtr_toNat_of_lt (a := pSrc) (by omega)
  have hPDDst : (AccountView.dataPtr pDst).toNat = pDst.toNat + 88 := dataPtr_toNat_of_lt (a := pDst) (by omega)
  have hOr0 : (c.acctOrEmpty k0).data.size = 136 := by unfold Chain.acctOrEmpty; rw [hDPre, hLDPre.2.1]; rfl
  have hOr1 : (c.acctOrEmpty k1).data.size = a1.data.size := by unfold Chain.acctOrEmpty; rw [hA1Pre]
  have hdFit : dOff.toNat + 8 ≤ (c.acctOrEmpty k0).data.size := by
    rw [hOr0]; rcases hKind with ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, _, rfl, _⟩ <;> decide
  have ha1Fit : a1Off.toNat + 8 ≤ (c.acctOrEmpty k1).data.size := by
    rw [hOr1]; rcases hKind with ⟨hLM, _, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨hLP, _, _, rfl⟩
    · rw [hLM.2.1]; decide
    · rw [hLM.2.1]; decide
    · rw [hLM.2.1]; decide
    · rw [hLP.2.1]; decide
  have h64n : (64 : UInt64).toNat = 64 := rfl
  have h65n : (65 : UInt64).toNat = 65 := rfl
  have h72n : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hDisjSub : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      ∀ {x}, inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      (j ≠ 0 → ¬ inSpan (dData + dOff) 8 x ∧ ¬ inSpan (dData + DexOff.vaultBalance) 8 x) ∧
      (j ≠ 1 → ¬ inSpan (a1Data + a1Off) 8 x) ∧
      (j ≠ jSrc → ¬ inSpan (AccountView.dataPtr pSrc + 64) 65 x ∧ ¬ inSpan (pSrc + ABI.accLamportsOffset) 8 x) ∧
      (j ≠ jDst → ¬ inSpan (AccountView.dataPtr pDst + 64) 8 x ∧ ¬ inSpan (pDst + ABI.accLamportsOffset) 8 x) := by
    intro j hj hnd x hIn
    have hD := fun {j2 : Nat} (hj2 : j2 < metas.length) (hne : j ≠ j2)
        (hnd2 : ((txAccSpecs c metas signers)[j2]'(by rw [txAccSpecs_length]; exact hj2)).isDup = false)
        (hIn2 : inSlotFull (accPtr ACC_MEM_LO specs j2) (c.acctOrEmpty (metas[j2]'hj2).key).data.size x) =>
      inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj hj2 hne hnd hnd2 hIn2 hIn
    have hSrc65 : ∀ y, inSpan (AccountView.dataPtr pSrc + 64) 65 y → inSlotFull pSrc (c.acctOrEmpty kSrc).data.size y := fun y hy => by
      have hA := u64_add_toNat_noWrap (a := AccountView.dataPtr pSrc) (b := 64) (by rw [hPDSrc]; omega)
      unfold inSpan at hy; unfold inSlotFull inSpanNat; rw [hA, hPDSrc, h64n, h65n] at hy; rw [hSrcSz]; omega
    have hSrcL : ∀ y, inSpan (pSrc + ABI.accLamportsOffset) 8 y → inSlotFull pSrc (c.acctOrEmpty kSrc).data.size y := fun y hy => by
      have hA := u64_add_toNat_noWrap (a := pSrc) (b := ABI.accLamportsOffset) (by omega)
      unfold inSpan at hy; unfold inSlotFull inSpanNat; rw [hA, h72n, h8n] at hy; omega
    have hDst8 : ∀ y, inSpan (AccountView.dataPtr pDst + 64) 8 y → inSlotFull pDst (c.acctOrEmpty kDst).data.size y := fun y hy => by
      have hA := u64_add_toNat_noWrap (a := AccountView.dataPtr pDst) (b := 64) (by rw [hPDDst]; omega)
      unfold inSpan at hy; unfold inSlotFull inSpanNat; rw [hA, hPDDst, h64n, h8n] at hy; rw [hDstSz]; omega
    have hDstL : ∀ y, inSpan (pDst + ABI.accLamportsOffset) 8 y → inSlotFull pDst (c.acctOrEmpty kDst).data.size y := fun y hy => by
      have hA := u64_add_toNat_noWrap (a := pDst) (b := ABI.accLamportsOffset) (by omega)
      unfold inSpan at hy; unfold inSlotFull inSpanNat; rw [hA, h72n, h8n] at hy; omega
    exact ⟨fun hne => ⟨fun h => hD h0 hne hnd0 (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 hdFit h),
        fun h => hD h0 hne hnd0 (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0]; decide) h)⟩,
      fun hne => fun h => hD h1 hne hnd1 (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 ha1Fit h),
      fun hne => ⟨fun h => hD hjSrc hne hndSrc (hSrc65 x h), fun h => hD hjSrc hne hndSrc (hSrcL x h)⟩,
      fun hne => ⟨fun h => hD hjDst hne hndDst (hDst8 x h), fun h => hD hjDst hne hndDst (hDstL x h)⟩⟩
  have hMemFull : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (j ≠ 0 → j ≠ 1 → j ≠ jSrc → j ≠ jDst → ∀ x, inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → sPost.mem x = sPre.mem x) := by
    intro j hj hnd h0n h1n hSn hDn x hIn
    have hS := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hD := hDisjSub j hj hnd hIn
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSlotFull inSpanNat at hIn; exact Nat.le_trans hS.1 hIn.1
    exact hMem x hLo (hD.1 h0n).1 (hD.1 h0n).2 (hD.2.1 h1n)
      (hD.2.2.1 hSn).1 (hD.2.2.2 hDn).1 (hD.2.2.1 hSn).2 (hD.2.2.2 hDn).2
  have hHdrEq : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (j = 0 ∨ j = 1 ∨ j = jSrc ∨ j = jDst) →
      ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO specs j) x → sPost.mem x = sPre.mem x := by
    intro j hj hnd _ x hOx
    have hS := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hJHi : (accPtr ACC_MEM_LO specs j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 < 2 ^ 64 := hS.2.1
    have hJLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat := hS.1
    have h40n : (40 : UInt64).toNat = 40 := rfl
    have h80n : (80 : UInt64).toNat = 80 := rfl
    have h40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs j) (b := 40) (by omega)
    have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs j) (b := 80) (by omega)
    have h72w := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs j) (b := ABI.accLamportsOffset) (by omega)
    have hOxNat : (accPtr ACC_MEM_LO specs j).toNat + 40 ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO specs j).toNat + 72 ∨
        (accPtr ACC_MEM_LO specs j).toNat + 80 ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO specs j).toNat + 88 := by
      unfold inSlotOwnerDataLen inSpanNat at hOx; rcases hOx with h | h
      · rw [h40] at h; exact Or.inl h
      · rw [h80] at h; exact Or.inr h
    have hIn : inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      unfold inSlotFull inSpanNat; rcases hOxNat with h | h <;> omega
    have hDis := hDisjSub j hj hnd hIn
    have hPDJ := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs j) (by omega)
    have hNoData : ∀ (aOff w : UInt64), aOff.toNat + w.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs j) + aOff) w x := fun aOff w hF hin => by
      have hAdd := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO specs j)) (b := aOff) (by rw [hPDJ]; omega)
      unfold inSpan at hin; rw [hAdd, hPDJ] at hin; rcases hOxNat with h | h <;> omega
    have hNoLam : ¬ inSpan (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset) 8 x := fun hin => by
      unfold inSpan at hin; rw [h72w, h72n] at hin; rcases hOxNat with h | h <;> omega
    refine hMem x (by rcases hOxNat with h | h <;> omega)
      (if hj0 : j = 0 then by subst hj0; exact hNoData dOff 8 hdFit else (hDis.1 hj0).1)
      (if hj0 : j = 0 then by subst hj0; exact hNoData DexOff.vaultBalance 8 (by rw [hOr0]; decide) else (hDis.1 hj0).2)
      (if hj1 : j = 1 then by subst hj1; exact hNoData a1Off 8 ha1Fit else hDis.2.1 hj1)
      (if hjs : j = jSrc then by subst hjs; exact hNoData 64 65 (by rw [hSrcSz]; decide) else (hDis.2.2.1 hjs).1)
      (if hjd : j = jDst then by subst hjd; exact hNoData 64 8 (by rw [hDstSz]; decide) else (hDis.2.2.2 hjd).1)
      (if hjs : j = jSrc then by subst hjs; exact hNoLam else (hDis.2.2.1 hjs).2)
      (if hjd : j = jDst then by subst hjd; exact hNoLam else (hDis.2.2.2 hjd).2)
  have hNe01 : k0 ≠ k1 := fun e => by
    have hek : (metas[0]'h0).key = (metas[1]'h1).key := e
    rw [hek, hA1Pre] at hDPre; cases hDPre
    rcases hKind with ⟨hLM, _⟩ | ⟨hLP, _⟩
    · exact isLiveDexAcct_not_mkt hLDPre hLM
    · exact isLiveDexAcct_not_pfl hLDPre hLP
  have hdPreSz : dPre.data.size = 136 := hLDPre.2.1
  have hS0Data : ∀ i : Nat, i < dPre.data.size →
      (¬ (dOff.toNat ≤ i ∧ i < dOff.toNat + 8)) → (¬ (DexOff.vaultBalance.toNat ≤ i ∧ i < DexOff.vaultBalance.toNat + 8)) →
      sPost.mem (dData + UInt64.ofNat i) = sPre.mem (dData + UInt64.ofNat i) := fun i hi hn1 hn2 => by
    have hi136 : i < 136 := hdPreSz ▸ hi
    have hx := u64_add_ofNat_toNat_noWrap (a := dData) (k := i) (by rw [hPD0]; omega)
    have hIn0 : inSlotFull p0 (c.acctOrEmpty k0).data.size (dData + UInt64.ofNat i) := by
      unfold inSlotFull inSpanNat; rw [hx, hPD0, hOr0]; omega
    have hDis := hDisjSub 0 h0 hnd0 hIn0
    have hnSpan : ∀ (o : UInt64), o.toNat + 8 ≤ 136 → ¬ (o.toNat ≤ i ∧ i < o.toNat + 8) → ¬ inSpan (dData + o) 8 (dData + UInt64.ofNat i) := fun o ho hno hin => by
      have hoA := u64_add_toNat_noWrap (a := dData) (b := o) (by rw [hPD0]; omega)
      unfold inSpan at hin; rw [hoA, hx] at hin; omega
    exact hMem _ (by rw [hx, hPD0]; omega)
      (hnSpan dOff (by rcases hKind with ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, _, rfl, _⟩ <;> decide) hn1)
      (hnSpan DexOff.vaultBalance (by decide) hn2)
      (hDis.2.1 (by omega)) (hDis.2.2.1 hne0S).1 (hDis.2.2.2 hne0D).1 (hDis.2.2.1 hne0S).2 (hDis.2.2.2 hne0D).2
  have ha1SzGe : 464 ≤ a1.data.size := by rcases hKind with ⟨hLM, _⟩ | ⟨hLP, _⟩; rw [hLM.2.1]; decide; rw [hLP.2.1]; decide
  have ha1SzLe : a1.data.size ≤ 976 := by rcases hKind with ⟨hLM, _⟩ | ⟨hLP, _⟩; rw [hLM.2.1]; decide; rw [hLP.2.1]; decide
  have hS1Data : ∀ i : Nat, i < a1.data.size → ¬ (a1Off.toNat ≤ i ∧ i < a1Off.toNat + 8) →
      sPost.mem (a1Data + UInt64.ofNat i) = sPre.mem (a1Data + UInt64.ofNat i) := fun i hi hn1 => by
    have hx := u64_add_ofNat_toNat_noWrap (a := a1Data) (k := i) (by rw [hPD1]; omega)
    have hIn1 : inSlotFull p1 (c.acctOrEmpty k1).data.size (a1Data + UInt64.ofNat i) := by
      unfold inSlotFull inSpanNat; rw [hx, hPD1, hOr1]; omega
    have hDis := hDisjSub 1 h1 hnd1 hIn1
    have ha1OffB : a1Off.toNat + 8 ≤ a1.data.size := by rw [← hOr1]; exact ha1Fit
    have hno : ¬ inSpan (a1Data + a1Off) 8 (a1Data + UInt64.ofNat i) := fun hin => by
      have hoA := u64_add_toNat_noWrap (a := a1Data) (b := a1Off) (by rw [hPD1]; omega)
      unfold inSpan at hin; rw [hoA, hx] at hin; omega
    exact hMem _ (by rw [hx, hPD1]; omega)
      (hDis.1 (by omega)).1 (hDis.1 (by omega)).2 hno (hDis.2.2.1 hne1S).1 (hDis.2.2.2 hne1D).1 (hDis.2.2.1 hne1S).2 (hDis.2.2.2 hne1D).2
  obtain ⟨dPost, hdPost, hdOwn, hdSz, _, hdByte, _, _, hdU64, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost
    k0 dPre hB hDPre 0 h0 rfl hnd0 hWrt0 (fun x hx => hHdrEq 0 h0 hnd0 (Or.inl rfl) x (Or.inl hx)) (fun x hx => hHdrEq 0 h0 hnd0 (Or.inl rfl) x (Or.inr hx))
  obtain ⟨a1Post, ha1Post, ha1Own, ha1Sz, _, ha1Byte, _, _, ha1U64, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost
    k1 a1 hB hA1Pre 1 h1 rfl hnd1 hWrt1 (fun x hx => hHdrEq 1 h1 hnd1 (Or.inr (Or.inl rfl)) x (Or.inl hx)) (fun x hx => hHdrEq 1 h1 hnd1 (Or.inr (Or.inl rfl)) x (Or.inr hx))
  have hOr0Eq : c.acctOrEmpty (metas[0]'h0).key = dPre := by unfold Chain.acctOrEmpty; rw [hDPre]
  have hOr1Eq : c.acctOrEmpty (metas[1]'h1).key = a1 := by unfold Chain.acctOrEmpty; rw [hA1Pre]
  have hdByteEq : ∀ i : Nat, i < 136 → ¬ (dOff.toNat ≤ i ∧ i < dOff.toNat + 8) → ¬ (DexOff.vaultBalance.toNat ≤ i ∧ i < DexOff.vaultBalance.toNat + 8) →
      byteArrayRead dPost.data i = byteArrayRead dPre.data i := fun i hi hn1 hn2 => by
    have hi0 : i < dPre.data.size := by rw [hdPreSz]; exact hi
    rw [hdByte i hi0, hS0Data i hi0 hn1 hn2]
    dsimp only [dData, p0, specs, sPre]
    rw [← hOr0Eq]; exact hS0.2.2.2.2.2.2.2.2.2 i (by rw [hOr0Eq]; exact hi0)
  have ha1ByteEq : ∀ i : Nat, i < a1.data.size → ¬ (a1Off.toNat ≤ i ∧ i < a1Off.toNat + 8) →
      byteArrayRead a1Post.data i = byteArrayRead a1.data i := fun i hi hn1 => by
    rw [ha1Byte i hi, hS1Data i hi hn1]
    dsimp only [a1Data, p1, specs, sPre]
    rw [← hOr1Eq]; exact hS1.2.2.2.2.2.2.2.2.2 i (by rw [hOr1Eq]; exact hi)
  have hDFEq : ∀ (o : UInt64), o.toNat + 8 ≤ 136 → (o.toNat + 8 ≤ dOff.toNat ∨ dOff.toNat + 8 ≤ o.toNat) →
      (o.toNat + 8 ≤ DexOff.vaultBalance.toNat ∨ DexOff.vaultBalance.toNat + 8 ≤ o.toNat) →
      byteArrayReadU64 dPost.data o.toNat = byteArrayReadU64 dPre.data o.toNat := fun o ho h1 h2 =>
    Spec.byteArrayReadU64_eq_of_bytes fun j hj => hdByteEq (o.toNat + j) (by omega) (by omega) (by omega)
  have hdGe8 : 8 ≤ dOff.toNat := by rcases hKind with ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, _, rfl, _⟩ <;> decide
  have hVBn : DexOff.vaultBalance.toNat = 88 := rfl
  have hdMag' : acctMagic dPost = MAGIC_DEX := by
    unfold acctMagic; rw [← hLDPre.2.2]; exact Spec.byteArrayReadU32_eq_of_bytes fun j hj => by
      simpa [Nat.zero_add] using hdByteEq j (by omega) (by omega) (by rw [hVBn]; omega)
  have hLDPost : isLiveDexAcct df.percProgId dPost := ⟨hdOwn.trans hLDPre.1, hdSz.trans hLDPre.2.1, hdMag'⟩
  have hSrcOwn' : ∀ a', (commitTx c metas signers sPost).accts kSrc = some a' → a'.owner ≠ df.percProgId :=
    spl_slot_owner_preserved hB hjSrc hndSrc hSrcSpl fun x hx => hHdrEq jSrc hjSrc hndSrc (Or.inr (Or.inr (Or.inl rfl))) x hx
  have hDstOwn' : ∀ a', (commitTx c metas signers sPost).accts kDst = some a' → a'.owner ≠ df.percProgId :=
    spl_slot_owner_preserved hB hjDst hndDst hDstSpl fun x hx => hHdrEq jDst hjDst hndDst (Or.inr (Or.inr (Or.inr rfl))) x hx
  have ha1Ge72 : 72 ≤ a1Off.toNat := by rcases hKind with ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, _, _, rfl⟩ <;> decide
  have ha1Lo : ∀ i : Nat, i < 72 → byteArrayRead a1Post.data i = byteArrayRead a1.data i := fun i hi => ha1ByteEq i (by omega) (by omega)
  have ha1MagEq : acctMagic a1Post = acctMagic a1 := Spec.byteArrayReadU32_eq_of_bytes fun j hj => by simpa [Nat.zero_add] using ha1Lo j (by omega)
  have hLBeq : isLiveDexMktBool df a1Post = isLiveDexMktBool df a1 := by
    have hDx' : acctMktDex a1Post = acctMktDex a1 := Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => by
      have : MktOff.dex.toNat = 16 := rfl; rw [this]; exact ha1Lo (16 + j) (by omega)
    by_cases hLB : isLiveDexMktBool df a1 = true
    · have hLM := (isLiveDexMktBool_eq_true_iff.mp hLB).1
      rw [hLB, isLiveDexMktBool_eq_true_iff.mpr ⟨⟨ha1Own.trans hLM.1, ha1Sz.trans hLM.2.1, ha1MagEq.trans hLM.2.2⟩, hDx'.trans (isLiveDexMktBool_eq_true_iff.mp hLB).2⟩]
    · have hLB' : isLiveDexMktBool df a1Post = false := Bool.eq_false_iff.mpr fun h => hLB (by
        have hLM' := (isLiveDexMktBool_eq_true_iff.mp h).1
        exact isLiveDexMktBool_eq_true_iff.mpr ⟨⟨ha1Own ▸ hLM'.1, ha1Sz ▸ hLM'.2.1, ha1MagEq ▸ hLM'.2.2⟩, hDx' ▸ (isLiveDexMktBool_eq_true_iff.mp h).2⟩)
      rw [hLB', Bool.eq_false_iff.mpr hLB]
  have hPBeq : isLiveDexPflBool df a1Post = isLiveDexPflBool df a1 := by
    have hDx' : acctPflDex a1Post = acctPflDex a1 := Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => by
      have : PflOff.dex.toNat = 24 := rfl; rw [this]; exact ha1Lo (24 + j) (by omega)
    by_cases hPB : isLiveDexPflBool df a1 = true
    · have hLP := (isLiveDexPflBool_eq_true_iff.mp hPB).1
      rw [hPB, isLiveDexPflBool_eq_true_iff.mpr ⟨⟨ha1Own.trans hLP.1, ha1Sz.trans hLP.2.1, ha1MagEq.trans hLP.2.2⟩, hDx'.trans (isLiveDexPflBool_eq_true_iff.mp hPB).2⟩]
    · have hPB' : isLiveDexPflBool df a1Post = false := Bool.eq_false_iff.mpr fun h => hPB (by
        have hLP' := (isLiveDexPflBool_eq_true_iff.mp h).1
        exact isLiveDexPflBool_eq_true_iff.mpr ⟨⟨ha1Own ▸ hLP'.1, ha1Sz ▸ hLP'.2.1, ha1MagEq ▸ hLP'.2.2⟩, hDx' ▸ (isLiveDexPflBool_eq_true_iff.mp h).2⟩)
      rw [hPB', Bool.eq_false_iff.mpr hPB]
  have hDEx : ∃ a0, c.accts df.dexKey = some a0 := Exists.elim hInv.2.2.2.1 fun d hd => ⟨d, hd.1⟩
  have hSrcFull : ∀ x, inSpan (AccountView.dataPtr pSrc + 64) 65 x →
      inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc) (c.acctOrEmpty (metas[jSrc]'hjSrc).key).data.size x := fun x h => by
    have hA := u64_add_toNat_noWrap (a := AccountView.dataPtr pSrc) (b := 64) (by rw [hPDSrc]; omega)
    change inSpan (AccountView.dataPtr pSrc + 64) 65 x at h
    unfold inSpan at h; unfold inSlotFull inSpanNat; rw [hA, hPDSrc] at h
    have hsz : (c.acctOrEmpty (metas[jSrc]'hjSrc).key).data.size = 165 := hSrcSz
    rw [hsz]; change pSrc.toNat ≤ x.toNat ∧ x.toNat < pSrc.toNat + _; omega
  have hDstFull : ∀ x, inSpan (AccountView.dataPtr pDst + 64) 8 x →
      inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst) (c.acctOrEmpty (metas[jDst]'hjDst).key).data.size x := fun x h => by
    have hA := u64_add_toNat_noWrap (a := AccountView.dataPtr pDst) (b := 64) (by rw [hPDDst]; omega)
    change inSpan (AccountView.dataPtr pDst + 64) 8 x at h
    unfold inSpan at h; unfold inSlotFull inSpanNat; rw [hA, hPDDst] at h
    have hsz : (c.acctOrEmpty (metas[jDst]'hjDst).key).data.size = 165 := hDstSz
    rw [hsz]; change pDst.toNat ≤ x.toNat ∧ x.toNat < pDst.toNat + _; omega
  have hSrcLamFull : ∀ x, inSpan (pSrc + ABI.accLamportsOffset) 8 x →
      inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc) (c.acctOrEmpty (metas[jSrc]'hjSrc).key).data.size x := fun x h => by
    have hA := u64_add_toNat_noWrap (a := pSrc) (b := ABI.accLamportsOffset) (by omega)
    change inSpan (pSrc + ABI.accLamportsOffset) 8 x at h
    unfold inSpan at h; unfold inSlotFull inSpanNat; rw [hA, h72n] at h; change pSrc.toNat ≤ x.toNat ∧ x.toNat < pSrc.toNat + _; omega
  have hDstLamFull : ∀ x, inSpan (pDst + ABI.accLamportsOffset) 8 x →
      inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst) (c.acctOrEmpty (metas[jDst]'hjDst).key).data.size x := fun x h => by
    have hA := u64_add_toNat_noWrap (a := pDst) (b := ABI.accLamportsOffset) (by omega)
    change inSpan (pDst + ABI.accLamportsOffset) 8 x at h
    unfold inSpan at h; unfold inSlotFull inSpanNat; rw [hA, h72n] at h; change pDst.toNat ≤ x.toNat ∧ x.toNat < pDst.toNat + _; omega
  have hdOffB : dOff.toNat + 8 ≤ dPre.data.size := by rw [hdPreSz]; rcases hKind with ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, _, rfl, _⟩ <;> decide
  have ha1OffB : a1Off.toNat + 8 ≤ a1.data.size := by rw [← hOr1]; exact ha1Fit
  by_cases hKD : k0 = df.dexKey
  · have hCleanPair : ∀ k a, k ≠ df.dexKey → k ≠ k1 →
        (c.accts k = some a → a.owner = df.percProgId → acctMagic a ≠ 0 → (commitTx c metas signers sPost).accts k = some a) ∧
        ((commitTx c metas signers sPost).accts k = some a → a.owner = df.percProgId →
          (acctMagic a = MAGIC_MARKET ∨ acctMagic a = MAGIC_PORTFOLIO ∨ k = df.dexKey) → c.accts k = some a) := fun k a hnd hnk1 => by
      by_cases hS : k = kSrc
      · subst hS; exact ⟨fun hA hO _ => absurd (hO.symm.trans (by
          obtain ⟨_, hA0, hOS⟩ := not_none_of_acctOrEmpty_owner_spl hSrcSpl; rw [hA] at hA0; cases hA0; exact hOS)) df.percProgNeSpl,
          fun hP hO _ => absurd hO (hSrcOwn' a hP)⟩
      by_cases hD : k = kDst
      · subst hD; exact ⟨fun hA hO _ => absurd (hO.symm.trans (by
          obtain ⟨_, hA0, hOD⟩ := not_none_of_acctOrEmpty_owner_spl hDstSpl; rw [hA] at hA0; cases hA0; exact hOD)) df.percProgNeSpl,
          fun hP hO _ => absurd hO (hDstOwn' a hP)⟩
      exact dirty_mem_clean_pair hB (fun x => x = k0 ∨ x = k1 ∨ x = kSrc ∨ x = kDst)
        hDEx (fun x hx hDirty => by
          rw [hMem x hx
            (fun h => hDirty 0 h0 hnd0 (Or.inl rfl) (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 hdFit h))
            (fun h => hDirty 0 h0 hnd0 (Or.inl rfl) (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0]; decide) h))
            (fun h => hDirty 1 h1 hnd1 (Or.inr (Or.inl rfl)) (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 ha1Fit h))
            (fun h => hDirty jSrc hjSrc hndSrc (Or.inr (Or.inr (Or.inl rfl))) (hSrcFull x h))
            (fun h => hDirty jDst hjDst hndDst (Or.inr (Or.inr (Or.inr rfl))) (hDstFull x h))
            (fun h => hDirty jSrc hjSrc hndSrc (Or.inr (Or.inr (Or.inl rfl))) (hSrcLamFull x h))
            (fun h => hDirty jDst hjDst hndDst (Or.inr (Or.inr (Or.inr rfl))) (hDstLamFull x h))])
        k a (by rintro (rfl | rfl | rfl | rfl) <;> contradiction)
    have hDNatPost : (byteArrayReadU64 dPost.data dOff.toNat).toNat = (sPost.readU64 (dData + dOff)).toNat := by
      rw [hdU64 dOff.toNat hdOffB, UInt64.ofNat_toNat]
    have hA1NatPost : (byteArrayReadU64 a1Post.data a1Off.toNat).toNat = (sPost.readU64 (a1Data + a1Off)).toNat := by
      rw [ha1U64 a1Off.toNat ha1OffB, UInt64.ofNat_toNat]
    have hdNxt : acctDexNextMarketId dPost = acctDexNextMarketId dPre :=
      hDFEq DexOff.nextMarketId (by decide) (by rcases hKind with ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, _, rfl, _⟩ <;> decide) (by decide)
    have hA1Eq : ∀ (o : UInt64), o.toNat + 8 ≤ a1.data.size → (o.toNat + 8 ≤ a1Off.toNat ∨ a1Off.toNat + 8 ≤ o.toNat) →
        byteArrayReadU64 a1Post.data o.toNat = byteArrayReadU64 a1.data o.toNat := fun o ho hdis =>
      Spec.byteArrayReadU64_eq_of_bytes fun j hj => ha1ByteEq (o.toNat + j) (by omega) (by omega)
    refine dexLifecycleInv_of_dex_pair hInv hGlob' (hKD ▸ hDPre) hLDPre (hKD ▸ hdPost) hLDPost hdNxt (Ne.symm (hKD ▸ hNe01)) hA1Pre ha1Post hCleanPair
      ha1Own ha1Sz ha1MagEq
      (fun hCl => by rcases hKind with ⟨hLM, _⟩ | ⟨hLP, _⟩; exact isLiveMktAcct_not_closed hLM hCl; exact absurd (hCl.2.2.symm.trans hLP.2.2) (by decide))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro hLM
      have hDisO : ∀ (o : UInt64), o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ a1Off.toNat ∨ a1Off.toNat + 8 ≤ o.toNat) →
          byteArrayReadU64 a1Post.data o.toNat = byteArrayReadU64 a1.data o.toNat := fun o ho hdis =>
        hA1Eq o (by rw [hLM.2.1]; exact ho) hdis
      have hSt' : acctMktDex a1 = df.dexKey →
          acctMktStatus a1Post = STATUS_ACTIVE ∨ acctMktStatus a1Post = STATUS_WINDDOWN ∨ acctMktStatus a1Post = STATUS_RESOLVED := fun hDx => by
        have hSt := hInv.2.2.2.2.2.1 k1 a1 hA1Pre hLM hDx
        unfold acctMktStatus at hSt ⊢; have : MktOff.status.toNat = 4 := rfl
        rw [this, ha1Lo 4 (by decide)]; exact hSt
      rcases hKind with ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨hLP, _⟩
      · exact ⟨Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => by have : MktOff.dex.toNat = 16 := rfl; rw [this]; exact ha1Lo (16 + j) (by omega),
          hDisO MktOff.marketId (by decide) (by decide), hDisO MktOff.oiLong (by decide) (by decide), hDisO MktOff.oiShort (by decide) (by decide),
          hDisO MktOff.rawBasisLong (by decide) (by decide), hDisO MktOff.rawBasisShort (by decide) (by decide),
          hDisO MktOff.activeLegs (by decide) (by decide), hDisO MktOff.totalPosPnl (by decide) (by decide), hSt'⟩
      · exact ⟨Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => by have : MktOff.dex.toNat = 16 := rfl; rw [this]; exact ha1Lo (16 + j) (by omega),
          hDisO MktOff.marketId (by decide) (by decide), hDisO MktOff.oiLong (by decide) (by decide), hDisO MktOff.oiShort (by decide) (by decide),
          hDisO MktOff.rawBasisLong (by decide) (by decide), hDisO MktOff.rawBasisShort (by decide) (by decide),
          hDisO MktOff.activeLegs (by decide) (by decide), hDisO MktOff.totalPosPnl (by decide) (by decide), hSt'⟩
      · exact ⟨Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => by have : MktOff.dex.toNat = 16 := rfl; rw [this]; exact ha1Lo (16 + j) (by omega),
          hDisO MktOff.marketId (by decide) (by decide), hDisO MktOff.oiLong (by decide) (by decide), hDisO MktOff.oiShort (by decide) (by decide),
          hDisO MktOff.rawBasisLong (by decide) (by decide), hDisO MktOff.rawBasisShort (by decide) (by decide),
          hDisO MktOff.activeLegs (by decide) (by decide), hDisO MktOff.totalPosPnl (by decide) (by decide), hSt'⟩
      · exact absurd hLM (isLivePflAcct_not_mkt hLP)
    · intro hLP
      rcases hKind with ⟨hLM, _⟩ | ⟨_, _, _, rfl⟩
      · exact absurd hLP (isLiveMktAcct_not_pfl hLM)
      · have hPflH : PflOff.headerSize.toNat = 144 := rfl
        have hPflSt : PflOff.legStride.toNat = 104 := rfl
        have hPflSz : PflOff.size.toNat = 976 := rfl
        have hPflCap : PflOff.capital.toNat = 88 := rfl
        exact ⟨Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => by have : PflOff.dex.toNat = 24 := rfl; rw [this]; exact ha1Lo (24 + j) (by omega),
          hA1Eq PflOff.totalLockedMm (by rw [hLP.2.1]; decide) (by decide),
          fun j hj o ho => by
            have hLegB : legOffNat j + o < a1.data.size := by
              rw [hLP.2.1]; unfold legOffNat; rw [hPflH, hPflSt, hPflSz]
              have : j * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega)
              omega
            have hLegG : 144 ≤ legOffNat j + o := by
              unfold legOffNat; rw [hPflH, hPflSt]; omega
            exact ha1ByteEq (legOffNat j + o) hLegB (by rw [hPflCap]; omega)⟩
    · have hEqR := hDFEq DexOff.totalResidual (by decide) (by rcases hKind with ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, _, rfl, _⟩ <;> decide) (by decide)
      unfold acctDexTotalResidual; rw [hEqR, hLBeq]
      by_cases hLB : isLiveDexMktBool df a1 = true
      · have hLM := (isLiveDexMktBool_eq_true_iff.mp hLB).1
        have hMR : acctMktRealizedPool a1Post = acctMktRealizedPool a1 := by
          apply hA1Eq MktOff.realizedPool (by rw [hLM.2.1]; decide)
          rcases hKind with ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨hLP, _⟩
          · decide
          · decide
          · decide
          · exact absurd hLM (isLivePflAcct_not_mkt hLP)
        simp [hLB, hMR]
      · simp [Bool.eq_false_iff.mpr hLB]
    · rw [hLBeq]
      rcases hKind with ⟨hLM, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hLP, _, rfl, rfl⟩
      · have h1 : isLiveDexMktBool df a1 = true := isLiveDexMktBool_eq_true_iff.mpr ⟨hLM, by rwa [← hKD]⟩
        simp only [h1, ↓reduceIte]; unfold acctDexTotalInsurance acctMktInsurance
        rw [hDNatPost, hDDelta, hA1NatPost, hA1Delta]
        cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have := hSubLe rfl; omega
        · omega
      · have hEqD := hDFEq DexOff.totalInsurance (by decide) (by decide) (by decide)
        unfold acctDexTotalInsurance; rw [hEqD]
        by_cases hLB : isLiveDexMktBool df a1 = true
        · have hM := hA1Eq MktOff.insurance (by rw [(isLiveDexMktBool_eq_true_iff.mp hLB).1.2.1]; decide) (by decide)
          unfold acctMktInsurance; simp [hLB, hM]
        · simp [Bool.eq_false_iff.mpr hLB]
      · have hEqD := hDFEq DexOff.totalInsurance (by decide) (by decide) (by decide)
        unfold acctDexTotalInsurance; rw [hEqD]
        by_cases hLB : isLiveDexMktBool df a1 = true
        · have hM := hA1Eq MktOff.insurance (by rw [(isLiveDexMktBool_eq_true_iff.mp hLB).1.2.1]; decide) (by decide)
          unfold acctMktInsurance; simp [hLB, hM]
        · simp [Bool.eq_false_iff.mpr hLB]
      · have hEqD := hDFEq DexOff.totalInsurance (by decide) (by decide) (by decide)
        unfold acctDexTotalInsurance; rw [hEqD]
        have hF : isLiveDexMktBool df a1 = false := Bool.eq_false_iff.mpr fun h => isLivePflAcct_not_mkt hLP (isLiveDexMktBool_eq_true_iff.mp h).1
        simp [hF]
    · rw [hLBeq]
      rcases hKind with ⟨hLM, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hLP, _, rfl, rfl⟩
      · have hEqD := hDFEq DexOff.totalBuffer (by decide) (by decide) (by decide)
        unfold acctDexTotalBuffer; rw [hEqD]
        by_cases hLB : isLiveDexMktBool df a1 = true
        · have hM := hA1Eq MktOff.buffer (by rw [(isLiveDexMktBool_eq_true_iff.mp hLB).1.2.1]; decide) (by decide)
          unfold acctMktBuffer; simp [hLB, hM]
        · simp [Bool.eq_false_iff.mpr hLB]
      · have h1 : isLiveDexMktBool df a1 = true := isLiveDexMktBool_eq_true_iff.mpr ⟨hLM, by rwa [← hKD]⟩
        simp only [h1, ↓reduceIte]; unfold acctDexTotalBuffer acctMktBuffer
        rw [hDNatPost, hDDelta, hA1NatPost, hA1Delta]
        cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have := hSubLe rfl; omega
        · omega
      · have hEqD := hDFEq DexOff.totalBuffer (by decide) (by decide) (by decide)
        unfold acctDexTotalBuffer; rw [hEqD]
        by_cases hLB : isLiveDexMktBool df a1 = true
        · have hM := hA1Eq MktOff.buffer (by rw [(isLiveDexMktBool_eq_true_iff.mp hLB).1.2.1]; decide) (by decide)
          unfold acctMktBuffer; simp [hLB, hM]
        · simp [Bool.eq_false_iff.mpr hLB]
      · have hEqD := hDFEq DexOff.totalBuffer (by decide) (by decide) (by decide)
        unfold acctDexTotalBuffer; rw [hEqD]
        have hF : isLiveDexMktBool df a1 = false := Bool.eq_false_iff.mpr fun h => isLivePflAcct_not_mkt hLP (isLiveDexMktBool_eq_true_iff.mp h).1
        simp [hF]
    · rw [hLBeq]
      rcases hKind with ⟨hLM, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hLP, _, rfl, rfl⟩
      · have hEqD := hDFEq DexOff.totalRewards (by decide) (by decide) (by decide)
        unfold acctDexTotalRewards; rw [hEqD]
        by_cases hLB : isLiveDexMktBool df a1 = true
        · have hM := hA1Eq MktOff.rewardAccrued (by rw [(isLiveDexMktBool_eq_true_iff.mp hLB).1.2.1]; decide) (by decide)
          unfold acctMktRewardAccrued; simp [hLB, hM]
        · simp [Bool.eq_false_iff.mpr hLB]
      · have hEqD := hDFEq DexOff.totalRewards (by decide) (by decide) (by decide)
        unfold acctDexTotalRewards; rw [hEqD]
        by_cases hLB : isLiveDexMktBool df a1 = true
        · have hM := hA1Eq MktOff.rewardAccrued (by rw [(isLiveDexMktBool_eq_true_iff.mp hLB).1.2.1]; decide) (by decide)
          unfold acctMktRewardAccrued; simp [hLB, hM]
        · simp [Bool.eq_false_iff.mpr hLB]
      · have h1 : isLiveDexMktBool df a1 = true := isLiveDexMktBool_eq_true_iff.mpr ⟨hLM, by rwa [← hKD]⟩
        simp only [h1, ↓reduceIte]; unfold acctDexTotalRewards acctMktRewardAccrued
        rw [hDNatPost, hDDelta, hA1NatPost, hA1Delta]
        cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have := hSubLe rfl; omega
        · omega
      · have hEqD := hDFEq DexOff.totalRewards (by decide) (by decide) (by decide)
        unfold acctDexTotalRewards; rw [hEqD]
        have hF : isLiveDexMktBool df a1 = false := Bool.eq_false_iff.mpr fun h => isLivePflAcct_not_mkt hLP (isLiveDexMktBool_eq_true_iff.mp h).1
        simp [hF]
    · unfold pflTotalCapNat; rw [ha1Post, hA1Pre]; dsimp only; rw [hPBeq]
      rcases hKind with ⟨hLM, _, hCases⟩ | ⟨hLP, _, rfl, rfl⟩
      · have hF : isLiveDexPflBool df a1 = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLM (isLiveDexPflBool_eq_true_iff.mp h).1
        have hEqD := hDFEq DexOff.totalCapital (by decide) (by rcases hCases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) (by decide)
        unfold acctDexTotalCapital; rw [hEqD]; simp [hF]
      · have h1 : isLiveDexPflBool df a1 = true := isLiveDexPflBool_eq_true_iff.mpr ⟨hLP, by rwa [← hKD]⟩
        have hLkEq : acctPflTotalLockedMm a1Post = acctPflTotalLockedMm a1 := hA1Eq PflOff.totalLockedMm (by rw [hLP.2.1]; decide) (by decide)
        simp only [h1, ↓reduceIte]; rw [hLkEq]
        unfold acctPflCapital acctDexTotalCapital
        rw [hDNatPost, hDDelta, hA1NatPost, hA1Delta]
        cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have := hSubLe rfl; omega
        · omega
  · have hEqData := dataEq_of_lamDirty_mem (df := df) hB (fun x => x = k0 ∨ x = k1 ∨ x = kSrc ∨ x = kDst)
        (fun x => x = kSrc ∨ x = kDst) fun x hx hDir _ =>
      hMem x hx
        (fun h => hDir 0 h0 hnd0 (Or.inl rfl) (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 hdFit h))
        (fun h => hDir 0 h0 hnd0 (Or.inl rfl) (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0]; decide) h))
        (fun h => hDir 1 h1 hnd1 (Or.inr (Or.inl rfl)) (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 ha1Fit h))
        (fun h => hDir jSrc hjSrc hndSrc (Or.inr (Or.inr (Or.inl rfl))) (hSrcFull x h))
        (fun h => hDir jDst hjDst hndDst (Or.inr (Or.inr (Or.inr rfl))) (hDstFull x h))
        (fun h => hDir jSrc hjSrc hndSrc (Or.inr (Or.inr (Or.inl rfl))) (hSrcLamFull x h))
        (fun h => hDir jDst hjDst hndDst (Or.inr (Or.inr (Or.inr rfl))) (hDstLamFull x h))
    have hNotSrc : ∀ a, c.accts kSrc = some a → a.owner ≠ df.percProgId := fun a hA hO =>
      df.percProgNeSpl (hO.symm.trans (by obtain ⟨_, h0S, hOS⟩ := not_none_of_acctOrEmpty_owner_spl hSrcSpl; rw [hA] at h0S; cases h0S; exact hOS))
    have hNotDst : ∀ a, c.accts kDst = some a → a.owner ≠ df.percProgId := fun a hA hO =>
      df.percProgNeSpl (hO.symm.trans (by obtain ⟨_, h0D, hOD⟩ := not_none_of_acctOrEmpty_owner_spl hDstSpl; rw [hA] at h0D; cases h0D; exact hOD))
    have hNeKD1 : k1 ≠ df.dexKey := fun e => by
      obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1
      have he1 : (metas[1]'h1).key = df.dexKey := e
      rw [← he1, hA1Pre] at hD0; cases hD0
      rcases hKind with ⟨hLM, _⟩ | ⟨hLP, _⟩
      · exact isLiveDexAcct_not_mkt hLD0 hLM
      · exact isLiveDexAcct_not_pfl hLD0 hLP
    refine dexLifecycleInv_of_df_data_eq hInv hGlob' ?_ ?_ ?_
    · intro k a hA hC
      by_cases hDir : k = k0 ∨ k = k1 ∨ k = kSrc ∨ k = kDst
      · exfalso; rcases hDir with hk | hk | hk | hk
        · have hk' : k = (metas[0]'h0).key := hk; rw [hk', hDPre] at hA; cases hA
          rcases hC with ⟨hL, _⟩ | ⟨hL, _⟩ | hCl | rfl
          · exact isLiveDexAcct_not_mkt hLDPre hL
          · exact isLiveDexAcct_not_pfl hLDPre hL
          · exact absurd (hLDPre.2.2.symm.trans hCl.2.2) (by decide)
          · exact hKD hk.symm
        · have hk' : k = (metas[1]'h1).key := hk; rw [hk', hA1Pre] at hA; cases hA
          rcases hC with ⟨hL, hD⟩ | ⟨hL, hD⟩ | hCl | rfl
          · rcases hKind with ⟨_, hDM, _⟩ | ⟨hLP, _⟩
            · exact hKD (hDM.symm.trans hD)
            · exact isLivePflAcct_not_mkt hLP hL
          · rcases hKind with ⟨hLM, _⟩ | ⟨_, hDP, _⟩
            · exact isLiveMktAcct_not_pfl hLM hL
            · exact hKD (hDP.symm.trans hD)
          · rcases hKind with ⟨hLM, _⟩ | ⟨hLP, _⟩
            · exact isLiveMktAcct_not_closed hLM hCl
            · exact absurd (hLP.2.2.symm.trans hCl.2.2) (by decide)
          · exact hNeKD1 hk.symm
        · rw [hk] at hA; exact hNotSrc a hA (by
            rcases hC with ⟨hL, _⟩ | ⟨hL, _⟩ | hCl | hKd
            · exact hL.1
            · exact hL.1
            · exact hCl.1
            · obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [← hKd, hk, hA] at hD0; cases hD0; exact hLD0.1)
        · rw [hk] at hA; exact hNotDst a hA (by
            rcases hC with ⟨hL, _⟩ | ⟨hL, _⟩ | hCl | hKd
            · exact hL.1
            · exact hL.1
            · exact hCl.1
            · obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [← hKd, hk, hA] at hD0; cases hD0; exact hLD0.1)
      · exact hEqData.1 k a hDir hA
    · intro k a hA hO hM
      by_cases hk0 : k = k0
      · have hk0' : k = (metas[0]'h0).key := hk0; rw [hk0', hDPre] at hA; cases hA
        rw [hk0]; exact ⟨dPost, hdPost, hLDPost.1, by rw [hLDPost.2.2]; decide, fun _ => Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_mkt hLDPost (isLiveDexMktBool_eq_true_iff.mp h).1,
          fun _ => Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLDPost (isLiveDexPflBool_eq_true_iff.mp h).1⟩
      by_cases hk1 : k = k1
      · have hk1' : k = (metas[1]'h1).key := hk1; rw [hk1', hA1Pre] at hA; cases hA
        rw [hk1]; exact ⟨a1Post, ha1Post, ha1Own.trans hO, by rw [ha1MagEq]; exact hM, fun hf => by rw [hLBeq, hf], fun hf => by rw [hPBeq, hf]⟩
      by_cases hks : k = kSrc; · rw [hks] at hA; exact absurd hO (hNotSrc a hA)
      by_cases hkd : k = kDst; · rw [hkd] at hA; exact absurd hO (hNotDst a hA)
      obtain ⟨a', hA', hO', hDt'⟩ := hEqData.1 k a (by rintro (rfl | rfl | rfl | rfl) <;> contradiction) hA
      have he := acct_eq_data_fields (progId := df.percProgId) hO' hDt'
      exact ⟨a', hA', hO'.trans hO, he.magic.symm ▸ hM,
        fun hf => Bool.eq_false_iff.mpr fun ht => Bool.eq_false_iff.mp hf (let hp := isLiveDexMktBool_eq_true_iff.mp ht; isLiveDexMktBool_eq_true_iff.mpr ⟨he.liveMkt.mp hp.1, he.mktDex ▸ hp.2⟩),
        fun hf => Bool.eq_false_iff.mpr fun ht => Bool.eq_false_iff.mp hf (let hp := isLiveDexPflBool_eq_true_iff.mp ht; isLiveDexPflBool_eq_true_iff.mpr ⟨he.livePfl.mp hp.1, he.pflDex ▸ hp.2⟩)⟩
    · intro k a' hA' hC'
      by_cases hDir : k = k0 ∨ k = k1 ∨ k = kSrc ∨ k = kDst
      · exfalso; rcases hDir with hk | hk | hk | hk
        · have hk' : k = (metas[0]'h0).key := hk; rw [hk', hdPost] at hA'; cases hA'
          rcases hC' with ⟨hL, _⟩ | ⟨hL, _⟩ | rfl
          · exact isLiveDexAcct_not_mkt hLDPost hL
          · exact isLiveDexAcct_not_pfl hLDPost hL
          · exact hKD hk.symm
        · have hk' : k = (metas[1]'h1).key := hk; rw [hk', ha1Post] at hA'; cases hA'
          rcases hC' with ⟨hL, hD⟩ | ⟨hL, hD⟩ | rfl
          · exact absurd (isLiveDexMktBool_eq_true_iff.mpr ⟨hL, hD⟩) fun h => by
              rw [hLBeq] at h; let hm := isLiveDexMktBool_eq_true_iff.mp h
              rcases hKind with ⟨_, hDM, _⟩ | ⟨hLP, _⟩; exact hKD (hDM.symm.trans hm.2); exact isLivePflAcct_not_mkt hLP hm.1
          · exact absurd (isLiveDexPflBool_eq_true_iff.mpr ⟨hL, hD⟩) fun h => by
              rw [hPBeq] at h; let hp := isLiveDexPflBool_eq_true_iff.mp h
              rcases hKind with ⟨hLM, _⟩ | ⟨_, hDP, _⟩; exact isLiveMktAcct_not_pfl hLM hp.1; exact hKD (hDP.symm.trans hp.2)
          · exact hNeKD1 hk.symm
        · rw [hk] at hA'; exact hSrcOwn' a' hA' (by
            rcases hC' with ⟨hL, _⟩ | ⟨hL, _⟩ | hKd
            · exact hL.1
            · exact hL.1
            · obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1
              have hEq : (metas[jSrc]'hjSrc).key = df.dexKey := hk.symm.trans hKd
              rw [← hEq] at hD0; exact absurd hLD0.1 (hNotSrc d0 hD0))
        · rw [hk] at hA'; exact hDstOwn' a' hA' (by
            rcases hC' with ⟨hL, _⟩ | ⟨hL, _⟩ | hKd
            · exact hL.1
            · exact hL.1
            · obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1
              have hEq : (metas[jDst]'hjDst).key = df.dexKey := hk.symm.trans hKd
              rw [← hEq] at hD0; exact absurd hLD0.1 (hNotDst d0 hD0))
      · cases hPre : c.accts k with
        | some a => obtain ⟨a2, hA2, hO2, hD2⟩ := hEqData.1 k a hDir hPre; rw [hA2] at hA'; cases hA'; exact ⟨a, rfl, hO2.symm, hD2.symm⟩
        | none =>
          have hSz0 := hEqData.2 k a' hDir hPre hA'
          rcases hC' with ⟨hL, _⟩ | ⟨hL, _⟩ | rfl
          · exact absurd hL.2.1 (by rw [hSz0]; decide)
          · exact absurd hL.2.1 (by rw [hSz0]; decide)
          · obtain ⟨d0, hD0, _⟩ := hInv.2.2.2.1; rw [hD0] at hPre; cases hPre

private theorem disj_addSub3_spl_tail
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {j0 j1 jA jB : Nat}
    (hj0 : j0 < metas.length) (hj1 : j1 < metas.length) (hjA : jA < metas.length) (hjB : jB < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[j0]'(by rw [txAccSpecs_length]; exact hj0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[j1]'(by rw [txAccSpecs_length]; exact hj1)).isDup = false)
    (hndA : ((txAccSpecs c metas signers)[jA]'(by rw [txAccSpecs_length]; exact hjA)).isDup = false)
    (hndB : ((txAccSpecs c metas signers)[jB]'(by rw [txAccSpecs_length]; exact hjB)).isDup = false)
    (hNe01 : j0 ≠ j1) (hNe0A : j0 ≠ jA) (hNe0B : j0 ≠ jB) (hNe1A : j1 ≠ jA) (hNe1B : j1 ≠ jB)
    {off0A off0B off1 : UInt64}
    (hf0A : off0A.toNat + 8 ≤ (c.acctOrEmpty (metas[j0]'hj0).key).data.size)
    (hf0B : off0B.toNat + 8 ≤ (c.acctOrEmpty (metas[j0]'hj0).key).data.size)
    (hf1 : off1.toNat + 8 ≤ (c.acctOrEmpty (metas[j1]'hj1).key).data.size)
    (hDis0 : off0A.toNat + 8 ≤ off0B.toNat ∨ off0B.toNat + 8 ≤ off0A.toNat) :
    let d0 := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0)
    let d1 := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j1)
    (∀ x, inSpan (d0 + off0A) 8 x → ¬ inSpan (d0 + off0B) 8 x ∧ ¬ inSpan (d1 + off1) 8 x) ∧
    (∀ x, inSpan (d0 + off0B) 8 x → ¬ inSpan (d1 + off1) 8 x) ∧
    (∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jA) (c.acctOrEmpty (metas[jA]'hjA).key).data.size x →
      ¬ inSpan (d0 + off0A) 8 x ∧ ¬ inSpan (d0 + off0B) 8 x ∧ ¬ inSpan (d1 + off1) 8 x) ∧
    (∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jB) (c.acctOrEmpty (metas[jB]'hjB).key).data.size x →
      ¬ inSpan (d0 + off0A) 8 x ∧ ¬ inSpan (d0 + off0B) 8 x ∧ ¬ inSpan (d1 + off1) 8 x) := by
  intro d0 d1
  have hS0 := serializeTx_slot_info c metas signers ix df.percProgId hB hj0 hnd0
  have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0) (by have := hS0.2.1; omega)
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hHi0 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0).toNat + 88 + (c.acctOrEmpty (metas[j0]'hj0).key).data.size + 10240 < 2 ^ 64 := hMaxP ▸ hS0.2.1
  have hoA := u64_add_toNat_noWrap (a := d0) (b := off0A) (by rw [hPD0]; omega)
  have hoB := u64_add_toNat_noWrap (a := d0) (b := off0B) (by rw [hPD0]; omega)
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h01 : ∀ {o : UInt64}, o.toNat + 8 ≤ (c.acctOrEmpty (metas[j0]'hj0).key).data.size →
      ∀ x : UInt64, inSpan (d0 + o) 8 x → ¬ inSpan (d1 + off1) 8 x := fun {o} ho x hx hin =>
    inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj0 hj1 hNe01 hnd0 hnd1
      (slot_inSlotFull_of_span (progId := df.percProgId) hB hj1 hnd1 (off := off1) (w := 8) hf1 hin)
      (slot_inSlotFull_of_span (progId := df.percProgId) hB hj0 hnd0 (off := o) (w := 8) ho hx)
  refine ⟨fun x hx => ⟨fun hin => by unfold inSpan at hx hin; rw [hoA] at hx; rw [hoB] at hin; rw [h8n] at hx hin; omega, h01 hf0A x hx⟩,
    h01 hf0B,
    fun x hx => ⟨fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj0 hjA hNe0A hnd0 hndA hx
      (slot_inSlotFull_of_span (progId := df.percProgId) hB hj0 hnd0 (off := off0A) (w := 8) hf0A hin),
      fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj0 hjA hNe0A hnd0 hndA hx
        (slot_inSlotFull_of_span (progId := df.percProgId) hB hj0 hnd0 (off := off0B) (w := 8) hf0B hin),
      fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj1 hjA hNe1A hnd1 hndA hx
        (slot_inSlotFull_of_span (progId := df.percProgId) hB hj1 hnd1 (off := off1) (w := 8) hf1 hin)⟩,
    fun x hx => ⟨fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj0 hjB hNe0B hnd0 hndB hx
      (slot_inSlotFull_of_span (progId := df.percProgId) hB hj0 hnd0 (off := off0A) (w := 8) hf0A hin),
      fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj0 hjB hNe0B hnd0 hndB hx
        (slot_inSlotFull_of_span (progId := df.percProgId) hB hj0 hnd0 (off := off0B) (w := 8) hf0B hin),
      fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj1 hjB hNe1B hnd1 hndB hx
        (slot_inSlotFull_of_span (progId := df.percProgId) hB hj1 hnd1 (off := off1) (w := 8) hf1 hin)⟩⟩

private theorem addSub3_post {base0 off0A off0B amt : UInt64} {base1 off1 : UInt64} {isAdd : Bool}
    {sPre sPost : SvmState}
    (hNW0A : (base0 + off0A).toNat + 8 ≤ 2 ^ 64) (hNW0B : (base0 + off0B).toNat + 8 ≤ 2 ^ 64) (hNW1 : (base1 + off1).toNat + 8 ≤ 2 ^ 64)
    (hDisA : ∀ x, inSpan (base0 + off0A) 8 x → ¬ inSpan (base0 + off0B) 8 x ∧ ¬ inSpan (base1 + off1) 8 x)
    (hDisB : ∀ x, inSpan (base0 + off0B) 8 x → ¬ inSpan (base1 + off1) 8 x)
    (hOp : (do
      (if isAdd then Program.addU64At base0 off0A amt else Program.subU64At base0 off0A amt)
      (if isAdd then Program.addU64At base0 off0B amt else Program.subU64At base0 off0B amt)
      (if isAdd then Program.addU64At base1 off1 amt else Program.subU64At base1 off1 amt)) sPre = .ok () sPost) :
    sPost.stackSp = sPre.stackSp ∧ sPost.cpiHandler = sPre.cpiHandler ∧
    (sPost.readU64 (base0 + off0A)).toNat = (if isAdd then (sPre.readU64 (base0 + off0A)).toNat + amt.toNat else (sPre.readU64 (base0 + off0A)).toNat - amt.toNat) ∧
    (sPost.readU64 (base0 + off0B)).toNat = (if isAdd then (sPre.readU64 (base0 + off0B)).toNat + amt.toNat else (sPre.readU64 (base0 + off0B)).toNat - amt.toNat) ∧
    (sPost.readU64 (base1 + off1)).toNat = (if isAdd then (sPre.readU64 (base1 + off1)).toNat + amt.toNat else (sPre.readU64 (base1 + off1)).toNat - amt.toNat) ∧
    (isAdd = false → amt.toNat ≤ (sPre.readU64 (base0 + off0B)).toNat ∧ amt.toNat ≤ (sPre.readU64 (base1 + off1)).toNat) ∧
    (∀ x, ¬ inSpan (base0 + off0A) 8 x → ¬ inSpan (base0 + off0B) 8 x → ¬ inSpan (base1 + off1) 8 x → sPost.mem x = sPre.mem x) := by
  rcases (bind_ok_iff ..).mp hOp with ⟨_, s1, hA, hOp⟩
  rcases (bind_ok_iff ..).mp hOp with ⟨_, s2, hB, hC⟩
  have rA := addSubU64At_out hNW0A hA
  have rB := addSubU64At_out hNW0B hB
  have rC := addSubU64At_out hNW1 hC
  have h10B : s1.readU64 (base0 + off0B) = sPre.readU64 (base0 + off0B) :=
    readU64_eq_of_memEqRange hNW0B fun x hx => rA.2.2.2.2 x (fun hin => (hDisA x hin).1 hx)
  have h11 : s1.readU64 (base1 + off1) = sPre.readU64 (base1 + off1) :=
    readU64_eq_of_memEqRange hNW1 fun x hx => rA.2.2.2.2 x (fun hin => (hDisA x hin).2 hx)
  have h21 : s2.readU64 (base1 + off1) = sPre.readU64 (base1 + off1) :=
    h11 ▸ readU64_eq_of_memEqRange hNW1 fun x hx => rB.2.2.2.2 x (fun hin => hDisB x hin hx)
  have h20B : sPost.readU64 (base0 + off0B) = s2.readU64 (base0 + off0B) :=
    readU64_eq_of_memEqRange hNW0B fun x hx => rC.2.2.2.2 x (fun hin => hDisB x hx hin)
  have h20A : sPost.readU64 (base0 + off0A) = s1.readU64 (base0 + off0A) :=
    readU64_eq_of_memEqRange hNW0A fun x hx => (rC.2.2.2.2 x (fun hin => (hDisA x hx).2 hin)).trans (rB.2.2.2.2 x (fun hin => (hDisA x hx).1 hin))
  refine ⟨rC.1.trans (rB.1.trans rA.1), rC.2.1.trans (rB.2.1.trans rA.2.1),
    by rw [h20A]; exact rA.2.2.1, by rw [h20B, rB.2.2.1, h10B], by rw [rC.2.2.1, h21],
    fun h => ⟨h10B ▸ rB.2.2.2.1 h, h21 ▸ rC.2.2.2.1 h⟩,
    fun x hna hnb hnc => (rC.2.2.2.2 x hnc).trans ((rB.2.2.2.2 x hnb).trans (rA.2.2.2.2 x hna))⟩

theorem op6_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hRun : Program.handleDepositCollateral ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleDepositCollateral at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ixSl, progId⟩, s0, hP, hRun⟩
  rcases hv.parseStrict7_ok hP with ⟨rfl, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6⟩
  have hMLen : 7 ≤ metas.length := by rw [txAccSpecs_length] at hLen7; exact hLen7
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length ∧ 4 < metas.length ∧ 5 < metas.length ∧ 6 < metas.length :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hEqDx, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) hRun with ⟨_, hCVM, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hRun with ⟨_, _, hRun⟩
  have hRun := bind_loadU64_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun; have hRun := bind_loadU8_ok hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sT, hTtc, hMut⟩
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag, hdV, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  obtain ⟨fPre, hfPre, hfOwn, hfSz, hfMag, hfV, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h1 hnd1 (by decide) hChk1
  have hLDPre : isLiveDexAcct df.percProgId dPre := ⟨hdOwn, hdSz, hdMag⟩
  have hLPPre : isLivePflAcct df.percProgId fPre := ⟨hfOwn, hfSz, hfMag⟩
  have hPflDx : acctPflDex fPre = (metas[0]'h0).key := by
    have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
    have hOr1 : c.acctOrEmpty (metas[1]'h1).key = fPre := by unfold Chain.acctOrEmpty; rw [hfPre]
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 (off := PflOff.dex.toNat) (by rw [hOr1, hfSz]; decide)
    rw [hOr1] at hR; exact hR.symm.trans ((((prog_requireKeyEq_ok_iff ..).mp hEqDx).1).symm.trans hI0.2.2.2.1)
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hW1).1
  have hTokId : accKey sPre (accPtr ACC_MEM_LO specs 6) = splTokenProgId := checkDexVaultAndMint_tokKey hCVM
  have hSpPre : sPre.stackSp = STACK_MEM_HI := (serializeTx_resets_runtime c metas signers ix df.percProgId).1
  have hHandPre : sPre.cpiHandler = defaultCpiHandler := rfl
  obtain ⟨_, _, hSrcSpl, hDstSpl, hSrcSz, hDstSz, hTtcMem⟩ :=
    spl_ttc_slot (df := df) h3 h5 h4 h2 h6 hB hnd3 hnd5 hnd4 hnd2 hnd6 hHandPre (by rw [hSpPre]; decide) (by rw [hSpPre]; exact Nat.le_refl _) hTokId hTtc (fun _ _ => rfl)
  have hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = 136 := by unfold Chain.acctOrEmpty; rw [hdPre, hdSz]; rfl
  have hOr1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = 976 := by unfold Chain.acctOrEmpty; rw [hfPre, hfSz]; rfl
  obtain ⟨hD01, hD0B, hDis3, hDis5⟩ := disj_addSub3_spl_tail (df := df) hB h0 h1 h3 h5 hnd0 hnd1 hnd3 hnd5
    (by omega) (by omega) (by omega) (by omega) (by omega) (off0A := DexOff.vaultBalance) (off0B := DexOff.totalCapital) (off1 := PflOff.capital)
    (by rw [hOr0]; decide) (by rw [hOr0]; decide) (by rw [hOr1]; decide) (by decide)
  have hM3 := addSub3_post (isAdd := true) (span_u64_noWrap hdV.2 (by decide))
    (span_u64_noWrap hdV.2 (by decide)) (span_u64_noWrap hfV.2 (by decide)) hD01 hD0B hMut
  have hTPreD : sT.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalCapital) = byteArrayReadU64 dPre.data DexOff.totalCapital.toNat :=
    slot_readU64_eq_pre_s hB h0 hnd0 hdPre (by rw [hdSz]; decide) fun x hx =>
      hTtcMem x (slot_span_lo_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0]; decide) hx)
        (fun h => (hDis3 x (slot_span64_in_full (progId := df.percProgId) hB h3 hnd3 hSrcSz (by decide) h)).2.1 hx)
        (fun h => (hDis5 x (slot_span64_in_full (progId := df.percProgId) hB h5 hnd5 hDstSz (by decide) h)).2.1 hx)
        (fun h => (hDis3 x (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x h)).2.1 hx)
        (fun h => (hDis5 x (slot_lamports_in_full (progId := df.percProgId) hB h5 hnd5 x h)).2.1 hx)
  have hTPreP : sT.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) = byteArrayReadU64 fPre.data PflOff.capital.toNat :=
    slot_readU64_eq_pre_s hB h1 hnd1 hfPre (by rw [hfSz]; decide) fun x hx =>
      hTtcMem x (slot_span_lo_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1]; decide) hx)
        (fun h => (hDis3 x (slot_span64_in_full (progId := df.percProgId) hB h3 hnd3 hSrcSz (by decide) h)).2.2 hx)
        (fun h => (hDis5 x (slot_span64_in_full (progId := df.percProgId) hB h5 hnd5 hDstSz (by decide) h)).2.2 hx)
        (fun h => (hDis3 x (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x h)).2.2 hx)
        (fun h => (hDis5 x (slot_lamports_in_full (progId := df.percProgId) hB h5 hnd5 x h)).2.2 hx)
  exact spl_dex_acct1_pres (isAdd := true) (amt := sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1))
    hB hInv hGlob' h0 h1 h3 h5 hnd0 hnd1 hnd3 hnd5 (by omega) (by omega) (by omega) (by omega) hWrt0 hWrt1 hdPre hLDPre hfPre
    (Or.inr ⟨hLPPre, hPflDx, rfl, rfl⟩) hSrcSpl hDstSpl hSrcSz hDstSz
    (by dsimp only at hM3; rw [hM3.2.2.2.1, hTPreD]) (by dsimp only at hM3; rw [hM3.2.2.2.2.1, hTPreP])
    (fun h => Bool.noConfusion h) fun x hx hDC hVB hFC hS65 hD8 hSL hDL =>
    (hM3.2.2.2.2.2.2 x hVB hDC hFC).trans (hTtcMem x hx hS65 hD8 hSL hDL)

private theorem op8_24_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    {mOff dOff : UInt64} (hOffs : (dOff = DexOff.totalInsurance ∧ mOff = MktOff.insurance) ∨ (dOff = DexOff.totalBuffer ∧ mOff = MktOff.buffer))
    (hRun : (do
      let (dex, mkt, depositor, srcTok, mint, vaultPda, tokProg, ix, progId) ← parseStrict7 ACC_MEM_LO PErr.aliasedAccounts
      SolanaM.require (ix.len >= 9) Err.invalidInstructionData
      Program.requireSigner depositor; Program.requireWritable dex; Program.requireWritable mkt; Program.requireWritable srcTok; Program.requireWritable vaultPda
      Program.checkOwnedMagic dex progId DexOff.size MAGIC_DEX
      Program.checkOwnedMagic mkt progId MktOff.size MAGIC_MARKET
      let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
      Program.requireKeyEq (AccountView.keyPtr dex) (mData + MktOff.dex) PErr.dexMismatch
      Program.checkDexVaultAndMint dData mint vaultPda tokProg
      Program.requireKeyNe (AccountView.keyPtr srcTok) (AccountView.keyPtr vaultPda) PErr.aliasedAccounts
      let st ← loadU8 mData MktOff.status
      SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
      let amount ← loadU64 ix.ptr 1; SolanaM.require (amount > 0) PErr.invalidParams
      let dec ← loadU8 dData DexOff.decimals
      CPI.tokenTransferChecked tokProg srcTok mint vaultPda depositor amount dec
      Program.addU64At mData mOff amount; Program.addU64At dData dOff amount; Program.addU64At dData DexOff.vaultBalance amount)
      (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨dex, mkt, dep, srcTok, mint, vaultPda, tokProg, ixSl, progId⟩, s0, hP, hRun⟩
  rcases hv.parseStrict7_ok hP with ⟨rfl, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6⟩
  have hMLen : 7 ≤ metas.length := by rw [txAccSpecs_length] at hLen7; exact hLen7
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length ∧ 4 < metas.length ∧ 5 < metas.length ∧ 6 < metas.length :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hEqDx, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) hRun with ⟨_, hCVM, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hRun with ⟨_, _, hRun⟩
  have hRun := bind_loadU8_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  have hRun := bind_loadU64_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun; have hRun := bind_loadU8_ok hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sT, hTtc, hMut⟩
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag, hdV, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  obtain ⟨mPre, hmPre, hmOwn, hmSz, hmMag, hmV, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h1 hnd1 (by decide) hChk1
  have hLDPre : isLiveDexAcct df.percProgId dPre := ⟨hdOwn, hdSz, hdMag⟩
  have hLMPre : isLiveMktAcct df.percProgId mPre := ⟨hmOwn, hmSz, hmMag⟩
  have hMktDx : acctMktDex mPre = (metas[0]'h0).key := by
    have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
    have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.dex.toNat) (by rw [hOr1, hmSz]; decide)
    rw [hOr1] at hR; exact hR.symm.trans ((((prog_requireKeyEq_ok_iff ..).mp hEqDx).1).symm.trans hI0.2.2.2.1)
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hW1).1
  have hTokId : accKey sPre (accPtr ACC_MEM_LO specs 6) = splTokenProgId := checkDexVaultAndMint_tokKey hCVM
  have hSpPre : sPre.stackSp = STACK_MEM_HI := (serializeTx_resets_runtime c metas signers ix df.percProgId).1
  obtain ⟨_, _, hSrcSpl, hDstSpl, hSrcSz, hDstSz, hTtcMem⟩ :=
    spl_ttc_slot (df := df) h3 h5 h4 h2 h6 hB hnd3 hnd5 hnd4 hnd2 hnd6 rfl (by rw [hSpPre]; decide) (by rw [hSpPre]; exact Nat.le_refl _) hTokId hTtc (fun _ _ => rfl)
  have hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = 136 := by unfold Chain.acctOrEmpty; rw [hdPre, hdSz]; rfl
  have hOr1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = 464 := by unfold Chain.acctOrEmpty; rw [hmPre, hmSz]; rfl
  have hdNW : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff).toNat + 8 ≤ 2 ^ 64 :=
    span_u64_noWrap hdV.2 (by rcases hOffs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)
  have hmNW : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + mOff).toNat + 8 ≤ 2 ^ 64 :=
    span_u64_noWrap hmV.2 (by rcases hOffs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide)
  have hDis3 : ∀ x, inSlotFull (accPtr ACC_MEM_LO specs 3) (c.acctOrEmpty (metas[3]'h3).key).data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff) 8 x ∧
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + mOff) 8 x := fun x hx =>
    ⟨fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h3 (by omega) hnd0 hnd3 hx
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := dOff) (w := 8) (by rw [hOr0]; rcases hOffs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) hin),
     fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h3 (by omega) hnd1 hnd3 hx
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := mOff) (w := 8) (by rw [hOr1]; rcases hOffs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide) hin)⟩
  have hDis5 : ∀ x, inSlotFull (accPtr ACC_MEM_LO specs 5) (c.acctOrEmpty (metas[5]'h5).key).data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff) 8 x ∧
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + mOff) 8 x := fun x hx =>
    ⟨fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h5 (by omega) hnd0 hnd5 hx
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := dOff) (w := 8) (by rw [hOr0]; rcases hOffs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) hin),
     fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h5 (by omega) hnd1 hnd5 hx
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := mOff) (w := 8) (by rw [hOr1]; rcases hOffs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide) hin)⟩
  rcases (bind_ok_iff ..).mp hMut with ⟨_, s1, hS1, hMut⟩
  rcases (bind_ok_iff ..).mp hMut with ⟨_, s2, hS2, hS3⟩
  have r1 := addSubU64At_out (isAdd := true) hmNW hS1
  have r2 := addSubU64At_out (isAdd := true) hdNW hS2
  have r3 := addSubU64At_out (isAdd := true) (span_u64_noWrap hdV.2 (by decide)) hS3
  have hDis01 : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + mOff) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff) 8 x ∧
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) 8 x := fun x hx =>
    ⟨fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by omega) hnd1 hnd0
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := dOff) (w := 8) (by rw [hOr0]; rcases hOffs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) hin)
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := mOff) (w := 8) (by rw [hOr1]; rcases hOffs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide) hx),
     fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by omega) hnd1 hnd0
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := DexOff.vaultBalance) (w := 8) (by rw [hOr0]; decide) hin)
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := mOff) (w := 8) (by rw [hOr1]; rcases hOffs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide) hx)⟩
  have hDisDV : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) 8 x := fun x hx hin => by
    have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
    have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hHi0 : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0).key).data.size + 10240 < 2 ^ 64 := hMaxP ▸ hI0.2.1
    have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by dsimp only [specs] at hHi0 ⊢; omega)
    have hOr0sz : (c.acctOrEmpty (metas[0]'h0).key).data.size = 136 := hOr0
    have hTI : DexOff.totalInsurance.toNat = 104 := rfl
    have hTB : DexOff.totalBuffer.toNat = 128 := rfl
    have hVB : DexOff.vaultBalance.toNat = 88 := rfl
    dsimp only [specs] at hPD0 hHi0 hOr0sz hx hin ⊢
    have hA1 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (b := dOff)
      (by rw [hPD0]; rcases hOffs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
    have hA2 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (b := DexOff.vaultBalance)
      (by rw [hPD0]; omega)
    unfold inSpan at hx hin; rw [hA1] at hx; rw [hA2] at hin; have : (8 : UInt64).toNat = 8 := rfl
    rcases hOffs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have h1D : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff) = sT.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff) :=
    readU64_eq_of_memEqRange hdNW fun x hx => r1.2.2.2.2 x (fun hin => (hDis01 x hin).1 hx)
  have hPostM : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + mOff) = s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + mOff) :=
    readU64_eq_of_memEqRange hmNW fun x hx => (r3.2.2.2.2 x (fun hin => (hDis01 x hx).2 hin)).trans (r2.2.2.2.2 x (fun hin => (hDis01 x hx).1 hin))
  have hPostD : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff) = s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff) :=
    readU64_eq_of_memEqRange hdNW fun x hx => r3.2.2.2.2 x (hDisDV x hx)
  have hTPreD : sT.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff) = byteArrayReadU64 dPre.data dOff.toNat :=
    slot_readU64_eq_pre_s hB h0 hnd0 hdPre (by rw [hdSz]; rcases hOffs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) fun x hx =>
      hTtcMem x (slot_span_lo_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0]; rcases hOffs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) hx)
        (fun h => (hDis3 x (slot_span64_in_full (progId := df.percProgId) hB h3 hnd3 hSrcSz (by decide) h)).1 hx)
        (fun h => (hDis5 x (slot_span64_in_full (progId := df.percProgId) hB h5 hnd5 hDstSz (by decide) h)).1 hx)
        (fun h => (hDis3 x (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x h)).1 hx)
        (fun h => (hDis5 x (slot_lamports_in_full (progId := df.percProgId) hB h5 hnd5 x h)).1 hx)
  have hTPreM : sT.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + mOff) = byteArrayReadU64 mPre.data mOff.toNat :=
    slot_readU64_eq_pre_s hB h1 hnd1 hmPre (by rw [hmSz]; rcases hOffs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide) fun x hx =>
      hTtcMem x (slot_span_lo_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1]; rcases hOffs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide) hx)
        (fun h => (hDis3 x (slot_span64_in_full (progId := df.percProgId) hB h3 hnd3 hSrcSz (by decide) h)).2 hx)
        (fun h => (hDis5 x (slot_span64_in_full (progId := df.percProgId) hB h5 hnd5 hDstSz (by decide) h)).2 hx)
        (fun h => (hDis3 x (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x h)).2 hx)
        (fun h => (hDis5 x (slot_lamports_in_full (progId := df.percProgId) hB h5 hnd5 x h)).2 hx)
  exact spl_dex_acct1_pres (isAdd := true) (amt := sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1))
    hB hInv hGlob' h0 h1 h3 h5 hnd0 hnd1 hnd3 hnd5 (by omega) (by omega) (by omega) (by omega) hWrt0 hWrt1 hdPre hLDPre hmPre
    (Or.inl ⟨hLMPre, hMktDx, by rcases hOffs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
    hSrcSpl hDstSpl hSrcSz hDstSz (by dsimp only at r2; rw [hPostD, r2.2.2.1, h1D, hTPreD]) (by dsimp only at r1; rw [hPostM, r1.2.2.1, hTPreM])
    (fun h => Bool.noConfusion h) fun x hx hDO hVB hMO hS65 hD8 hSL hDL =>
    (r3.2.2.2.2 x hVB).trans ((r2.2.2.2.2 x hDO).trans ((r1.2.2.2.2 x hMO).trans (hTtcMem x hx hS65 hD8 hSL hDL)))

theorem op8_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hRun : Program.handleDepositInsurance ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) :=
  op8_24_dispatch_pres hB hInv hGlob' (Or.inl ⟨rfl, rfl⟩) (by unfold Program.handleDepositInsurance at hRun; exact hRun)

theorem op24_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hRun : Program.handleDepositBuffer ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) :=
  op8_24_dispatch_pres hB hInv hGlob' (Or.inr ⟨rfl, rfl⟩) (by unfold Program.handleDepositBuffer at hRun; exact hRun)

private theorem sub3_ttcs_mkt_tail
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    {jSrc jDst jMint : Nat} (h0 : 0 < metas.length) (h1 : 1 < metas.length)
    (hjS : jSrc < metas.length) (hjD : jDst < metas.length) (hjM : jMint < metas.length) (h6 : 6 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hndS : ((txAccSpecs c metas signers)[jSrc]'(by rw [txAccSpecs_length]; exact hjS)).isDup = false)
    (hndD : ((txAccSpecs c metas signers)[jDst]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jMint]'(by rw [txAccSpecs_length]; exact hjM)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hne0S : 0 ≠ jSrc) (hne0D : 0 ≠ jDst) (hne1S : 1 ≠ jSrc) (hne1D : 1 ≠ jDst) (hne06 : 0 ≠ 6) (hne16 : 1 ≠ 6)
    (hWrt0 : metaIsWritable metas (metas[0]'h0).key = true) (hWrt1 : metaIsWritable metas (metas[1]'h1).key = true)
    {dPre mPre : ChainAcct} (hdPre : c.accts (metas[0]'h0).key = some dPre) (hLDPre : isLiveDexAcct df.percProgId dPre)
    (hmPre : c.accts (metas[1]'h1).key = some mPre) (hLMPre : isLiveMktAcct df.percProgId mPre)
    (hMktDx : acctMktDex mPre = (metas[0]'h0).key)
    (hTokId : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId)
    {dOff mOff amt : UInt64}
    (hOffs : (dOff = DexOff.totalInsurance ∧ mOff = MktOff.insurance) ∨
             (dOff = DexOff.totalBuffer ∧ mOff = MktOff.buffer) ∨
             (dOff = DexOff.totalRewards ∧ mOff = MktOff.rewardAccrued))
    (hTail : (do
      let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
      let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
      Program.subU64At mData mOff amt
      Program.subU64At dData dOff amt
      Program.subU64At dData DexOff.vaultBalance amt
      let dec ← loadU8 dData DexOff.decimals
      let bump ← loadU8 dData DexOff.vaultBump
      CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc)
        amt dec TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) bump)
      (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let p0 := accPtr ACC_MEM_LO specs 0; let p1 := accPtr ACC_MEM_LO specs 1
  let dData := AccountView.dataPtr p0; let mData := AccountView.dataPtr p1
  have hS0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hS1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hPD0 : dData.toNat = p0.toNat + 88 := dataPtr_toNat_of_lt (a := p0) (by have := hS0.2.1; dsimp only [p0, specs]; omega)
  have hPD1 : mData.toNat = p1.toNat + 88 := dataPtr_toNat_of_lt (a := p1) (by have := hS1.2.1; dsimp only [p1, specs]; omega)
  have hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = 136 := by unfold Chain.acctOrEmpty; rw [hdPre, hLDPre.2.1]; rfl
  have hOr1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = 464 := by unfold Chain.acctOrEmpty; rw [hmPre, hLMPre.2.1]; rfl
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hHi0 : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0).key).data.size + 10240 < 2 ^ 64 := hMaxP ▸ hS0.2.1
  have hHi1 : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1).key).data.size + 10240 < 2 ^ 64 := hMaxP ▸ hS1.2.1
  have hd0N : p0.toNat + 88 + 136 + 10240 < 2 ^ 64 := by dsimp only [p0, specs] at hHi0 ⊢; omega
  have hp1N : p1.toNat + 88 + 464 + 10240 < 2 ^ 64 := by dsimp only [p1, specs] at hHi1 ⊢; omega
  have hdOffLo : dOff.toNat + 8 ≤ 136 := by rcases hOffs with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hmOffLo : mOff.toNat + 8 ≤ 464 := by rcases hOffs with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hdNW : (dData + dOff).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by rw [hPD0]; omega), hPD0]; omega
  have hvNW : (dData + DexOff.vaultBalance).toNat + 8 ≤ 2 ^ 64 := by
    have : DexOff.vaultBalance.toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by rw [hPD0]; omega), hPD0]; omega
  have hmNW : (mData + mOff).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by rw [hPD1]; omega), hPD1]; omega
  rcases (bind_ok_iff ..).mp hTail with ⟨_, s1, hS1Op, hTail⟩
  rcases (bind_ok_iff ..).mp hTail with ⟨_, s2, hS2Op, hTail⟩
  rcases (bind_ok_iff ..).mp hTail with ⟨_, sT, hS3Op, hTail⟩
  have hTail := bind_loadU8_ok hTail; have hTail := bind_loadU8_ok hTail
  have r1 := addSubU64At_out (isAdd := false) hmNW hS1Op
  have r2 := addSubU64At_out (isAdd := false) hdNW hS2Op
  have r3 := addSubU64At_out (isAdd := false) hvNW hS3Op
  have hmFit : mOff.toNat + 8 ≤ (c.acctOrEmpty (metas[1]'h1).key).data.size := by rw [hOr1]; exact hmOffLo
  have hdFit : dOff.toNat + 8 ≤ (c.acctOrEmpty (metas[0]'h0).key).data.size := by rw [hOr0]; exact hdOffLo
  have hDis01 : ∀ x, inSpan (mData + mOff) 8 x → ¬ inSpan (dData + dOff) 8 x ∧ ¬ inSpan (dData + DexOff.vaultBalance) 8 x := fun x hx =>
    ⟨fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by omega) hnd1 hnd0
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := dOff) (w := 8) hdFit hin)
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := mOff) (w := 8) hmFit hx),
     fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by omega) hnd1 hnd0
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := DexOff.vaultBalance) (w := 8) (by rw [hOr0]; decide) hin)
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := mOff) (w := 8) hmFit hx)⟩
  have hDisDV : ∀ x, inSpan (dData + dOff) 8 x → ¬ inSpan (dData + DexOff.vaultBalance) 8 x := fun x hx hin => by
    have hA1 := u64_add_toNat_noWrap (a := dData) (b := dOff) (by rw [hPD0]; omega)
    have hVB : DexOff.vaultBalance.toNat = 88 := rfl
    have hA2 := u64_add_toNat_noWrap (a := dData) (b := DexOff.vaultBalance) (by rw [hPD0]; omega)
    unfold inSpan at hx hin; rw [hA1] at hx; rw [hA2] at hin; have : (8 : UInt64).toNat = 8 := rfl
    rcases hOffs with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have : DexOff.totalInsurance.toNat = 104 := rfl; omega
    · have : DexOff.totalBuffer.toNat = 128 := rfl; omega
    · have : DexOff.totalRewards.toNat = 120 := rfl; omega
  have hSTMem : ∀ x, ¬ inSpan (mData + mOff) 8 x → ¬ inSpan (dData + dOff) 8 x → ¬ inSpan (dData + DexOff.vaultBalance) 8 x → sT.mem x = sPre.mem x :=
    fun x hm hd hv_ => (r3.2.2.2.2 x hv_).trans ((r2.2.2.2.2 x hd).trans (r1.2.2.2.2 x hm))
  have hSTSp : sT.stackSp = STACK_MEM_HI :=
    (r3.1.trans (r2.1.trans r1.1)).trans (serializeTx_resets_runtime c metas signers ix df.percProgId).1
  have hSTHand : sT.cpiHandler = defaultCpiHandler := r3.2.1.trans (r2.2.1.trans r1.2.1)
  have hTokT : accKey sT (accPtr ACC_MEM_LO specs 6) = splTokenProgId := by
    have hS6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
    have hHi6 : (accPtr ACC_MEM_LO specs 6).toNat + 88 + (c.acctOrEmpty (metas[6]'h6).key).data.size + 10240 < 2 ^ 64 := hMaxP ▸ hS6.2.1
    have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 6) (by omega)
    have hIn6 : ∀ x, inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)) 32 x →
        inSlotFull (accPtr ACC_MEM_LO specs 6) (c.acctOrEmpty (metas[6]'h6).key).data.size x := fun x hx => by
      unfold inSpan at hx; unfold inSlotFull inSpanNat; rw [hK] at hx; have : (32 : UInt64).toNat = 32 := rfl; omega
    unfold accKey
    rw [readPubkey_eq_of_memEqRange (by rw [hK]; omega) fun x hx => hSTMem x
      (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h6 hne16 hnd1 hnd6 (hIn6 x hx)
        (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := mOff) (w := 8) hmFit hin))
      (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h6 hne06 hnd0 hnd6 (hIn6 x hx)
        (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := dOff) (w := 8) hdFit hin))
      (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h6 hne06 hnd0 hnd6 (hIn6 x hx)
        (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := DexOff.vaultBalance) (w := 8) (by rw [hOr0]; decide) hin))]
    exact hTokId
  have hSlotST : ∀ {j : Nat} (hj : j < metas.length), j ≠ 0 → j ≠ 1 →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      sT.mem x = sPre.mem x := fun {j} hj hn0 hn1 hnd x _ hx => hSTMem x
    (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 hj hn1.symm hnd1 hnd hx
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := mOff) (w := 8) hmFit hin))
    (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 hj hn0.symm hnd0 hnd hx
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := dOff) (w := 8) hdFit hin))
    (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 hj hn0.symm hnd0 hnd hx
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := DexOff.vaultBalance) (w := 8) (by rw [hOr0]; decide) hin))
  obtain ⟨_, _, hSrcSpl, hDstSpl, hSrcSz, hDstSz, hTtcsMem⟩ :=
    spl_ttcs_slot (df := df) hjS hjD hjM hjS h6 hB hndS hndD hndM hndS hnd6 hSTHand (by rw [hSTSp]; decide) (by rw [hSTSp]; exact Nat.le_refl _)
      hTokT hTail (hSlotST hjS hne0S.symm hne1S.symm hndS) (hSlotST hjD hne0D.symm hne1D.symm hndD)
  have hPostM : sPost.readU64 (mData + mOff) = s1.readU64 (mData + mOff) := by
    have hEqT : sT.readU64 (mData + mOff) = s1.readU64 (mData + mOff) := readU64_eq_of_memEqRange hmNW fun x hx =>
      (r3.2.2.2.2 x (fun hin => (hDis01 x hx).2 hin)).trans (r2.2.2.2.2 x (fun hin => (hDis01 x hx).1 hin))
    rw [← hEqT]; refine readU64_eq_of_memEqRange hmNW fun x hx => hTtcsMem x (slot_span_lo_in_full (progId := df.percProgId) hB h1 hnd1 hmFit hx)
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 hjS hne1S hnd1 hndS
        (slot_span64_in_full (progId := df.percProgId) hB hjS hndS hSrcSz (by decide) h) (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := mOff) (w := 8) hmFit hx))
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 hjD hne1D hnd1 hndD
        (slot_span64_in_full (progId := df.percProgId) hB hjD hndD hDstSz (by decide) h) (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := mOff) (w := 8) hmFit hx))
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 hjS hne1S hnd1 hndS
        (slot_lamports_in_full (progId := df.percProgId) hB hjS hndS x h) (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := mOff) (w := 8) hmFit hx))
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 hjD hne1D hnd1 hndD
        (slot_lamports_in_full (progId := df.percProgId) hB hjD hndD x h) (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := mOff) (w := 8) hmFit hx))
  have hPostD : sPost.readU64 (dData + dOff) = s2.readU64 (dData + dOff) := by
    have hEqT : sT.readU64 (dData + dOff) = s2.readU64 (dData + dOff) := readU64_eq_of_memEqRange hdNW fun x hx => r3.2.2.2.2 x (hDisDV x hx)
    rw [← hEqT]; refine readU64_eq_of_memEqRange hdNW fun x hx => hTtcsMem x (slot_span_lo_in_full (progId := df.percProgId) hB h0 hnd0 hdFit hx)
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 hjS hne0S hnd0 hndS
        (slot_span64_in_full (progId := df.percProgId) hB hjS hndS hSrcSz (by decide) h) (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := dOff) (w := 8) hdFit hx))
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 hjD hne0D hnd0 hndD
        (slot_span64_in_full (progId := df.percProgId) hB hjD hndD hDstSz (by decide) h) (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := dOff) (w := 8) hdFit hx))
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 hjS hne0S hnd0 hndS
        (slot_lamports_in_full (progId := df.percProgId) hB hjS hndS x h) (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := dOff) (w := 8) hdFit hx))
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 hjD hne0D hnd0 hndD
        (slot_lamports_in_full (progId := df.percProgId) hB hjD hndD x h) (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := dOff) (w := 8) hdFit hx))
  have hPreM : sPre.readU64 (mData + mOff) = byteArrayReadU64 mPre.data mOff.toNat :=
    slot_readU64_eq_pre_s hB h1 hnd1 hmPre (by rw [hLMPre.2.1]; rcases hOffs with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide) (fun _ _ => rfl)
  have h1D : s1.readU64 (dData + dOff) = byteArrayReadU64 dPre.data dOff.toNat := by
    rw [readU64_eq_of_memEqRange hdNW fun x hx => r1.2.2.2.2 x (fun hin => (hDis01 x hin).1 hx)]
    exact slot_readU64_eq_pre_s hB h0 hnd0 hdPre (by rw [hLDPre.2.1]; rcases hOffs with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) (fun _ _ => rfl)
  have hDDelta : (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff)).toNat =
      (byteArrayReadU64 dPre.data dOff.toNat).toNat - amt.toNat := by
    change (sPost.readU64 (dData + dOff)).toNat = _; rw [hPostD, r2.2.2.1, h1D]; rfl
  have hMDelta : (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + mOff)).toNat =
      (byteArrayReadU64 mPre.data mOff.toNat).toNat - amt.toNat := by
    change (sPost.readU64 (mData + mOff)).toNat = _; rw [hPostM, r1.2.2.1, hPreM]; rfl
  exact spl_dex_acct1_pres (isAdd := false) (amt := amt) hB hInv hGlob' h0 h1 hjS hjD hnd0 hnd1 hndS hndD hne0S hne0D hne1S hne1D hWrt0 hWrt1 hdPre hLDPre hmPre
    (Or.inl ⟨hLMPre, hMktDx, hOffs⟩) hSrcSpl hDstSpl hSrcSz hDstSz (by simpa using hDDelta) (by simpa using hMDelta)
    (fun _ => ⟨by rw [← hPreM]; exact r1.2.2.2.1 rfl, by rw [← h1D]; exact r2.2.2.2.1 rfl⟩)
    fun x hx hDO hVB hMO hS65 hD8 hSL hDL => (hTtcsMem x hx hS65 hD8 hSL hDL).trans (hSTMem x hMO hDO hVB)

private theorem op9_25_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    {authOff mOff dOff : UInt64}
    (hOffs : (authOff = MktOff.insuranceAuth ∧ dOff = DexOff.totalInsurance ∧ mOff = MktOff.insurance) ∨
             (authOff = MktOff.bufferAuth ∧ dOff = DexOff.totalBuffer ∧ mOff = MktOff.buffer))
    (hRun : (do
      let (dex, mkt, auth, destTok, mint, vaultPda, tokProg, ix, progId) ← parseStrict7 ACC_MEM_LO PErr.aliasedAccounts
      SolanaM.require (ix.len >= 9) Err.invalidInstructionData
      Program.requireSigner auth; Program.requireWritable dex; Program.requireWritable mkt; Program.requireWritable destTok; Program.requireWritable vaultPda
      Program.checkOwnedMagic dex progId DexOff.size MAGIC_DEX
      Program.checkOwnedMagic mkt progId MktOff.size MAGIC_MARKET
      let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
      Program.requireKeyEq (AccountView.keyPtr dex) (mData + MktOff.dex) PErr.dexMismatch
      SolanaM.require (!(← Program.pubkeyIsZero (mData + authOff))) PErr.unauthorized
      Program.requireKeyEq (AccountView.keyPtr auth) (mData + authOff) PErr.unauthorized
      Program.checkDexVaultAndMint dData mint vaultPda tokProg
      Program.requireKeyNe (AccountView.keyPtr destTok) (AccountView.keyPtr vaultPda) PErr.aliasedAccounts
      let amount ← loadU64 ix.ptr 1; SolanaM.require (amount > 0) PErr.invalidParams
      let cur ← loadU64 mData mOff; SolanaM.require (amount <= cur) PErr.insufficientFunds
      Program.subU64At mData mOff amount; Program.subU64At dData dOff amount; Program.subU64At dData DexOff.vaultBalance amount
      let dec ← loadU8 dData DexOff.decimals; let bump ← loadU8 dData DexOff.vaultBump
      CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump)
      (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨dex, mkt, auth, destTok, mint, vaultPda, tokProg, ixSl, progId⟩, s0, hP, hRun⟩
  rcases hv.parseStrict7_ok hP with ⟨rfl, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6⟩
  have hMLen : 7 ≤ metas.length := by rw [txAccSpecs_length] at hLen7; exact hLen7
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length ∧ 4 < metas.length ∧ 5 < metas.length ∧ 6 < metas.length :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hEqDx, hRun⟩
  rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hRun with ⟨_, _, hRun⟩
  have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) hRun with ⟨_, hCVM, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hRun with ⟨_, _, hRun⟩
  have hRun := bind_loadU64_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  have hRun := bind_loadU64_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag, _, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  obtain ⟨mPre, hmPre, hmOwn, hmSz, hmMag, _, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h1 hnd1 (by decide) hChk1
  have hMktDx : acctMktDex mPre = (metas[0]'h0).key := by
    have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
    have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.dex.toNat) (by rw [hOr1, hmSz]; decide)
    rw [hOr1] at hR; exact hR.symm.trans ((((prog_requireKeyEq_ok_iff ..).mp hEqDx).1).symm.trans hI0.2.2.2.1)
  exact sub3_ttcs_mkt_tail hB hInv hGlob' h0 h1 h5 h3 h4 h6 hnd0 hnd1 hnd5 hnd3 hnd4 hnd6
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1)
    (metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hW1).1)
    hdPre ⟨hdOwn, hdSz, hdMag⟩ hmPre ⟨hmOwn, hmSz, hmMag⟩ hMktDx (checkDexVaultAndMint_tokKey hCVM)
    (by rcases hOffs with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl⟩)) hRun

theorem op9_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hRun : Program.handleWithdrawInsurance ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) :=
  op9_25_dispatch_pres hB hInv hGlob' (Or.inl ⟨rfl, rfl, rfl⟩) (by unfold Program.handleWithdrawInsurance at hRun; exact hRun)

theorem op25_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hRun : Program.handleWithdrawBuffer ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) :=
  op9_25_dispatch_pres hB hInv hGlob' (Or.inr ⟨rfl, rfl, rfl⟩) (by unfold Program.handleWithdrawBuffer at hRun; exact hRun)

theorem op18_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hRun : Program.handleClaimReward ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleClaimReward at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨dex, mkt, rewAuth, mint, vaultPda, destTok, tokProg, ixSl, progId⟩, s0, hP, hRun⟩
  rcases hv.parseStrict7_ok hP with ⟨rfl, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6⟩
  have hMLen : 7 ≤ metas.length := by rw [txAccSpecs_length] at hLen7; exact hLen7
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length ∧ 4 < metas.length ∧ 5 < metas.length ∧ 6 < metas.length :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hEqDx, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) hRun with ⟨_, hCVM, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hRun with ⟨_, _, hRun⟩
  have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, _, hRun⟩
  have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag, _, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  obtain ⟨mPre, hmPre, hmOwn, hmSz, hmMag, _, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h1 hnd1 (by decide) hChk1
  have hMktDx : acctMktDex mPre = (metas[0]'h0).key := by
    have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
    have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.dex.toNat) (by rw [hOr1, hmSz]; decide)
    rw [hOr1] at hR; exact hR.symm.trans ((((prog_requireKeyEq_ok_iff ..).mp hEqDx).1).symm.trans hI0.2.2.2.1)
  exact sub3_ttcs_mkt_tail hB hInv hGlob' h0 h1 h4 h5 h3 h6 hnd0 hnd1 hnd4 hnd5 hnd3 hnd6
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1)
    (metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hW1).1)
    hdPre ⟨hdOwn, hdSz, hdMag⟩ hmPre ⟨hmOwn, hmSz, hmMag⟩ hMktDx (checkDexVaultAndMint_tokKey hCVM)
    (Or.inr (Or.inr ⟨rfl, rfl⟩)) hRun

theorem op7_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hRun : Program.handleWithdrawCollateral ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleWithdrawCollateral at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ixSl, progId⟩, s0, hP, hRun⟩
  rcases hv.parseStrict7_ok hP with ⟨rfl, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6⟩
  have hMLen : 7 ≤ metas.length := by rw [txAccSpecs_length] at hLen7; exact hLen7
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length ∧ 4 < metas.length ∧ 5 < metas.length ∧ 6 < metas.length :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hEqDx, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) hRun with ⟨_, hCVM, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hRun with ⟨_, _, hRun⟩
  have hRun := bind_loadU64_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨curSlot, sClk, hClk, hRun⟩
  have ⟨_, hClkMem, hClkSp⟩ := getClockSlot_step curSlot sPre sClk ⟨by change 41 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩ hClk
  have hClkHand : sClk.cpiHandler = defaultCpiHandler := by
    unfold Program.getClockSlot at hClk
    rcases (bind_ok_iff ..).mp hClk with ⟨_, _, h1', hClk⟩; rw [stackAlloc_ok_iff] at h1'; rcases h1' with ⟨_, rfl⟩
    rcases (bind_ok_iff ..).mp hClk with ⟨_, _, h2', hClk⟩; unfold sysGetClock at h2'; split at h2'
    · cases h2'; exact absurd (bind_require_ok hClk).1 (by decide)
    · cases h2'; rcases (bind_ok_iff ..).mp hClk with ⟨_, _, h3', hClk⟩; rw [require_ok_iff] at h3'; rcases h3' with ⟨_, rfl⟩
      rw [loadU64_ok_iff] at hClk; rcases hClk with ⟨_, rfl⟩; rfl
  rcases (bind_ok_iff ..).mp hRun with ⟨nAccs, sNA, hNA, hRun⟩
  have hsNA : sNA = sClk := PureM.numAccounts ACC_MEM_LO _ _ _ hNA
  subst sNA
  rcases do_if_val_jp_ok hRun with ⟨trailStart, sTS, hTS, hRun⟩
  have hsTS : sTS = sClk := by
    rcases ite_sol_cases hTS with h1 | h1
    · exact PureM.nextCursor _ _ _ _ h1
    · exact ((pure_ok_iff ..).mp h1).2
  subst sTS
  rcases (bind_ok_iff ..).mp hRun with ⟨freshCtx, sAl, hAl, hRun⟩
  rw [stackAlloc_ok_iff, show ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 by decide] at hAl
  rcases hAl with ⟨rfl, rfl⟩
  have hSpPre : sPre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have h800 : 1200 ≤ STACK_MEM_HI.toNat := by decide
  have hSpClk1 : sPre.stackSp.toNat - 40 ≤ sClk.stackSp.toNat := hClkSp.1
  have hSpClk2 : sClk.stackSp.toNat ≤ sPre.stackSp.toNat := hClkSp.2
  have hSpClk : STACK_MEM_HI.toNat - 40 ≤ sClk.stackSp.toNat ∧ sClk.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSpPre] at hSpClk1 hSpClk2; exact ⟨hSpClk1, hSpClk2⟩
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have hFcLt : (sClk.stackSp - 40).toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [u64_sub_toNat_noWrap (by rw [h40n]; omega), h40n]; omega
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sSt0, hSt0, hRun⟩; rw [storeU64_ok_iff] at hSt0
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sSt1, hSt1, hRun⟩; rw [storeU64_ok_iff] at hSt1
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sSt2, hSt2, hRun⟩; rw [storeU64_ok_iff] at hSt2
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sSt3, hSt3, hRun⟩; rw [storeU64_ok_iff] at hSt3
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sSt4, hSt4, hRun⟩; rw [storeU64_ok_iff] at hSt4
  have hStSp : sSt4.stackSp = sClk.stackSp - 40 := by rw [hSt4, hSt3, hSt2, hSt1, hSt0]; rfl
  have hStCpi : sSt4.cpiHandler = defaultCpiHandler := by rw [hSt4, hSt3, hSt2, hSt1, hSt0]; exact hClkHand
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sFr, hFr, hRun⟩
  have hMax8 : (MAX_LEGS - 0).toNat * 24 = 192 := by decide
  have ⟨hFrAcc, hFrSt⟩ := kernel_checkAllLegsFreshLoop_spec _ _ curSlot 0 true _ sFr
    (by rw [hMax8]; unfold StackRoom; rw [hStSp, u64_sub_toNat_noWrap (by omega)]; omega) hFr
  have hFrHand : sFr.cpiHandler = defaultCpiHandler := (checkAllLegsFreshLoop_cpi _ _ _ _ _ _ _ hFr).trans hStCpi
  have hFrSp : STACK_MEM_HI.toNat - 272 ≤ sFr.stackSp.toNat ∧ sFr.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h40' : (sClk.stackSp - 40).toNat = sClk.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by omega)
    have h1 := hFrSt.1; have h2 := hFrSt.2; rw [hStSp, h40'] at h1 h2; rw [hMax8] at h1; omega
  have hFrMem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sFr.mem x = sPre.mem x := fun x hx => by
    have hLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := by omega
    rw [hFrAcc x hNotSt, hSt4, hSt3, hSt2, hSt1, hSt0]
    have hWOut : ∀ (o v : UInt64) (st : SvmState), ((sClk.stackSp - 40) + o).toNat + 8 ≤ STACK_MEM_HI.toNat →
        (st.writeU64 ((sClk.stackSp - 40) + o) v).mem x = st.mem x := fun o v st ho =>
      mem_writeU64_outside_span _ _ x _ (by omega) fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega
    have h40n : (40 : UInt64).toNat = 40 := rfl; have h0n : (0 : UInt64).toNat = 0 := rfl
    have h8n : (8 : UInt64).toNat = 8 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl
    have h24n : (24 : UInt64).toNat = 24 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
    have haN : (sClk.stackSp - 40).toNat = sClk.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by omega)
    rw [hWOut 32 _ _ (by rw [u64_add_toNat_noWrap (by omega), haN, h32n]; omega),
        hWOut 24 _ _ (by rw [u64_add_toNat_noWrap (by omega), haN, h24n]; omega),
        hWOut 16 _ _ (by rw [u64_add_toNat_noWrap (by omega), haN, h16n]; omega),
        hWOut 8 _ _ (by rw [u64_add_toNat_noWrap (by omega), haN, h8n]; omega),
        hWOut 0 _ _ (by rw [u64_add_0, haN]; omega), hClkMem x hNotSt]
  have hRun := bind_loadU64_ok hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨remFree, sSub, hSubF, hRun⟩
  rcases (checkedSub64_ok_iff ..).mp hSubF with ⟨hAmtLeCap, _, hSubEq, hEqSub⟩
  rw [hEqSub] at hRun
  have hRun := bind_loadU64_ok hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sAdd, hAddT, hRun⟩
  rcases (checkedAdd64_ok_iff ..).mp hAddT with ⟨_, _, _, hEqAdd⟩
  rw [hEqAdd] at hRun
  have hRun := bind_loadU64_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s1, hSt1, hRun⟩; rw [storeU64_ok_iff] at hSt1; subst s1
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s2, hS2Op, hRun⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sT, hS3Op, hRun⟩
  have hRun := bind_loadU8_ok hRun; have hRun := bind_loadU8_ok hRun
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag, hdV, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  obtain ⟨fPre, hfPre, hfOwn, hfSz, hfMag, hfV, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h1 hnd1 (by decide) hChk1
  have hLDPre : isLiveDexAcct df.percProgId dPre := ⟨hdOwn, hdSz, hdMag⟩
  have hLPPre : isLivePflAcct df.percProgId fPre := ⟨hfOwn, hfSz, hfMag⟩
  have hPflDx : acctPflDex fPre = (metas[0]'h0).key := by
    have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
    have hOr1 : c.acctOrEmpty (metas[1]'h1).key = fPre := by unfold Chain.acctOrEmpty; rw [hfPre]
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 (off := PflOff.dex.toNat) (by rw [hOr1, hfSz]; decide)
    rw [hOr1] at hR; exact hR.symm.trans ((((prog_requireKeyEq_ok_iff ..).mp hEqDx).1).symm.trans hI0.2.2.2.1)
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hW1).1
  have hTokId : accKey sPre (accPtr ACC_MEM_LO specs 6) = splTokenProgId := checkDexVaultAndMint_tokKey hCVM
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  have hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = 136 := by unfold Chain.acctOrEmpty; rw [hdPre, hdSz]; rfl
  have hOr1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = 976 := by unfold Chain.acctOrEmpty; rw [hfPre, hfSz]; rfl
  have hdNW : (dData + DexOff.totalCapital).toNat + 8 ≤ 2 ^ 64 := span_u64_noWrap hdV.2 (by decide)
  have hvNW : (dData + DexOff.vaultBalance).toNat + 8 ≤ 2 ^ 64 := span_u64_noWrap hdV.2 (by decide)
  have hfNW : (fData + PflOff.capital).toNat + 8 ≤ 2 ^ 64 := span_u64_noWrap hfV.2 (by decide)
  have r2 := addSubU64At_out (isAdd := false) hdNW hS2Op
  have r3 := addSubU64At_out (isAdd := false) hvNW hS3Op
  obtain ⟨hD01, hD0B, hDis5, hDis3⟩ := disj_addSub3_spl_tail (df := df) hB h0 h1 h5 h3 hnd0 hnd1 hnd5 hnd3
    (by omega) (by omega) (by omega) (by omega) (by omega) (off0A := DexOff.totalCapital) (off0B := DexOff.vaultBalance) (off1 := PflOff.capital)
    (by rw [hOr0]; decide) (by rw [hOr0]; decide) (by rw [hOr1]; decide) (by decide)
  have hSTMem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (dData + DexOff.totalCapital) 8 x →
      ¬ inSpan (dData + DexOff.vaultBalance) 8 x → ¬ inSpan (fData + PflOff.capital) 8 x → sT.mem x = sPre.mem x := fun x hx hDC hVB hFC => by
    rw [r3.2.2.2.2 x hVB, r2.2.2.2.2 x hDC, mem_writeU64_outside_span _ _ x _ hfNW hFC, hFrMem x hx]
  have hSTSp : STACK_MEM_HI.toNat - 272 ≤ sT.stackSp.toNat ∧ sT.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have : sT.stackSp = sFr.stackSp := r3.1.trans r2.1; rw [this]; exact hFrSp
  have hSTHand : sT.cpiHandler = defaultCpiHandler := (r3.2.1.trans r2.2.1).trans hFrHand
  have hTokT : accKey sT (accPtr ACC_MEM_LO specs 6) = splTokenProgId := by
    have hS6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
    have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hHi6 : (accPtr ACC_MEM_LO specs 6).toNat + 88 + (c.acctOrEmpty (metas[6]'h6).key).data.size + 10240 < 2 ^ 64 := hMaxP ▸ hS6.2.1
    have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 6) (by omega)
    have hIn6 : ∀ x, inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)) 32 x →
        inSlotFull (accPtr ACC_MEM_LO specs 6) (c.acctOrEmpty (metas[6]'h6).key).data.size x := fun x hx => by
      unfold inSpan at hx; unfold inSlotFull inSpanNat; rw [hK] at hx; have : (32 : UInt64).toNat = 32 := rfl; omega
    unfold accKey
    rw [readPubkey_eq_of_memEqRange (by rw [hK]; omega) fun x hx => hSTMem x (by unfold inSpan at hx; dsimp only [specs] at hK hx; rw [hK] at hx; have := hS6.1; omega)
      (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h6 (by omega) hnd0 hnd6 (hIn6 x hx)
        (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := DexOff.totalCapital) (w := 8) (by rw [hOr0]; decide) hin))
      (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h6 (by omega) hnd0 hnd6 (hIn6 x hx)
        (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := DexOff.vaultBalance) (w := 8) (by rw [hOr0]; decide) hin))
      (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h6 (by omega) hnd1 hnd6 (hIn6 x hx)
        (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := PflOff.capital) (w := 8) (by rw [hOr1]; decide) hin))]
    exact hTokId
  have hSlotST : ∀ {j : Nat} (hj : j < metas.length), j ≠ 0 → j ≠ 1 →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      sT.mem x = sPre.mem x := fun {j} hj hn0 hn1 hnd x hLo hx => hSTMem x hLo
    (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 hj hn0.symm hnd0 hnd hx
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := DexOff.totalCapital) (w := 8) (by rw [hOr0]; decide) hin))
    (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 hj hn0.symm hnd0 hnd hx
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := DexOff.vaultBalance) (w := 8) (by rw [hOr0]; decide) hin))
    (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 hj hn1.symm hnd1 hnd hx
      (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := PflOff.capital) (w := 8) (by rw [hOr1]; decide) hin))
  obtain ⟨_, _, hSrcSpl, hDstSpl, hSrcSz, hDstSz, hTtcsMem⟩ :=
    spl_ttcs_slot (df := df) h5 h3 h4 h5 h6 hB hnd5 hnd3 hnd4 hnd5 hnd6 hSTHand (by omega) hSTSp.2 hTokT hRun
      (hSlotST h5 (by omega) (by omega) hnd5) (hSlotST h3 (by omega) (by omega) hnd3)
  have hPreD : sFr.readU64 (dData + DexOff.totalCapital) = byteArrayReadU64 dPre.data DexOff.totalCapital.toNat :=
    slot_readU64_eq_pre_s hB h0 hnd0 hdPre (by rw [hdSz]; decide) fun x hx =>
      hFrMem x (slot_span_lo_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0]; decide) hx)
  have hPreP : sFr.readU64 (fData + PflOff.capital) = byteArrayReadU64 fPre.data PflOff.capital.toNat :=
    slot_readU64_eq_pre_s hB h1 hnd1 hfPre (by rw [hfSz]; decide) fun x hx =>
      hFrMem x (slot_span_lo_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1]; decide) hx)
  have h1D : (sFr.writeU64 (fData + PflOff.capital) remFree).readU64
      (dData + DexOff.totalCapital) = byteArrayReadU64 dPre.data DexOff.totalCapital.toNat := by
    rw [readU64_eq_of_memEqRange hdNW fun x hx => mem_writeU64_outside_span _ _ x _ hfNW (fun hin => (hD01 x hx).2 hin), hPreD]
  have hDisDV : ∀ x, inSpan (dData + DexOff.totalCapital) 8 x → ¬ inSpan (dData + DexOff.vaultBalance) 8 x := fun x hx hin => by
    have hS0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
    have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hHi0 : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0).key).data.size + 10240 < 2 ^ 64 := hMaxP ▸ hS0.2.1
    have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by dsimp only [specs] at hHi0 ⊢; omega)
    have hTC : DexOff.totalCapital.toNat = 96 := rfl
    have hVB : DexOff.vaultBalance.toNat = 88 := rfl
    dsimp only [specs, dData] at hPD0 hHi0 hx hin ⊢
    have hA1 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (b := DexOff.totalCapital) (by rw [hPD0]; omega)
    have hA2 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (b := DexOff.vaultBalance) (by rw [hPD0]; omega)
    unfold inSpan at hx hin; rw [hA1] at hx; rw [hA2] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega
  have hPostD : sPost.readU64 (dData + DexOff.totalCapital) = sT.readU64 (dData + DexOff.totalCapital) := by
    have hS0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
    refine readU64_eq_of_memEqRange hdNW fun x hx => hTtcsMem x (slot_span_lo_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0]; decide) hx)
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h5 (by omega) hnd0 hnd5
        (slot_span64_in_full (progId := df.percProgId) hB h5 hnd5 hSrcSz (by decide) h) (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := DexOff.totalCapital) (w := 8) (by rw [hOr0]; decide) hx))
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h3 (by omega) hnd0 hnd3
        (slot_span64_in_full (progId := df.percProgId) hB h3 hnd3 hDstSz (by decide) h) (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := DexOff.totalCapital) (w := 8) (by rw [hOr0]; decide) hx))
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h5 (by omega) hnd0 hnd5
        (slot_lamports_in_full (progId := df.percProgId) hB h5 hnd5 x h) (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := DexOff.totalCapital) (w := 8) (by rw [hOr0]; decide) hx))
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h3 (by omega) hnd0 hnd3
        (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x h) (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := DexOff.totalCapital) (w := 8) (by rw [hOr0]; decide) hx))
  have hPostP : sPost.readU64 (fData + PflOff.capital) = remFree := by
    have hEqT : sT.readU64 (fData + PflOff.capital) = remFree := by
      rw [readU64_eq_of_memEqRange hfNW fun x hx => (r3.2.2.2.2 x (fun hin => hD0B x hin hx)).trans (r2.2.2.2.2 x (fun hin => (hD01 x hin).2 hx))]
      exact SvmState.readU64_writeU64_same _ _ _
    rw [← hEqT]; refine readU64_eq_of_memEqRange hfNW fun x hx => hTtcsMem x (slot_span_lo_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1]; decide) hx)
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h5 (by omega) hnd1 hnd5
        (slot_span64_in_full (progId := df.percProgId) hB h5 hnd5 hSrcSz (by decide) h) (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := PflOff.capital) (w := 8) (by rw [hOr1]; decide) hx))
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h3 (by omega) hnd1 hnd3
        (slot_span64_in_full (progId := df.percProgId) hB h3 hnd3 hDstSz (by decide) h) (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := PflOff.capital) (w := 8) (by rw [hOr1]; decide) hx))
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h5 (by omega) hnd1 hnd5
        (slot_lamports_in_full (progId := df.percProgId) hB h5 hnd5 x h) (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := PflOff.capital) (w := 8) (by rw [hOr1]; decide) hx))
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h3 (by omega) hnd1 hnd3
        (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x h) (slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := PflOff.capital) (w := 8) (by rw [hOr1]; decide) hx))
  have hDDelta : (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalCapital)).toNat =
      (byteArrayReadU64 dPre.data DexOff.totalCapital.toNat).toNat - (sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toNat := by
    have hT2 := readU64_eq_of_memEqRange hdNW fun x hx => r3.2.2.2.2 x (hDisDV x hx)
    dsimp only at r2; change (sPost.readU64 (dData + DexOff.totalCapital)).toNat = _; rw [hPostD, hT2, r2.2.2.1, h1D]; rfl
  have hPDelta : (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital)).toNat =
      (byteArrayReadU64 fPre.data PflOff.capital.toNat).toNat - (sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toNat := by
    change (sPost.readU64 (fData + PflOff.capital)).toNat = _; rw [hPostP, hSubEq, hPreP]
  exact spl_dex_acct1_pres (isAdd := false) (amt := sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1))
    hB hInv hGlob' h0 h1 h5 h3 hnd0 hnd1 hnd5 hnd3 (by omega) (by omega) (by omega) (by omega) hWrt0 hWrt1 hdPre hLDPre hfPre
    (Or.inr ⟨hLPPre, hPflDx, rfl, rfl⟩) hSrcSpl hDstSpl hSrcSz hDstSz (by simpa using hDDelta) (by simpa using hPDelta)
    (fun _ => ⟨by rw [← hPreP]; exact UInt64.le_iff_toNat_le.mp hAmtLeCap, by rw [← h1D]; exact r2.2.2.2.1 rfl⟩)
    fun x hx hDC hVB hFC hS65 hD8 hSL hDL => (hTtcsMem x hx hS65 hD8 hSL hDL).trans (hSTMem x hx hDC hVB hFC)

private theorem single_mkt_mut_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    {j0 : Nat} (hj0 : j0 < metas.length)
    (_hnd0 : ((txAccSpecs c metas signers)[j0]'(by rw [txAccSpecs_length]; exact hj0)).isDup = false)
    (_hWrt0 : metaIsWritable metas (metas[j0]'hj0).key = true)
    {mPre mPost : ChainAcct}
    (hmPre : c.accts (metas[j0]'hj0).key = some mPre) (hLMPre : isLiveMktAcct df.percProgId mPre)
    (hmPost : (commitTx c metas signers sPost).accts (metas[j0]'hj0).key = some mPost)
    (hmPOwn : mPost.owner = mPre.owner) (hmPSz : mPost.data.size = mPre.data.size)
    (hmMag' : acctMagic mPost = MAGIC_MARKET)
    (hmDxEq : acctMktDex mPost = acctMktDex mPre) (hmIdEq : acctMktMarketId mPost = acctMktMarketId mPre)
    (hmOiL : acctMktOiLong mPost = acctMktOiLong mPre) (hmOiS : acctMktOiShort mPost = acctMktOiShort mPre)
    (hmRBL : acctMktRawBasisLong mPost = acctMktRawBasisLong mPre) (hmRBS : acctMktRawBasisShort mPost = acctMktRawBasisShort mPre)
    (hmAL : acctMktActiveLegs mPost = acctMktActiveLegs mPre) (hmTP : acctMktTotalPosPnl mPost = acctMktTotalPosPnl mPre)
    (hmRes : acctMktRealizedPool mPost = acctMktRealizedPool mPre) (hmIns : acctMktInsurance mPost = acctMktInsurance mPre)
    (hmBuf : acctMktBuffer mPost = acctMktBuffer mPre) (hmRew : acctMktRewardAccrued mPost = acctMktRewardAccrued mPre)
    (hmSt' : acctMktDex mPre = df.dexKey → acctMktStatus mPost = STATUS_ACTIVE ∨ acctMktStatus mPost = STATUS_WINDDOWN ∨ acctMktStatus mPost = STATUS_RESOLVED)
    (hMemFull : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        (metas[i]'hi).key = (metas[j0]'hj0).key → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let k0 := (metas[j0]'hj0).key
  obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1
  have hNe0D : k0 ≠ df.dexKey := fun e => by have he : (metas[j0]'hj0).key = df.dexKey := e; rw [← he, hmPre] at hD0; cases hD0; exact isLiveMktAcct_not_dex hLMPre hLD0
  have hClean := fun k a (hne : k ≠ k0) => dirty_mem_clean_pair hB (fun x => x = k0) ⟨d0, hD0⟩ hMemFull k a hne
  by_cases hDx : acctMktDex mPre = df.dexKey
  · have hDPost := (hClean df.dexKey d0 hNe0D.symm).1 hD0 hLD0.1 (by rw [hLD0.2.2]; decide)
    have h1 : isLiveDexMktBool df mPost = true := isLiveDexMktBool_eq_true_iff.mpr ⟨⟨hmPOwn.trans hLMPre.1, hmPSz.trans hLMPre.2.1, hmMag'⟩, hmDxEq.trans hDx⟩
    have h0_ : isLiveDexMktBool df mPre = true := isLiveDexMktBool_eq_true_iff.mpr ⟨hLMPre, hDx⟩
    refine dexLifecycleInv_of_dex_pair hInv hGlob' hD0 hLD0 hDPost hLD0 rfl hNe0D hmPre hmPost
      (fun k a _ hnk0 => hClean k a hnk0)
      hmPOwn hmPSz (hmMag'.trans hLMPre.2.2.symm) (isLiveMktAcct_not_closed hLMPre)
      (fun _ => ⟨hmDxEq, hmIdEq, hmOiL, hmOiS, hmRBL, hmRBS, hmAL, hmTP, fun _ => hmSt' hDx⟩)
      (fun hLP => absurd hLP (isLiveMktAcct_not_pfl hLMPre))
      (by simp [h1, h0_, hmRes]) (by simp [h1, h0_, hmIns])
      (by simp [h1, h0_, hmBuf]) (by simp [h1, h0_, hmRew])
      (by have p1 : isLiveDexPflBool df mPost = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl ⟨hmPOwn.trans hLMPre.1, hmPSz.trans hLMPre.2.1, hmMag'⟩ (isLiveDexPflBool_eq_true_iff.mp h).1
          have p0 : isLiveDexPflBool df mPre = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLMPre (isLiveDexPflBool_eq_true_iff.mp h).1
          unfold pflTotalCapNat; rw [hmPost, hmPre]; dsimp only; rw [p1, p0]; simp)
  · have hEqData := dataEq_of_lamDirty_mem (df := df) hB (fun x => x = k0) (fun _ => False) (fun x hx hDir _ => hMemFull x hx hDir)
    have hBF : isLiveDexMktBool df mPre = false := Bool.eq_false_iff.mpr fun h => hDx (isLiveDexMktBool_eq_true_iff.mp h).2
    have hBF' : isLiveDexMktBool df mPost = false := Bool.eq_false_iff.mpr fun h => hDx (hmDxEq.symm.trans (isLiveDexMktBool_eq_true_iff.mp h).2)
    have hPF : isLiveDexPflBool df mPre = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLMPre (isLiveDexPflBool_eq_true_iff.mp h).1
    have hPF' : isLiveDexPflBool df mPost = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl ⟨hmPOwn.trans hLMPre.1, hmPSz.trans hLMPre.2.1, hmMag'⟩ (isLiveDexPflBool_eq_true_iff.mp h).1
    refine dexLifecycleInv_of_df_data_eq hInv hGlob' ?_ ?_ ?_
    · intro k a hA hC
      by_cases hk : k = k0
      · exfalso; have hk' : k = (metas[j0]'hj0).key := hk; rw [hk', hmPre] at hA; cases hA
        rcases hC with ⟨_, hD⟩ | ⟨hL, _⟩ | hCl | rfl
        · exact hDx hD
        · exact isLiveMktAcct_not_pfl hLMPre hL
        · exact isLiveMktAcct_not_closed hLMPre hCl
        · exact hNe0D hk.symm
      · exact hEqData.1 k a hk hA
    · intro k a hA hO hM
      by_cases hk : k = k0
      · have hk' : k = (metas[j0]'hj0).key := hk; rw [hk', hmPre] at hA; cases hA
        rw [hk]; exact ⟨mPost, hmPost, hmPOwn.trans hO, by rw [hmMag']; decide, fun _ => hBF', fun _ => hPF'⟩
      · obtain ⟨a', hA', hO', hDt'⟩ := hEqData.1 k a hk hA
        have he := acct_eq_data_fields (progId := df.percProgId) hO' hDt'
        exact ⟨a', hA', hO'.trans hO, he.magic.symm ▸ hM,
          fun hf => Bool.eq_false_iff.mpr fun ht => Bool.eq_false_iff.mp hf (let hp := isLiveDexMktBool_eq_true_iff.mp ht; isLiveDexMktBool_eq_true_iff.mpr ⟨he.liveMkt.mp hp.1, he.mktDex ▸ hp.2⟩),
          fun hf => Bool.eq_false_iff.mpr fun ht => Bool.eq_false_iff.mp hf (let hp := isLiveDexPflBool_eq_true_iff.mp ht; isLiveDexPflBool_eq_true_iff.mpr ⟨he.livePfl.mp hp.1, he.pflDex ▸ hp.2⟩)⟩
    · intro k a' hA' hC'
      by_cases hk : k = k0
      · exfalso; have hk' : k = (metas[j0]'hj0).key := hk; rw [hk', hmPost] at hA'; cases hA'
        rcases hC' with ⟨_, hD⟩ | ⟨hL, _⟩ | rfl
        · exact hDx (hmDxEq.symm.trans hD)
        · exact isLiveMktAcct_not_pfl ⟨hmPOwn.trans hLMPre.1, hmPSz.trans hLMPre.2.1, hmMag'⟩ hL
        · exact hNe0D hk.symm
      · cases hPre : c.accts k with
        | some a => obtain ⟨a2, hA2, hO2, hD2⟩ := hEqData.1 k a hk hPre; rw [hA2] at hA'; cases hA'; exact ⟨a, rfl, hO2.symm, hD2.symm⟩
        | none =>
          have hSz0 := hEqData.2 k a' hk hPre hA'
          rcases hC' with ⟨hL, _⟩ | ⟨hL, _⟩ | rfl
          · exact absurd hL.2.1 (by rw [hSz0]; decide)
          · exact absurd hL.2.1 (by rw [hSz0]; decide)
          · rw [hD0] at hPre; cases hPre

theorem op14_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hRun : Program.handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) ∧
    ∃ (h0 : 0 < metas.length) (mPre mPost : ChainAcct),
      c.accts (metas[0]'h0).key = some mPre ∧ (commitTx c metas signers sPost).accts (metas[0]'h0).key = some mPost ∧
      isLiveMktAcct df.percProgId mPost ∧ acctMktDex mPost = acctMktDex mPre ∧ acctMktStatus mPost = STATUS_WINDDOWN := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleStartWindDown at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨mkt, ixSl, progId⟩, s0, hP, hRun⟩
  obtain ⟨rfl, hLen1, rfl, rfl, rfl, hnd0⟩ := hv.parseStrict1_ok hP
  have h0 : 0 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk0, hRun⟩
  have hRun := bind_loadU8_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨curSlot, sClk, hClk, hRun⟩
  have ⟨_, hClkMem, _⟩ := getClockSlot_step curSlot sPre sClk ⟨by change 41 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩ hClk
  have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  rw [storeU8_ok_iff] at hRun; subst sPost
  obtain ⟨mPre, hmPre, hmOwn, hmSz, hmMag, _, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  have hLMPre : isLiveMktAcct df.percProgId mPre := ⟨hmOwn, hmSz, hmMag⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1
  let k0 := (metas[0]'h0).key; let p0 := accPtr ACC_MEM_LO specs 0; let mData := AccountView.dataPtr p0
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hHi0 : p0.toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 < 2 ^ 64 := hMaxP ▸ hI0.2.1
  have hPD0 : mData.toNat = p0.toNat + 88 := dataPtr_toNat_of_lt (a := p0) (by dsimp only [p0, specs] at hHi0 ⊢; omega)
  have hOr0 : c.acctOrEmpty k0 = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hOrSz : (c.acctOrEmpty k0).data.size = 464 := by rw [hOr0, hmSz]; rfl
  have hp0Lo : ACC_MEM_LO.toNat ≤ p0.toNat := hI0.1
  have hp0Hi : p0.toNat + 88 + 464 + 10240 < 2 ^ 64 := hOrSz ▸ hHi0
  have h4 := ptr_add (b := mData) MktOff.status 4 (by rw [hPD0]; omega)
  have h4p : (mData + MktOff.status).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 92 := by rw [h4, hPD0]
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → x ≠ mData + MktOff.status →
      (sClk.writeU8 (mData + MktOff.status) STATUS_WINDDOWN).mem x = sPre.mem x := fun x hx hNe => by
    have hLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    rw [mem_writeU8_ne _ _ x _ hNe, hClkMem x (by omega)]
  have hHdr0 : ∀ x, inSlotOwnerDataLen p0 x → (sClk.writeU8 (mData + MktOff.status) STATUS_WINDDOWN).mem x = sPre.mem x := fun x hx => by
    have h40 := ptr_add (b := p0) 40 40 (by omega)
    have h80 := ptr_add (b := p0) 80 80 (by omega)
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      unfold inSlotOwnerDataLen inSpanNat at hx
      rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h); omega; omega
    exact hMem x hLo fun h => by
      unfold inSlotOwnerDataLen inSpanNat at hx
      rcases hx with hx | hx <;> (first | rw [h40] at hx | rw [h80] at hx) <;>
        (have ht := congrArg UInt64.toNat h; rw [h4, hPD0] at ht; omega)
  obtain ⟨mPost, hmPost, hmPOwn, hmPSz, _, hmPByte, _, _, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    (sClk.writeU8 (mData + MktOff.status) STATUS_WINDDOWN) k0 mPre hB hmPre 0 h0 rfl hnd0 hWrt0 (fun x hx => hHdr0 x (Or.inl hx)) (fun x hx => hHdr0 x (Or.inr hx))
  have hmByteEq : ∀ i : Nat, i < 464 → i ≠ 4 → byteArrayRead mPost.data i = byteArrayRead mPre.data i := fun i hi hne => by
    have hi0 : i < mPre.data.size := by rw [hmSz]; exact hi
    have hxi := u64_add_ofNat_toNat_noWrap (a := mData) (k := i) (by rw [hPD0]; omega)
    have hxLo : ACC_MEM_LO.toNat ≤ (mData + UInt64.ofNat i).toNat := by rw [hxi, hPD0]; omega
    have hxNe : mData + UInt64.ofNat i ≠ mData + MktOff.status := fun h => by have ht := congrArg UInt64.toNat h; rw [hxi, h4, hPD0] at ht; omega
    rw [hmPByte i hi0, hMem _ hxLo hxNe]
    dsimp only [mData, p0, specs, sPre]; rw [← hOr0]; exact hI0.2.2.2.2.2.2.2.2.2 i (by rw [hOr0]; exact hi0)
  have hmMag' : acctMagic mPost = MAGIC_MARKET := by
    unfold acctMagic; rw [← hmMag]; exact Spec.byteArrayReadU32_eq_of_bytes fun j hj => by simpa [Nat.zero_add] using hmByteEq j (by omega) (by omega)
  have hMSt' : acctMktStatus mPost = STATUS_WINDDOWN := by
    have hx4 := u64_add_ofNat_toNat_noWrap (a := mData) (k := 4) (by rw [hPD0]; omega)
    have hm4 : (mData + UInt64.ofNat 4) = mData + MktOff.status := UInt64.toNat_inj.mp (by rw [hx4, h4])
    unfold acctMktStatus; have : MktOff.status.toNat = 4 := rfl; rw [this, hmPByte 4 (by rw [hmSz]; decide), hm4]
    exact mem_writeU8_same _ _ _
  have hmU64Eq : ∀ (o : UInt64), 8 ≤ o.toNat → o.toNat + 8 ≤ 464 → byteArrayReadU64 mPost.data o.toNat = byteArrayReadU64 mPre.data o.toNat :=
    fun o ho1 ho2 => Spec.byteArrayReadU64_eq_of_bytes fun j hj => hmByteEq (o.toNat + j) (by omega) (by omega)
  have hmDxEq : acctMktDex mPost = acctMktDex mPre := Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => by
    have : MktOff.dex.toNat = 16 := rfl; rw [this]; exact hmByteEq (16 + j) (by omega) (by omega)
  exact ⟨single_mkt_mut_pres hB hInv hGlob' h0 hnd0 hWrt0 hmPre hLMPre hmPost hmPOwn hmPSz hmMag' hmDxEq
    (hmU64Eq MktOff.marketId (by decide) (by decide)) (hmU64Eq MktOff.oiLong (by decide) (by decide))
    (hmU64Eq MktOff.oiShort (by decide) (by decide)) (hmU64Eq MktOff.rawBasisLong (by decide) (by decide))
    (hmU64Eq MktOff.rawBasisShort (by decide) (by decide)) (hmU64Eq MktOff.activeLegs (by decide) (by decide))
    (hmU64Eq MktOff.totalPosPnl (by decide) (by decide)) (hmU64Eq MktOff.realizedPool (by decide) (by decide))
    (hmU64Eq MktOff.insurance (by decide) (by decide)) (hmU64Eq MktOff.buffer (by decide) (by decide))
    (hmU64Eq MktOff.rewardAccrued (by decide) (by decide)) (fun _ => Or.inr (Or.inl hMSt')) fun x hx hNo =>
    hMem x hx fun h => hNo 0 h0 hnd0 rfl (by unfold inSlotFull inSpanNat; rw [h, h4p, hOrSz]; dsimp only [p0, specs] at hp0Hi ⊢; omega),
    h0, mPre, mPost, hmPre, hmPost, ⟨hmPOwn.trans hmOwn, hmPSz.trans hmSz, hmMag'⟩, hmDxEq, hMSt'⟩

theorem op22_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hRun : Program.handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleSetPortfolioMatcher at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨n, pfl, ixSl, progId⟩, _, hP, hRun⟩
  rw [hv.parseIxOnly_valid] at hP; cases hP
  have ⟨hGe2, hRun⟩ := bind_require_ok hRun
  have hM2 : 2 ≤ metas.length := by
    have h2u : (2 : UInt64).toNat = 2 := rfl
    have h := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe2)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64] at h; rw [txAccSpecs_length] at h; omega
  have h0 : 0 < metas.length := by omega
  rcases (bind_ok_iff ..).mp hRun with ⟨owner, _, hNxt1, hRun⟩; rw [hv.nextCursor_at (k := 0) (by rw [txAccSpecs_length]; exact h0)] at hNxt1; cases hNxt1
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, hND0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, _, hRun⟩
  have hnd0 := nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h0) ((prog_requireNonDup_ok_iff ..).mp hND0).1
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, _, hRun⟩
  obtain ⟨pPre, hpPre, hpOwn, hpSz, hpMag, hpSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1
  let k0 := (metas[0]'h0).key; let p0 := accPtr ACC_MEM_LO specs 0; let fData := AccountView.dataPtr p0
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hOr0 : c.acctOrEmpty k0 = pPre := by unfold Chain.acctOrEmpty; rw [hpPre]
  have hOrSz : (c.acctOrEmpty k0).data.size = 976 := by rw [hOr0, hpSz]; rfl
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hHi0 : p0.toNat + 88 + 976 + 10240 < 2 ^ 64 := by have := hI0.2.1; rw [hOrSz, hMaxP] at this; exact this
  have hPD0 : fData.toNat = p0.toNat + 88 := dataPtr_toNat_of_lt (a := p0) (by dsimp only [p0, specs] at hHi0 ⊢; omega)
  have hMCn : PflOff.matcherCtx.toNat = 112 := rfl
  have hMCNW : (fData + PflOff.matcherCtx).toNat + 32 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by rw [hPD0, hMCn]; dsimp only [p0, specs] at hHi0 ⊢; omega), hPD0, hMCn]; dsimp only [p0, specs] at hHi0 ⊢; omega
  have hMCp : (fData + PflOff.matcherCtx).toNat = p0.toNat + 88 + 112 := by
    rw [ptr_add (b := fData) PflOff.matcherCtx 112 (by rw [hPD0]; dsimp only [p0, specs] at hHi0 ⊢; omega), hPD0]
  have hFoot : memEqOutside sPost.mem sPre.mem (inSpan (fData + PflOff.matcherCtx) 32) := by
    by_cases hGe3 : UInt64.ofNat (txAccSpecs c metas signers).length ≥ 3
    · simp only [hGe3, ↓reduceIte] at hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨mc, _, hNxt2, hRun⟩; have hs9 := PureM.nextCursor _ _ _ _ hNxt2; subst hs9
      rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun with ⟨_, _, hRun⟩
      exact WritesWithin.pubkeyCopy _ _ hMCNW _ () sPost hRun
    · simp only [hGe3, ↓reduceIte] at hRun
      have hW64 : ∀ o : UInt64, o.toNat + 8 ≤ 32 → StatePres (inSpan (fData + PflOff.matcherCtx) 32) (storeU64 fData (PflOff.matcherCtx + o) 0) :=
        fun o ho => statePres_weaken' (fun x hx => by
          have hEq : fData + (PflOff.matcherCtx + o) = (fData + PflOff.matcherCtx) + o := (u64_add_assoc ..).symm
          rw [hEq] at hx; unfold inSpan at hx ⊢; rw [u64_add_toNat_noWrap (by omega)] at hx
          have : (8 : UInt64).toNat = 8 := rfl; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩)
          (statePres_storeU64 fData (PflOff.matcherCtx + o) 0 (by
            have hAddO : (PflOff.matcherCtx + o).toNat = 112 + o.toNat := by
              rw [u64_add_toNat_noWrap (by rw [hMCn]; have := hMCNW; omega), hMCn]
            rw [ptr_add (b := fData) (PflOff.matcherCtx + o) (112 + o.toNat) (by rw [hPD0]; dsimp only [p0, specs] at hHi0 ⊢; omega) hAddO]; rw [hPD0]; dsimp only [p0, specs] at hHi0 ⊢; omega))
      exact (statePres_bind (hW64 0 (by decide)) (statePres_bind (hW64 8 (by decide)) (statePres_bind (hW64 16 (by decide)) (hW64 24 (by decide)))) sPre sPost hRun).2.2
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        (metas[i]'hi).key = k0 → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x _ hNo => hFoot x fun hin => by
    refine hNo 0 h0 hnd0 rfl ?_
    unfold inSpan at hin; rw [hMCp] at hin; unfold inSlotFull inSpanNat; rw [hOrSz]; have : (32 : UInt64).toNat = 32 := rfl
    dsimp only [fData, p0, specs] at hin hHi0 ⊢; omega
  have hHdr0 : ∀ x, inSlotOwnerDataLen p0 x → sPost.mem x = sPre.mem x := fun x hx => by
    have h40 := ptr_add (b := p0) 40 40 (by dsimp only [p0, specs] at hHi0 ⊢; omega)
    have h80 := ptr_add (b := p0) 80 80 (by dsimp only [p0, specs] at hHi0 ⊢; omega)
    exact hFoot x fun hin => by
      unfold inSpan at hin; rw [hMCp] at hin; unfold inSlotOwnerDataLen inSpanNat at hx
      rcases hx with hx | hx <;> (first | rw [h40] at hx | rw [h80] at hx) <;> omega
  obtain ⟨pPost, hpPost, hpPOwn, hpPSz, _, hpPByte, _, _, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    sPost k0 pPre hB hpPre 0 h0 rfl hnd0 hWrt0 (fun x hx => hHdr0 x (Or.inl hx)) (fun x hx => hHdr0 x (Or.inr hx))
  have hpByteEq : ∀ i : Nat, i < 976 → (i < 112 ∨ 144 ≤ i) → byteArrayRead pPost.data i = byteArrayRead pPre.data i := fun i hi hout => by
    have hi0 : i < pPre.data.size := by rw [hpSz]; exact hi
    have hxi := u64_add_ofNat_toNat_noWrap (a := fData) (k := i) (by rw [hPD0]; dsimp only [p0, specs] at hHi0 ⊢; omega)
    rw [hpPByte i hi0, hFoot _ fun hin => by
      unfold inSpan at hin; rw [hMCp, hxi, hPD0] at hin; have : (32 : UInt64).toNat = 32 := rfl; omega]
    dsimp only [fData, p0, specs, sPre]; rw [← hOr0]; exact hI0.2.2.2.2.2.2.2.2.2 i (by rw [hOr0]; exact hi0)
  have hpMag' : acctMagic pPost = MAGIC_PORTFOLIO := by
    unfold acctMagic; rw [← hpMag]; exact Spec.byteArrayReadU32_eq_of_bytes fun j hj => by simpa [Nat.zero_add] using hpByteEq j (by omega) (Or.inl (by omega))
  have hpU64Eq : ∀ o : UInt64, (o.toNat + 8 ≤ 112 ∨ (144 ≤ o.toNat ∧ o.toNat + 8 ≤ 976)) →
      byteArrayReadU64 pPost.data o.toNat = byteArrayReadU64 pPre.data o.toNat := fun o ho =>
    Spec.byteArrayReadU64_eq_of_bytes fun j hj => hpByteEq (o.toNat + j) (by omega) (by omega)
  have hpDxEq : acctPflDex pPost = acctPflDex pPre := Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => by
    have : PflOff.dex.toNat = 24 := rfl; rw [this]; exact hpByteEq (24 + j) (by omega) (Or.inl (by omega))
  have hpLegEq : legBytesEqC pPost pPre := fun j hj off ho' => by
    have hHdr : PflOff.headerSize.toNat = 144 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
    have hLO : legOffNat j = 144 + j * 104 := by unfold legOffNat; rw [hHdr, hStr]
    exact hpByteEq (legOffNat j + off) (by rw [hLO]; omega) (Or.inr (by rw [hLO]; omega))
  obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1
  have hNe0D : k0 ≠ df.dexKey := fun e => by
    have he : (metas[0]'h0).key = df.dexKey := e; rw [← he, hpPre] at hD0; cases hD0; exact isLivePflAcct_not_dex ⟨hpOwn, hpSz, hpMag⟩ hLD0
  have hClean := fun k a (hne : k ≠ k0) => dirty_mem_clean_pair hB (fun x => x = k0) ⟨d0, hD0⟩ hMem k a hne
  have hDPost := (hClean df.dexKey d0 hNe0D.symm).1 hD0 hLD0.1 (by rw [hLD0.2.2]; decide)
  have hb0 : isLiveDexMktBool df pPre = false := Bool.eq_false_iff.mpr fun h => isLivePflAcct_not_mkt ⟨hpOwn, hpSz, hpMag⟩ (isLiveDexMktBool_eq_true_iff.mp h).1
  have hb1 : isLiveDexMktBool df pPost = false := Bool.eq_false_iff.mpr fun h => isLivePflAcct_not_mkt ⟨hpPOwn.trans hpOwn, hpPSz.trans hpSz, hpMag'⟩ (isLiveDexMktBool_eq_true_iff.mp h).1
  refine dexLifecycleInv_of_dex_pair hInv hGlob' hD0 hLD0 hDPost hLD0 rfl hNe0D hpPre hpPost
    (fun k a _ hnk0 => hClean k a hnk0) hpPOwn hpPSz (hpMag'.trans hpMag.symm) (isLivePflAcct_not_closed ⟨hpOwn, hpSz, hpMag⟩)
    (fun hLM => absurd hLM (isLivePflAcct_not_mkt ⟨hpOwn, hpSz, hpMag⟩))
    (fun _ => ⟨hpDxEq, hpU64Eq PflOff.totalLockedMm (Or.inl (by decide)), hpLegEq⟩)
    (by simp [hb1, hb0]) (by simp [hb1, hb0]) (by simp [hb1, hb0]) (by simp [hb1, hb0]) ?_
  unfold pflTotalCapNat acctPflCapital acctPflTotalLockedMm; rw [hpPost, hpPre]; dsimp only
  rw [hpU64Eq PflOff.capital (Or.inl (by decide)), hpU64Eq PflOff.totalLockedMm (Or.inl (by decide))]
  by_cases hP : isLiveDexPflBool df pPre = true
  · have hP' : isLiveDexPflBool df pPost = true := isLiveDexPflBool_eq_true_iff.mpr ⟨⟨hpPOwn.trans hpOwn, hpPSz.trans hpSz, hpMag'⟩, hpDxEq.trans (isLiveDexPflBool_eq_true_iff.mp hP).2⟩
    simp [hP, hP']
  · have hbP0 : isLiveDexPflBool df pPre = false := Bool.eq_false_iff.mpr hP
    have hbP1 : isLiveDexPflBool df pPost = false := Bool.eq_false_iff.mpr fun h => hP (isLiveDexPflBool_eq_true_iff.mpr ⟨⟨hpOwn, hpSz, hpMag⟩, hpDxEq.symm.trans (isLiveDexPflBool_eq_true_iff.mp h).2⟩)
    simp [hbP0, hbP1]

private theorem op4_tail_memOut (mData : Ptr) (hm : MktPtrValid mData)
    (oldPrice newPrice diff oiL oiS curSlot fundE6 : UInt64) (fundSign : UInt8) (s sPost : SvmState)
    (hSp : StackRoom s 64)
    (hRun : (do
      let maxOiCur := if oiL > oiS then oiL else oiS
      if maxOiCur > 0 then
        let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE
        SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      if newPrice > oldPrice then Program.applySidePay mData true diff
      else if oldPrice > newPrice then Program.applySidePay mData false diff
      if fundE6 > 0 then Program.applySidePay mData (fundSign != 0) fundE6
      storeU64 mData MktOff.markPrice newPrice
      storeU64 mData MktOff.lastOracleSlot curSlot) s = .ok () sPost) :
    memEqOutside sPost.mem s.mem (MemStackOr fun x =>
      inSpan (mData + MktOff.markPrice) 8 x ∨ inSpan (mData + MktOff.lastOracleSlot) 8 x ∨ ApplySidePayFootprint mData x) := by
  let W := MemStackOr fun x => inSpan (mData + MktOff.markPrice) 8 x ∨ inSpan (mData + MktOff.lastOracleSlot) 8 x ∨ ApplySidePayFootprint mData x
  have hAspInW : ∀ x, MemStackOr (ApplySidePayFootprint mData) x → W x := fun x hx => hx.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
  have hS1 : ∃ s2, memEqOutside s2.mem s.mem W ∧ StackStep s s2 8 ∧
      (do if newPrice > oldPrice then Program.applySidePay mData true diff else if oldPrice > newPrice then Program.applySidePay mData false diff
          if fundE6 > 0 then Program.applySidePay mData (fundSign != 0) fundE6
          storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot) s2 = .ok () sPost := by
    by_cases hOi : (if oiL > oiS then oiL else oiS) > 0
    · simp only [hOi, ↓reduceIte] at hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨curNot, s1, hMul, hRun⟩
      have ⟨_, _, _, _, _, hSt, hFr, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ newPrice POS_SCALE curNot s s1 (hSp.mono (by omega)) hMul
      exact ⟨s1, memEqOutside_weaken hFr (fun _ h => Or.inl h), hSt, (bind_require_ok hRun).2⟩
    · simp only [hOi, ↓reduceIte] at hRun; exact ⟨s, memEqOutside_refl _ _, StackStep.refl s 8, hRun⟩
  rcases hS1 with ⟨s2, hW2, hSt2, hRun⟩; have hSp2 : StackRoom s2 56 := hSt2.room_after (need := 56) hSp
  have hS2 : ∃ s3, memEqOutside s3.mem s2.mem W ∧ StackStep s2 s3 16 ∧
      (do if fundE6 > 0 then Program.applySidePay mData (fundSign != 0) fundE6
          storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot) s3 = .ok () sPost := by
    by_cases hGt : newPrice > oldPrice
    · simp only [hGt, ↓reduceIte] at hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨_, s3, hPay, hRest⟩
      have ⟨hM, hSt, _⟩ := kernel_applySidePay_spec mData true diff s2 s3 hm (hSp2.mono (by omega)) hPay
      exact ⟨s3, memEqOutside_weaken hM hAspInW, hSt, hRest⟩
    · simp only [hGt, ↓reduceIte] at hRun
      by_cases hLt : oldPrice > newPrice
      · simp only [hLt, ↓reduceIte] at hRun
        rcases (bind_ok_iff ..).mp hRun with ⟨_, s3, hPay, hRest⟩
        have ⟨hM, hSt, _⟩ := kernel_applySidePay_spec mData false diff s2 s3 hm (hSp2.mono (by omega)) hPay
        exact ⟨s3, memEqOutside_weaken hM hAspInW, hSt, hRest⟩
      · simp only [hLt, ↓reduceIte] at hRun; exact ⟨s2, memEqOutside_refl _ _, StackStep.refl s2 16, hRun⟩
  rcases hS2 with ⟨s3, hW3, hSt3, hRun⟩; have hSp3 : StackRoom s3 40 := hSt3.room_after (need := 40) hSp2
  have hS3 : ∃ s4, memEqOutside s4.mem s3.mem W ∧
      (do storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot) s4 = .ok () sPost := by
    by_cases hPos : fundE6 > 0
    · simp only [hPos, ↓reduceIte] at hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨_, s4, hPay, hRest⟩
      have ⟨hM, _⟩ := kernel_applySidePay_spec mData (fundSign != 0) fundE6 s3 s4 hm (hSp3.mono (by omega)) hPay
      exact ⟨s4, memEqOutside_weaken hM hAspInW, hRest⟩
    · simp only [hPos, ↓reduceIte] at hRun; exact ⟨s3, memEqOutside_refl _ _, hRun⟩
  rcases hS3 with ⟨s4, hW4, hRun⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s5, hs5, hRun⟩; rw [storeU64_ok_iff] at hs5; subst s5
  rw [storeU64_ok_iff] at hRun
  have hWPost : memEqOutside sPost.mem s4.mem W := fun x hx => by
    rw [hRun, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.lastOracleSlot) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
        mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.markPrice) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inl h)))]
  exact memEqOutside_trans hWPost (memEqOutside_trans hW4 (memEqOutside_trans hW3 hW2))

theorem op4_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hRun : Program.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  have hSp0 : StackRoom sPre 256 := ⟨by change 256 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  unfold Program.handleUpdateOracle at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨mkt, auth, ixSl, progId⟩, _, hP, hRun⟩
  obtain ⟨rfl, hLen2, rfl, rfl, rfl, rfl, hnd0, _⟩ := hv.parseStrict2_ok hP
  have h0 : 0 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have ⟨_, hRun⟩ := bind_require_ok hRun
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hRun with ⟨_, _, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk0, hRun⟩
  obtain ⟨mPre, hmPre, hmOwn, hmSz, hmMag, hmSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  have hm : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := ⟨hmSpan.1, hmSpan.2⟩
  have hLMPre : isLiveMktAcct df.percProgId mPre := ⟨hmOwn, hmSz, hmMag⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1
  have hRun := bind_loadU8_ok hRun; have ⟨hStActB, hRun⟩ := bind_require_ok hRun
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, _, hRun⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨curSlot, sCk, hCk, hRun⟩
  have ⟨_, hAccCk, hStCk⟩ := getClockSlot_step curSlot sPre sCk (hSp0.mono (by omega)) hCk
  have hRoomCk : StackRoom sCk 215 := hStCk.room_after (need := 215) (hSp0.mono (by omega))
  have hRun := bind_loadU64_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU8_ok hRun; have hRun := bind_loadU64_ok hRun
  have ⟨_, hRun⟩ := bind_require_ok hRun
  have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun
  have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun
  let k0 := (metas[0]'h0).key; let p0 := accPtr ACC_MEM_LO specs 0; let mData := AccountView.dataPtr p0
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hOr0 : c.acctOrEmpty k0 = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hOrSz : (c.acctOrEmpty k0).data.size = 464 := by rw [hOr0, hmSz]; rfl
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hHi0 : p0.toNat + 88 + 464 + 10240 < 2 ^ 64 := by have := hI0.2.1; rw [hOrSz, hMaxP] at this; exact this
  have hPD0 : mData.toNat = p0.toNat + 88 := dataPtr_toNat_of_lt (a := p0) (by dsimp only [p0, specs] at hHi0 ⊢; omega)
  have hMem : memEqOutside sPost.mem sPre.mem (MemStackOr fun x =>
      inSpan (mData + MktOff.markPrice) 8 x ∨ inSpan (mData + MktOff.lastOracleSlot) 8 x ∨ ApplySidePayFootprint mData x) := by
    have hCkOut : memEqOutside sPost.mem sCk.mem (MemStackOr fun x =>
        inSpan (mData + MktOff.markPrice) 8 x ∨ inSpan (mData + MktOff.lastOracleSlot) 8 x ∨ ApplySidePayFootprint mData x) := by
      rcases ite_sol_cases hRun with hE | hE
      · have ⟨_, hT⟩ := bind_require_ok hE; exact op4_tail_memOut mData hm _ _ _ _ _ _ _ _ sCk sPost (hRoomCk.mono (by omega)) hT
      · have hE := bind_loadU64_ok hE
        rcases (bind_ok_iff ..).mp hE with ⟨maxAllowed, s1, hMul, hE⟩
        have ⟨_, _, _, _, hSt1, hFr1, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ BPS_DEN maxAllowed sCk s1 (hRoomCk.mono (by omega)) hMul
        have hRoom1 : StackRoom s1 200 := hSt1.room_after (need := 200) (hRoomCk.mono (by omega))
        have ⟨_, hE⟩ := bind_require_ok hE; have hE := bind_loadU64_ok hE
        have hCk1 : memEqOutside sPost.mem s1.mem (MemStackOr fun x =>
            inSpan (mData + MktOff.markPrice) 8 x ∨ inSpan (mData + MktOff.lastOracleSlot) 8 x ∨ ApplySidePayFootprint mData x) := by
          rcases ite_sol_cases hE with hF | hF
          · have ⟨_, hT⟩ := bind_require_ok hF; exact op4_tail_memOut mData hm _ _ _ _ _ _ _ _ s1 sPost (hRoom1.mono (by omega)) hT
          · rcases ite_sol_cases hF with hZ | hZ
            · rcases (bind_ok_iff ..).mp hZ with ⟨_, s2, hPure, hT⟩
              rw [pure_ok_iff] at hPure; rw [hPure.2] at hT
              have ⟨_, hT⟩ := bind_require_ok hT
              exact op4_tail_memOut mData hm _ _ _ _ _ _ _ _ s1 sPost (hRoom1.mono (by omega)) hT
            · rcases (bind_ok_iff ..).mp hZ with ⟨mfd, s2, hM2, hT⟩
              have ⟨_, _, _, _, hSt2, hFr2, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ (POS_SCALE * SLOTS_PER_8H) mfd s1 s2 (hRoom1.mono (by omega)) hM2
              have hRoom2 : StackRoom s2 64 := hSt2.room_after (need := 64) (hRoom1.mono (by omega))
              have ⟨_, hT⟩ := bind_require_ok hT
              exact memEqOutside_trans (op4_tail_memOut mData hm _ _ _ _ _ _ _ _ s2 sPost hRoom2 hT)
                (memEqOutside_weaken hFr2 (fun _ h => Or.inl h))
        exact memEqOutside_trans hCk1 (memEqOutside_weaken hFr1 (fun _ h => Or.inl h))
    exact fun x hx => (hCkOut x hx).trans (hAccCk x (fun h => hx (Or.inl h)))
  have hLtSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hNotWrite : ∀ x : UInt64,
      (x.toNat < mData.toNat + 80 ∨ (mData.toNat + 96 ≤ x.toNat ∧ x.toNat < mData.toNat + 256) ∨ mData.toNat + 272 ≤ x.toNat) →
      ACC_MEM_LO.toNat ≤ x.toNat → sPost.mem x = sPre.mem x := fun x hOut hxLo =>
    hMem x fun h => by
      dsimp only [mData, p0, specs] at hOut h ⊢
      rcases h with hS | hM | hL | hF
      · omega
      · unfold inSpan at hM; rw [ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) MktOff.markPrice 80 (by rw [hPD0]; dsimp only [p0, specs] at hHi0 ⊢; omega)] at hM; have : (8 : UInt64).toNat = 8 := rfl; omega
      · unfold inSpan at hL; rw [ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) MktOff.lastOracleSlot 88 (by rw [hPD0]; dsimp only [p0, specs] at hHi0 ⊢; omega)] at hL; have : (8 : UInt64).toNat = 8 := rfl; omega
      · rcases hF with hK | hK
        · unfold inSpan at hK; rw [ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) MktOff.kLong 256 (by rw [hPD0]; dsimp only [p0, specs] at hHi0 ⊢; omega)] at hK; have : (8 : UInt64).toNat = 8 := rfl; omega
        · unfold inSpan at hK; rw [ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) MktOff.kShort 264 (by rw [hPD0]; dsimp only [p0, specs] at hHi0 ⊢; omega)] at hK; have : (8 : UInt64).toNat = 8 := rfl; omega
  have hHdr0 : ∀ x, inSlotOwnerDataLen p0 x → sPost.mem x = sPre.mem x := fun x hx => by
    have h40 := ptr_add (b := p0) 40 40 (by dsimp only [p0, specs] at hHi0 ⊢; omega)
    have h80 := ptr_add (b := p0) 80 80 (by dsimp only [p0, specs] at hHi0 ⊢; omega)
    unfold inSlotOwnerDataLen inSpanNat at hx
    rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;>
      exact hNotWrite x (Or.inl (by dsimp only [mData, p0, specs] at hPD0 hHi0 h ⊢; rw [hPD0]; omega))
        (by dsimp only [p0, specs] at hHi0 h; have := hI0.1; omega)
  obtain ⟨mPost, hmPost, hmPOwn, hmPSz, _, hmPByte, _, _, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    sPost k0 mPre hB hmPre 0 h0 rfl hnd0 hWrt0 (fun x hx => hHdr0 x (Or.inl hx)) (fun x hx => hHdr0 x (Or.inr hx))
  have hmByteEq : ∀ i : Nat, i < 464 → (i < 80 ∨ (96 ≤ i ∧ i < 256) ∨ 272 ≤ i) →
      byteArrayRead mPost.data i = byteArrayRead mPre.data i := fun i hi hout => by
    have hi0 : i < mPre.data.size := by rw [hmSz]; exact hi
    have hxi := u64_add_ofNat_toNat_noWrap (a := mData) (k := i) (by rw [hPD0]; dsimp only [p0, specs] at hHi0 ⊢; omega)
    rw [hmPByte i hi0, hNotWrite _ (by rw [hxi]; omega) (by rw [hxi, hPD0]; dsimp only [p0, specs] at hHi0 ⊢; have := hI0.1; omega)]
    dsimp only [mData, p0, specs, sPre]; rw [← hOr0]; exact hI0.2.2.2.2.2.2.2.2.2 i (by rw [hOr0]; exact hi0)
  have hmMag' : acctMagic mPost = MAGIC_MARKET := by
    unfold acctMagic; rw [← hmMag]; exact Spec.byteArrayReadU32_eq_of_bytes fun j hj => by simpa [Nat.zero_add] using hmByteEq j (by omega) (Or.inl (by omega))
  have hmU64Eq : ∀ o : UInt64, (o.toNat + 8 ≤ 80 ∨ (96 ≤ o.toNat ∧ o.toNat + 8 ≤ 256) ∨ (272 ≤ o.toNat ∧ o.toNat + 8 ≤ 464)) →
      byteArrayReadU64 mPost.data o.toNat = byteArrayReadU64 mPre.data o.toNat := fun o ho =>
    Spec.byteArrayReadU64_eq_of_bytes fun j hj => hmByteEq (o.toNat + j) (by omega) (by omega)
  have hmDxEq : acctMktDex mPost = acctMktDex mPre := Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => by
    have : MktOff.dex.toNat = 16 := rfl; rw [this]; exact hmByteEq (16 + j) (by omega) (Or.inl (by omega))
  have hmSt' : acctMktStatus mPost = STATUS_ACTIVE := by
    have h4 := hI0.2.2.2.2.2.2.2.2.2 4 (by rw [hOrSz]; decide)
    have h4p : (mData + MktOff.status).toNat = mData.toNat + 4 := ptr_add (b := mData) MktOff.status 4 (by rw [hPD0]; dsimp only [p0, specs] at hHi0 ⊢; omega)
    have hStPre : acctMktStatus mPre = STATUS_ACTIVE := by
      unfold acctMktStatus; rw [show MktOff.status.toNat = 4 from rfl, ← hOr0, ← h4]
      exact beq_iff_eq.mp hStActB
    unfold acctMktStatus; have : MktOff.status.toNat = 4 := rfl; rw [this, hmByteEq 4 (by decide) (Or.inl (by decide))]; exact hStPre
  exact single_mkt_mut_pres hB hInv hGlob' h0 hnd0 hWrt0 hmPre hLMPre hmPost hmPOwn hmPSz hmMag' hmDxEq
    (hmU64Eq MktOff.marketId (Or.inl (by decide))) (hmU64Eq MktOff.oiLong (Or.inr (Or.inl (by decide))))
    (hmU64Eq MktOff.oiShort (Or.inr (Or.inl (by decide)))) (hmU64Eq MktOff.rawBasisLong (Or.inr (Or.inl (by decide))))
    (hmU64Eq MktOff.rawBasisShort (Or.inr (Or.inl (by decide)))) (hmU64Eq MktOff.activeLegs (Or.inr (Or.inr (by decide))))
    (hmU64Eq MktOff.totalPosPnl (Or.inr (Or.inl (by decide)))) (hmU64Eq MktOff.realizedPool (Or.inr (Or.inl (by decide))))
    (hmU64Eq MktOff.insurance (Or.inr (Or.inl (by decide)))) (hmU64Eq MktOff.buffer (Or.inr (Or.inr (by decide))))
    (hmU64Eq MktOff.rewardAccrued (Or.inr (Or.inr (by decide)))) (fun _ => Or.inl hmSt') fun x hx hNo =>
    hMem x fun h => by
      rcases h with hS | hM | hL | hF
      · omega
      · exact hNo 0 h0 hnd0 rfl (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (by rw [hOrSz]; decide) hM)
      · exact hNo 0 h0 hnd0 rfl (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (by rw [hOrSz]; decide) hL)
      · rcases hF with hK | hK <;> exact hNo 0 h0 hnd0 rfl (slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (by rw [hOrSz]; decide) hK)

private theorem op16_post_core {dData mData : Ptr} (hdV : DexPtrValid dData) (hmV : MktPtrValid mData)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size) {sPre s1 sPost : SvmState}
    (hS1Out : memEqOutside s1.mem sPre.mem (fun x =>
      inSpan (mData + MktOff.resolvedNum) 8 x ∨ inSpan (mData + MktOff.resolvedDen) 8 x ∨
      inSpan (mData + MktOff.status) 1 x ∨ inSpan (mData + MktOff.insFronted) 8 x))
    (h1_4 : s1.mem (mData + MktOff.status) = STATUS_RESOLVED)
    (hSw : Program.sweepResolvedDust dData mData s1 = .ok () sPost) :
    SvmBktDelta dData mData [] s1 sPost ∧
    (∀ x, ¬ inSpan dData DexOff.size x → ¬ inSpan mData MktOff.size x → sPost.mem x = sPre.mem x) ∧
    (∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → (o.toNat + 8 ≤ 104 ∨ 136 ≤ o.toNat) →
      sPost.readU64 (dData + o) = sPre.readU64 (dData + o)) ∧
    (∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s1.readU64 (dData + o) = sPre.readU64 (dData + o)) ∧
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      (o.toNat + 8 ≤ 4 ∨ 5 ≤ o.toNat) → (o.toNat + 8 ≤ 272 ∨ 288 ≤ o.toNat) → (o.toNat + 8 ≤ 360 ∨ 368 ≤ o.toNat) →
      s1.readU64 (mData + o) = sPre.readU64 (mData + o)) ∧
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      (o.toNat + 8 ≤ 4 ∨ 5 ≤ o.toNat) → (o.toNat + 8 ≤ 176 ∨ 192 ≤ o.toNat) → (o.toNat + 8 ≤ 272 ∨ 288 ≤ o.toNat) →
      (o.toNat + 8 ≤ 304 ∨ 312 ≤ o.toNat) → (o.toNat + 8 ≤ 360 ∨ 368 ≤ o.toNat) → (o.toNat + 8 ≤ 400 ∨ 408 ≤ o.toNat) →
      sPost.readU64 (mData + o) = sPre.readU64 (mData + o)) ∧
    sPost.readU32 (dData + 0) = sPre.readU32 (dData + 0) ∧
    sPost.readU32 (mData + 0) = sPre.readU32 (mData + 0) ∧
    readPubkey sPost (mData + MktOff.dex) = readPubkey sPre (mData + MktOff.dex) ∧
    sPost.mem (mData + MktOff.status) = STATUS_RESOLVED := by
  have hSwSpec := kernel_sweepResolvedDust_spec dData mData s1 sPost hdV hmV hDisjDM hSw
  have hSwP := sweepResolvedDust_pres (pPtrs := []) hdV hmV hDisjDM (fun _ h => nomatch h) hSw
  have hSwSub : ∀ x, SweepDustFootprint dData mData x → inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x := fun x hSwx => by
    rcases hSwx with h | h | h | h | h | h | h | h | h
    · exact Or.inr (hmV.inSpan_sub (by decide) h)
    · exact Or.inl (hdV.inSpan_sub (by decide) h)
    · exact Or.inl (hdV.inSpan_sub (by decide) h)
    · exact Or.inl (hdV.inSpan_sub (by decide) h)
    · exact Or.inl (hdV.inSpan_sub (by decide) h)
    · exact Or.inr (hmV.inSpan_sub (by decide) h)
    · exact Or.inr (hmV.inSpan_sub (by decide) h)
    · exact Or.inr (hmV.inSpan_sub (by decide) h)
    · exact Or.inr (hmV.inSpan_sub (by decide) h)
  have hDisjOthD : ∀ (o : UInt64) (w : UInt64) x, o.toNat + w.toNat ≤ DexOff.size.toNat →
      inSpan (dData + o) w x → ¬ inSpan mData MktOff.size x := fun o w x ho hx hm =>
    not_inSpan_of_spansDisjoint hDisjDM hm (hdV.inSpan_sub ho hx)
  have hDisjOthM : ∀ (o : UInt64) (w : UInt64) x, o.toNat + w.toNat ≤ MktOff.size.toNat →
      inSpan (mData + o) w x → ¬ inSpan dData DexOff.size x := fun o w x ho hx hd =>
    not_inSpan_of_spansDisjoint hDisjDM.symm hd (hmV.inSpan_sub ho hx)
  have svDisj : ∀ {base len o1 w1 o2 w2 x : UInt64}, SpanValid base len →
      o1.toNat + w1.toNat ≤ len.toNat → o2.toNat + w2.toNat ≤ len.toNat →
      inSpan (base + o1) w1 x → inSpan (base + o2) w2 x →
      (o1.toNat + w1.toNat ≤ o2.toNat ∨ o2.toNat + w2.toNat ≤ o1.toNat) → False :=
    fun hv h1 h2 hx1 hx2 hDisj => spanValid_field_disj hv h1 h2
      (by unfold FieldSpan.disjoint; dsimp only; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hDisj) hx1 hx2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hS1NotDex : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s1.readU64 (dData + o) = sPre.readU64 (dData + o) := fun o ho =>
    hdV.memEqOutside_readU64 (off := o) ho (memEqOutside_weaken (R2 := MemStackOr _) hS1Out fun _ h => Or.inr h) fun x hx hr =>
      hDisjOthD o 8 x ho hx (by rcases hr with h | h | h | h <;> exact hmV.inSpan_sub (by decide) h)
  have hS1NotMkt : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      (o.toNat + 8 ≤ 4 ∨ 5 ≤ o.toNat) → (o.toNat + 8 ≤ 272 ∨ 288 ≤ o.toNat) → (o.toNat + 8 ≤ 360 ∨ 368 ≤ o.toNat) →
      s1.readU64 (mData + o) = sPre.readU64 (mData + o) := fun o ho h4 h272 h360 =>
    hmV.memEqOutside_readU64 (off := o) ho (memEqOutside_weaken (R2 := MemStackOr _) hS1Out fun _ h => Or.inr h) fun x hx hr => by
      have hM4 : MktOff.status.toNat = 4 := rfl
      have hM272 : MktOff.resolvedNum.toNat = 272 := by decide
      have hM280 : MktOff.resolvedDen.toNat = 280 := by decide
      have hM360 : MktOff.insFronted.toNat = 360 := by decide
      rcases hr with h | h | h | h <;> exact svDisj hmV ho (by decide) hx h (by omega)
  have hDPostNot : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → (o.toNat + 8 ≤ 104 ∨ 136 ≤ o.toNat) →
      sPost.readU64 (dData + o) = sPre.readU64 (dData + o) := fun o ho hOut =>
    (hdV.memEqOutside_readU64 (off := o) ho (memEqOutside_weaken (R2 := MemStackOr _) hSwSpec.1 fun _ h => Or.inr h) fun x hx hr => by
      have hD104 : DexOff.totalInsurance.toNat = 104 := by decide
      have hD112 : DexOff.totalResidual.toNat = 112 := by decide
      have hD120 : DexOff.totalRewards.toNat = 120 := by decide
      have hD128 : DexOff.totalBuffer.toNat = 128 := by decide
      rcases hSwSub x hr with hd | hm
      · rcases hr with h | h | h | h | h | h | h | h | h
        · exact absurd h (spanValid_disj_other_acct hdV hmV ho (by decide) hDisjDM hx)
        · exact svDisj hdV ho (by decide) hx h (by omega)
        · exact svDisj hdV ho (by decide) hx h (by omega)
        · exact svDisj hdV ho (by decide) hx h (by omega)
        · exact svDisj hdV ho (by decide) hx h (by omega)
        all_goals exact absurd h (spanValid_disj_other_acct hdV hmV ho (by decide) hDisjDM hx)
      · exact hDisjOthD o 8 x ho hx hm).trans (hS1NotDex o ho)
  have hMPostNot : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      (o.toNat + 8 ≤ 4 ∨ 5 ≤ o.toNat) → (o.toNat + 8 ≤ 176 ∨ 192 ≤ o.toNat) → (o.toNat + 8 ≤ 272 ∨ 288 ≤ o.toNat) →
      (o.toNat + 8 ≤ 304 ∨ 312 ≤ o.toNat) → (o.toNat + 8 ≤ 360 ∨ 368 ≤ o.toNat) → (o.toNat + 8 ≤ 400 ∨ 408 ≤ o.toNat) →
      sPost.readU64 (mData + o) = sPre.readU64 (mData + o) := fun o ho h4 h176 h272 h304 h360 h400 =>
    (hmV.memEqOutside_readU64 (off := o) ho (memEqOutside_weaken (R2 := MemStackOr _) hSwSpec.1 fun _ h => Or.inr h) fun x hx hr => by
      have hM176 : MktOff.realizedPool.toNat = 176 := by decide
      have hM184 : MktOff.insurance.toNat = 184 := by decide
      have hM304 : MktOff.rewardAccrued.toNat = 304 := by decide
      have hM360 : MktOff.insFronted.toNat = 360 := by decide
      have hM400 : MktOff.buffer.toNat = 400 := by decide
      rcases hSwSub x hr with hd | hm
      · exact hDisjOthM o 8 x ho hx hd
      · rcases hr with h | h | h | h | h | h | h | h | h
        · exact svDisj hmV ho (by decide) hx h (by omega)
        · exact absurd h (spanValid_disj_other_acct hmV hdV ho (by decide) hDisjDM.symm hx)
        · exact absurd h (spanValid_disj_other_acct hmV hdV ho (by decide) hDisjDM.symm hx)
        · exact absurd h (spanValid_disj_other_acct hmV hdV ho (by decide) hDisjDM.symm hx)
        · exact absurd h (spanValid_disj_other_acct hmV hdV ho (by decide) hDisjDM.symm hx)
        all_goals exact svDisj hmV ho (by decide) hx h (by omega)).trans (hS1NotMkt o ho h4 h272 h360)
  have hD0NW : (dData + 0).toNat + 4 ≤ 2 ^ 64 := by rw [u64_add_0]; have := hdV.2; have : DexOff.size.toNat = 136 := rfl; omega
  have hM0NW : (mData + 0).toNat + 4 ≤ 2 ^ 64 := by rw [u64_add_0]; have := hmV.2; have : MktOff.size.toNat = 464 := rfl; omega
  have hD32 : sPost.readU32 (dData + 0) = sPre.readU32 (dData + 0) :=
    readU32_eq_of_memEqRange hD0NW fun x hx =>
      have hx' : inSpan (dData + 0) 4 x := by simpa [u64_add_0] using hx
      (hSwSpec.1 x fun hr => (hSwSub x hr).elim
        (by rintro h; rcases hr with h | h | h | h | h | h | h | h | h
            · exact absurd h (spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx')
            · exact spanValid_field_disj hdV (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx' h
            · exact spanValid_field_disj hdV (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx' h
            · exact spanValid_field_disj hdV (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx' h
            · exact spanValid_field_disj hdV (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx' h
            all_goals exact absurd h (spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx'))
        (hDisjOthD 0 4 x (by decide) hx')).trans
      (hS1Out x fun hr => hDisjOthD 0 4 x (by decide) hx' (by rcases hr with h | h | h | h <;> exact hmV.inSpan_sub (by decide) h))
  have hM32 : sPost.readU32 (mData + 0) = sPre.readU32 (mData + 0) :=
    readU32_eq_of_memEqRange hM0NW fun x hx =>
      have hx' : inSpan (mData + 0) 4 x := by simpa [u64_add_0] using hx
      (hSwSpec.1 x fun hr => (hSwSub x hr).elim (hDisjOthM 0 4 x (by decide) hx')
        (by rintro h; rcases hr with h | h | h | h | h | h | h | h | h
            · exact spanValid_field_disj hmV (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx' h
            · exact absurd h (spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx')
            · exact absurd h (spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx')
            · exact absurd h (spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx')
            · exact absurd h (spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx')
            all_goals exact spanValid_field_disj hmV (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx' h)).trans
      (hS1Out x fun hr => by rcases hr with h | h | h | h <;> exact spanValid_field_disj hmV (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx' h)
  have hMDx : readPubkey sPost (mData + MktOff.dex) = readPubkey sPre (mData + MktOff.dex) :=
    readPubkey_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx =>
      (hSwSpec.1 x fun hr => (hSwSub x hr).elim (hDisjOthM MktOff.dex 32 x (by decide) hx)
        (by rintro h; rcases hr with h | h | h | h | h | h | h | h | h
            · exact spanValid_field_disj hmV (off1 := MktOff.dex) (w1 := 32) (by decide) (by decide) (by decide) hx h
            · exact absurd h (spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx)
            · exact absurd h (spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx)
            · exact absurd h (spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx)
            · exact absurd h (spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx)
            all_goals exact spanValid_field_disj hmV (off1 := MktOff.dex) (w1 := 32) (by decide) (by decide) (by decide) hx h)).trans
      (hS1Out x fun hr => by rcases hr with h | h | h | h <;> exact spanValid_field_disj hmV (off1 := MktOff.dex) (w1 := 32) (by decide) (by decide) (by decide) hx h)
  have hMSt : sPost.mem (mData + MktOff.status) = STATUS_RESOLVED := by
    have h4S : sPost.mem (mData + MktOff.status) = s1.mem (mData + MktOff.status) :=
      hSwSpec.1 _ fun hr =>
        have hx4 : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) :=
          ⟨Nat.le_refl _, by have := (hmV.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).2.1; have : (1 : UInt64).toNat = 1 := rfl; omega⟩
        (hSwSub _ hr).elim (hDisjOthM MktOff.status 1 _ (by decide) hx4)
          (by rintro h; rcases hr with h | h | h | h | h | h | h | h | h
              · exact spanValid_field_disj hmV (off1 := MktOff.status) (w1 := 1) (by decide) (by decide) (by decide) hx4 h
              · exact absurd h (spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx4)
              · exact absurd h (spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx4)
              · exact absurd h (spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx4)
              · exact absurd h (spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx4)
              all_goals exact spanValid_field_disj hmV (off1 := MktOff.status) (w1 := 1) (by decide) (by decide) (by decide) hx4 h)
    exact h4S.trans h1_4
  exact ⟨hSwP.bkt, fun x hND hNM => (hSwSpec.1 x fun hr => (hSwSub x hr).elim hND hNM).trans (hS1Out x fun hr => by rcases hr with h | h | h | h <;> exact hNM (hmV.inSpan_sub (by decide) h)),
    hDPostNot, hS1NotDex, hS1NotMkt, hMPostNot, hD32, hM32, hMDx, hMSt⟩

theorem op16_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hRun : Program.handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleResolveMarket at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨dex, mkt, ixSl, progId⟩, _, hP, hRun⟩
  obtain ⟨rfl, hLen2, rfl, rfl, rfl, rfl, hnd0, hnd1⟩ := hv.parseStrict2_ok hP
  have h0 : 0 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h1 : 1 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun with ⟨_, hW1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk0, hRun⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun with ⟨_, hChk1, hRun⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun with ⟨_, hEqDex, hRun⟩
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag, hdSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  obtain ⟨mPre, hmPre, hmOwn, hmSz, hmMag, hmSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h1 hnd1 (by decide) hChk1
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := ⟨hdSpan.1, hdSpan.2⟩
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) := ⟨hmSpan.1, hmSpan.2⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hW0).1
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hW1).1
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key
  let p0 := accPtr ACC_MEM_LO specs 0; let p1 := accPtr ACC_MEM_LO specs 1
  let dData := AccountView.dataPtr p0; let mData := AccountView.dataPtr p1
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty k1 = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hOrSz0 : (c.acctOrEmpty k0).data.size = 136 := by rw [hOr0, hdSz]; rfl
  have hOrSz1 : (c.acctOrEmpty k1).data.size = 464 := by rw [hOr1, hmSz]; rfl
  have hHi0 : p0.toNat + 88 + 136 + 10240 < 2 ^ 64 := by have := hI0.2.1; rw [hOrSz0, hMaxP] at this; exact this
  have hHi1 : p1.toNat + 88 + 464 + 10240 < 2 ^ 64 := by have := hI1.2.1; rw [hOrSz1, hMaxP] at this; exact this
  have hPD0 : dData.toNat = p0.toNat + 88 := dataPtr_toNat_of_lt (a := p0) (by dsimp only [p0, specs] at hHi0 ⊢; omega)
  have hPD1 : mData.toNat = p1.toNat + 88 := dataPtr_toNat_of_lt (a := p1) (by dsimp only [p1, specs] at hHi1 ⊢; omega)
  have hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size := by
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1
    unfold spansDisjoint; have : DexOff.size.toNat = 136 := rfl; have : MktOff.size.toNat = 464 := rfl
    rcases hD with hL | hR
    · left; dsimp only [dData, mData, p0, p1, specs] at hPD0 hPD1 hHi0 hHi1 hL ⊢; rw [hPD0, hPD1]; omega
    · right; dsimp only [dData, mData, p0, p1, specs] at hPD0 hPD1 hHi0 hHi1 hR ⊢; rw [hPD0, hPD1]; omega
  have hKeyEq : k0 = acctMktDex mPre := by
    have hEq := ((prog_requireKeyEq_ok_iff ..).mp hEqDex).1
    have hMkD := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.dex.toNat) (by rw [hOr1, hmSz]; decide)
    rw [hOr1] at hMkD; exact hI0.2.2.2.1.symm.trans (hEq.trans hMkD)
  have hRun := bind_loadU8_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun
  have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun; have ⟨_, hRun⟩ := bind_require_ok hRun
  have hRun := bind_loadU64_ok hRun; have hRun := bind_loadU64_ok hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sa, ha, hRun⟩; rw [storeU64_ok_iff] at ha; subst sa
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sb, hb, hRun⟩; rw [storeU64_ok_iff] at hb; subst sb
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sc, hc, hRun⟩; rw [storeU8_ok_iff] at hc; subst sc
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s1, h1s, hSw⟩; rw [storeU64_ok_iff] at h1s
  have hS1Out : memEqOutside s1.mem sPre.mem (fun x =>
      inSpan (mData + MktOff.resolvedNum) 8 x ∨ inSpan (mData + MktOff.resolvedDen) 8 x ∨
      inSpan (mData + MktOff.status) 1 x ∨ inSpan (mData + MktOff.insFronted) 8 x) := by
    rw [h1s]; intro x hx
    rw [mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.insFronted) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inr h)))),
        mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
        mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.resolvedDen) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inl h))),
        mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.resolvedNum) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inl h))]
  have h1_4 : s1.mem (mData + MktOff.status) = STATUS_RESOLVED := by
    have h4nw := (hmV.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide))
    rw [h1s, mem_writeU64_outside_span _ _ _ _ (hmV.off_noWrap (off := MktOff.insFronted) (w := 8) (by decide) (by decide)).2.1
      (spanValid_field_disj hmV (off1 := MktOff.status) (w1 := 1) (by decide) (by decide) (by decide) ⟨Nat.le_refl _, by
        have : (1 : UInt64).toNat = 1 := rfl; rw [h4nw.1]; have := h4nw.2.1; omega⟩),
      mem_writeU8_same]
  obtain ⟨hSwBkt, hCleanM, hDPostNot, hS1NotDex, hS1NotMkt, hMPostNot, hDPost32, hMPost32, hMDexPostS, hMStPostS⟩ :=
    op16_post_core hdV hmV hDisjDM hS1Out h1_4 hSw
  have hDirtyMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        (fun k => k = k0 ∨ k = k1) (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x _ hNo =>
    hCleanM x
      (fun hin => hNo 0 h0 hnd0 (Or.inl rfl) (by
        have hin0 : inSpan (dData + 0) DexOff.size x := by simpa [u64_add_0] using hin
        exact slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := 0) (w := DexOff.size) (by rw [hOr0, hdSz]; decide) hin0))
      (fun hin => hNo 1 h1 hnd1 (Or.inr rfl) (by
        have hin1 : inSpan (mData + 0) MktOff.size x := by simpa [u64_add_0] using hin
        exact slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := 0) (w := MktOff.size) (by rw [hOr1, hmSz]; decide) hin1))
  have hHdr01 : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j = 0 ∨ j = 1 → ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO specs j) x → sPost.mem x = sPre.mem x := fun j hj hnd h01 x hx => by
    let pj := accPtr ACC_MEM_LO specs j
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have h40 := ptr_add (b := pj) 40 40 (by have := hIj.2.1; dsimp only [pj, specs] at *; omega)
    have h80 := ptr_add (b := pj) 80 80 (by have := hIj.2.1; dsimp only [pj, specs] at *; omega)
    have hInFull : inSlotFull pj (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      unfold inSlotOwnerDataLen inSpanNat at hx; unfold inSlotFull inSpanNat
      rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> (have := hIj.2.1; dsimp only [pj, specs] at *; omega)
    rcases h01 with rfl | rfl
    · dsimp only [pj, specs] at hInFull
      exact hCleanM x (fun hd => by
        dsimp only [inSpan] at hd; unfold inSlotOwnerDataLen inSpanNat at hx; have : DexOff.size.toNat = 136 := rfl
        rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> (dsimp only [dData, p0, pj, specs] at hPD0 hd h ⊢; rw [hPD0] at hd; omega))
        (fun hm => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by decide) hnd1 hnd0 hInFull (by
          have hm1 : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) MktOff.size x := by simpa [mData, p1, specs, u64_add_0] using hm
          exact slot_inSlotFull_of_span (progId := df.percProgId) hB h1 hnd1 (off := 0) (w := MktOff.size) (by rw [hOr1, hmSz]; decide) hm1))
    · dsimp only [pj, specs] at hInFull
      exact hCleanM x (fun hd => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h1 (by decide) hnd0 hnd1 hInFull (by
        have hd0 : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) DexOff.size x := by simpa [dData, p0, specs, u64_add_0] using hd
        exact slot_inSlotFull_of_span (progId := df.percProgId) hB h0 hnd0 (off := 0) (w := DexOff.size) (by rw [hOr0, hdSz]; decide) hd0))
        (fun hm => by
          dsimp only [inSpan] at hm; unfold inSlotOwnerDataLen inSpanNat at hx; have : MktOff.size.toNat = 464 := rfl
          rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> (dsimp only [mData, p1, pj, specs] at hPD1 hm h ⊢; rw [hPD1] at hm; omega))
  obtain ⟨dPost, hdPost, hdPOwn, hdPSz, _, _, _, hdPU32, hdPU64, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    sPost k0 dPre hB hdPre 0 h0 rfl hnd0 hWrt0 (fun x hx => hHdr01 0 h0 hnd0 (Or.inl rfl) x (Or.inl hx)) (fun x hx => hHdr01 0 h0 hnd0 (Or.inl rfl) x (Or.inr hx))
  obtain ⟨mPost, hmPost, hmPOwn, hmPSz, _, hmPByte, _, hmPU32, hmPU64, hmPPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    sPost k1 mPre hB hmPre 1 h1 rfl hnd1 hWrt1 (fun x hx => hHdr01 1 h1 hnd1 (Or.inr rfl) x (Or.inl hx)) (fun x hx => hHdr01 1 h1 hnd1 (Or.inr rfl) x (Or.inr hx))
  have hLDPost : isLiveDexAcct df.percProgId dPost :=
    ⟨hdPOwn.trans hdOwn, hdPSz.trans hdSz, by
      unfold acctMagic
      have h0u : byteArrayReadU32 dPost.data 0 = sPost.readU32 (dData + 0) := by simpa [dData, p0, specs] using hdPU32 0 (by rw [hdSz]; decide)
      have hr : sPre.readU32 (dData + 0) = byteArrayReadU32 dPre.data 0 :=
        hOr0 ▸ by simpa [dData, p0, specs, sPre] using serializeTx_slot_readU32 c metas signers ix df.percProgId hB h0 hnd0 (off := 0) (by rw [hOr0, hdSz]; decide)
      rw [h0u, hDPost32, hr]; exact hdMag⟩
  have hMagM' : acctMagic mPost = MAGIC_MARKET := by
    unfold acctMagic
    have h0u : byteArrayReadU32 mPost.data 0 = sPost.readU32 (mData + 0) := by simpa [mData, p1, specs] using hmPU32 0 (by rw [hmSz]; decide)
    have hr : sPre.readU32 (mData + 0) = byteArrayReadU32 mPre.data 0 :=
      hOr1 ▸ by simpa [mData, p1, specs, sPre] using serializeTx_slot_readU32 c metas signers ix df.percProgId hB h1 hnd1 (off := 0) (by rw [hOr1, hmSz]; decide)
    rw [h0u, hMPost32, hr]; exact hmMag
  have hMDexPost : acctMktDex mPost = acctMktDex mPre := by
    unfold acctMktDex
    have hpk : byteArrayReadPubkey mPost.data MktOff.dex.toNat = readPubkey sPost (mData + MktOff.dex) := by
      simpa [mData, p1, specs] using hmPPk MktOff.dex.toNat (by rw [hmSz]; decide)
    have hr : readPubkey sPre (mData + MktOff.dex) = byteArrayReadPubkey mPre.data MktOff.dex.toNat :=
      hOr1 ▸ by simpa [mData, p1, specs, sPre] using serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.dex.toNat) (by rw [hOr1, hmSz]; decide)
    rw [hpk, hMDexPostS, hr]
  have hMStPost : acctMktStatus mPost = STATUS_RESOLVED := by
    unfold acctMktStatus; have : MktOff.status.toNat = 4 := rfl; rw [this, hmPByte 4 (by rw [hmSz]; decide)]; exact hMStPostS
  by_cases hDx : acctMktDex mPre = df.dexKey
  · have hK0Eq : k0 = df.dexKey := hKeyEq.trans hDx
    have hNeDM : k1 ≠ df.dexKey := fun e => by rw [← hK0Eq] at e; exact txAccSpecs_nonDup_key_ne c metas signers h0 h1 (by decide) hnd0 hnd1 e.symm
    have hCleanPair := dirty_mem_clean_pair hB (fun k => k = k0 ∨ k = k1) ⟨dPre, hK0Eq ▸ hdPre⟩ hDirtyMem
    have hDPostRead : ∀ o : UInt64, o.toNat + 8 ≤ 136 → (byteArrayReadU64 dPost.data o.toNat).toNat = (sPost.readU64 (dData + o)).toNat := fun o ho => by
      have he : byteArrayReadU64 dPost.data o.toNat = sPost.readU64 (dData + o) := by
        simpa [dData, p0, specs] using hdPU64 o.toNat (by rw [hdSz]; exact ho)
      rw [he]
    have hDPreRead : ∀ o : UInt64, o.toNat + 8 ≤ 136 → (byteArrayReadU64 dPre.data o.toNat).toNat = (s1.readU64 (dData + o)).toNat := fun o ho => by
      have hr : sPre.readU64 (dData + o) = byteArrayReadU64 dPre.data o.toNat :=
        hOr0 ▸ by simpa [dData, p0, specs, sPre] using serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 (off := o.toNat) (by rw [hOr0, hdSz]; exact ho)
      rw [hS1NotDex o ho, hr]
    have hMPostRead : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (byteArrayReadU64 mPost.data o.toNat).toNat = (sPost.readU64 (mData + o)).toNat := fun o ho => by
      have he : byteArrayReadU64 mPost.data o.toNat = sPost.readU64 (mData + o) := by
        simpa [mData, p1, specs] using hmPU64 o.toNat (by rw [hmSz]; exact ho)
      rw [he]
    have hMPreRead : ∀ o : UInt64, o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 4 ∨ 5 ≤ o.toNat) → (o.toNat + 8 ≤ 272 ∨ 288 ≤ o.toNat) →
        (o.toNat + 8 ≤ 360 ∨ 368 ≤ o.toNat) → (byteArrayReadU64 mPre.data o.toNat).toNat = (s1.readU64 (mData + o)).toNat := fun o ho h4 h272 h360 => by
      have hr : sPre.readU64 (mData + o) = byteArrayReadU64 mPre.data o.toNat :=
        hOr1 ▸ by simpa [mData, p1, specs, sPre] using serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 (off := o.toNat) (by rw [hOr1, hmSz]; exact ho)
      rw [hS1NotMkt o ho h4 h272 h360, hr]
    have hMFld : ∀ (o : UInt64), o.toNat + 8 ≤ 464 → (o.toNat + 8 ≤ 4 ∨ 5 ≤ o.toNat) → (o.toNat + 8 ≤ 176 ∨ 192 ≤ o.toNat) →
        (o.toNat + 8 ≤ 272 ∨ 288 ≤ o.toNat) → (o.toNat + 8 ≤ 304 ∨ 312 ≤ o.toNat) → (o.toNat + 8 ≤ 360 ∨ 368 ≤ o.toNat) →
        (o.toNat + 8 ≤ 400 ∨ 408 ≤ o.toNat) → byteArrayReadU64 mPost.data o.toNat = byteArrayReadU64 mPre.data o.toNat := fun o ho h4 h176 h272 h304 h360 h400 => by
      have he : byteArrayReadU64 mPost.data o.toNat = sPost.readU64 (mData + o) := by
        simpa [mData, p1, specs] using hmPU64 o.toNat (by rw [hmSz]; exact ho)
      have hr : sPre.readU64 (mData + o) = byteArrayReadU64 mPre.data o.toNat :=
        hOr1 ▸ by simpa [mData, p1, specs, sPre] using serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 (off := o.toNat) (by rw [hOr1, hmSz]; exact ho)
      rw [he, hMPostNot o ho h4 h176 h272 h304 h360 h400, hr]
    have hBMPre : isLiveDexMktBool df mPre = true := isLiveDexMktBool_eq_true_iff.mpr ⟨⟨hmOwn, hmSz, hmMag⟩, hDx⟩
    have hBMPost : isLiveDexMktBool df mPost = true := isLiveDexMktBool_eq_true_iff.mpr ⟨⟨hmPOwn.trans hmOwn, hmPSz.trans hmSz, hMagM'⟩, hMDexPost.trans hDx⟩
    refine dexLifecycleInv_of_dex_pair hInv hGlob' (hK0Eq ▸ hdPre) ⟨hdOwn, hdSz, hdMag⟩ (hK0Eq ▸ hdPost) hLDPost
      (by unfold acctDexNextMarketId
          have he : byteArrayReadU64 dPost.data DexOff.nextMarketId.toNat = sPost.readU64 (dData + DexOff.nextMarketId) := by
            simpa [dData, p0, specs] using hdPU64 DexOff.nextMarketId.toNat (by rw [hdSz]; decide)
          have hr : sPre.readU64 (dData + DexOff.nextMarketId) = byteArrayReadU64 dPre.data DexOff.nextMarketId.toNat :=
            hOr0 ▸ by simpa [dData, p0, specs, sPre] using serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 (off := DexOff.nextMarketId.toNat) (by rw [hOr0, hdSz]; decide)
          rw [he, hDPostNot DexOff.nextMarketId (by decide) (Or.inl (by decide)), hr])
      hNeDM hmPre hmPost (fun k a hnd hk1 => hCleanPair k a (by rintro (rfl | rfl); exact hnd hK0Eq; exact hk1 rfl))
      hmPOwn hmPSz (hMagM'.trans hmMag.symm) (isLiveMktAcct_not_closed ⟨hmOwn, hmSz, hmMag⟩)
      (fun _ => ⟨hMDexPost, hMFld MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hMFld MktOff.oiLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hMFld MktOff.oiShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hMFld MktOff.rawBasisLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hMFld MktOff.rawBasisShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hMFld MktOff.activeLegs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hMFld MktOff.totalPosPnl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        fun _ => Or.inr (Or.inr hMStPost)⟩)
      (fun hLP => absurd hLP (isLiveMktAcct_not_pfl ⟨hmOwn, hmSz, hmMag⟩))
      (by simp only [hBMPost, hBMPre, ↓reduceIte]; unfold acctMktRealizedPool acctDexTotalResidual; rw [hMPostRead _ (by decide), hDPreRead _ (by decide), hMPreRead _ (by decide) (by decide) (by decide) (by decide), hDPostRead _ (by decide)]; exact hSwBkt.mR_dR)
      (by simp only [hBMPost, hBMPre, ↓reduceIte]; unfold acctMktInsurance acctDexTotalInsurance; rw [hMPostRead _ (by decide), hDPreRead _ (by decide), hMPreRead _ (by decide) (by decide) (by decide) (by decide), hDPostRead _ (by decide)]; exact hSwBkt.mI_dI)
      (by simp only [hBMPost, hBMPre, ↓reduceIte]; unfold acctMktBuffer acctDexTotalBuffer; rw [hMPostRead _ (by decide), hDPreRead _ (by decide), hMPreRead _ (by decide) (by decide) (by decide) (by decide), hDPostRead _ (by decide)]; exact hSwBkt.mB_dB)
      (by simp only [hBMPost, hBMPre, ↓reduceIte]; unfold acctMktRewardAccrued acctDexTotalRewards; rw [hMPostRead _ (by decide), hDPreRead _ (by decide), hMPreRead _ (by decide) (by decide) (by decide) (by decide), hDPostRead _ (by decide)]; exact hSwBkt.mF_dF)
      (by have bp0 : isLiveDexPflBool df mPre = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl ⟨hmOwn, hmSz, hmMag⟩ (isLiveDexPflBool_eq_true_iff.mp h).1
          have bp1 : isLiveDexPflBool df mPost = false := Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl ⟨hmPOwn.trans hmOwn, hmPSz.trans hmSz, hMagM'⟩ (isLiveDexPflBool_eq_true_iff.mp h).1
          unfold pflTotalCapNat; rw [hmPost, hmPre]; simp only [bp1, bp0, Bool.false_eq_true, ↓reduceIte]
          unfold acctDexTotalCapital; rw [hDPreRead _ (by decide), hDPostRead _ (by decide)]
          have hc := hSwBkt.cap_dC; change 0 + (s1.readU64 (dData + DexOff.totalCapital)).toNat ≤ 0 + (sPost.readU64 (dData + DexOff.totalCapital)).toNat at hc; omega)
  · have hEqData := dataEq_of_lamDirty_mem (df := df) hB (fun x => x = k0 ∨ x = k1) (fun _ => False) (fun x hx hDir _ => hDirtyMem x hx hDir)
    have hNe0D : k0 ≠ df.dexKey := fun e => hDx (hKeyEq.symm.trans e)
    have hmPre' : c.accts k1 = some mPre := hmPre
    have hNe1D : k1 ≠ df.dexKey := fun e => by obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1; rw [← e] at hD0; rw [hmPre'] at hD0; cases hD0; exact isLiveMktAcct_not_dex ⟨hmOwn, hmSz, hmMag⟩ hLD0
    refine dexLifecycleInv_of_df_data_eq hInv hGlob' ?_ ?_ ?_
    · intro k a hA hC
      by_cases hDk : k = k0 ∨ k = k1
      · exfalso; rcases hDk with rfl | rfl
        · rw [hdPre] at hA; cases hA
          rcases hC with ⟨hL, _⟩ | ⟨hL, _⟩ | hCl | hkD
          · exact isLiveDexAcct_not_mkt ⟨hdOwn, hdSz, hdMag⟩ hL
          · exact isLiveDexAcct_not_pfl ⟨hdOwn, hdSz, hdMag⟩ hL
          · exact isLiveDexAcct_not_closed ⟨hdOwn, hdSz, hdMag⟩ hCl
          · exact hNe0D hkD
        · rw [hmPre'] at hA; cases hA
          rcases hC with ⟨_, hD⟩ | ⟨hL, _⟩ | hCl | hkD
          · exact hDx hD
          · exact isLiveMktAcct_not_pfl ⟨hmOwn, hmSz, hmMag⟩ hL
          · exact isLiveMktAcct_not_closed ⟨hmOwn, hmSz, hmMag⟩ hCl
          · exact hNe1D hkD
      · exact hEqData.1 k a hDk hA
    · intro k a hA hO hM
      by_cases hDk : k = k0 ∨ k = k1
      · rcases hDk with rfl | rfl
        · rw [hdPre] at hA; cases hA
          exact ⟨dPost, hdPost, hdPOwn.trans hO, by rw [hLDPost.2.2]; decide,
            fun _ => Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_mkt hLDPost (isLiveDexMktBool_eq_true_iff.mp h).1,
            fun _ => Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLDPost (isLiveDexPflBool_eq_true_iff.mp h).1⟩
        · rw [hmPre'] at hA; cases hA
          exact ⟨mPost, hmPost, hmPOwn.trans hO, by rw [hMagM']; decide,
            fun _ => Bool.eq_false_iff.mpr fun h => hDx (hMDexPost.symm.trans (isLiveDexMktBool_eq_true_iff.mp h).2),
            fun _ => Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl ⟨hmPOwn.trans hmOwn, hmPSz.trans hmSz, hMagM'⟩ (isLiveDexPflBool_eq_true_iff.mp h).1⟩
      · obtain ⟨a', hA', hO', hDt'⟩ := hEqData.1 k a hDk hA
        have he := acct_eq_data_fields (progId := df.percProgId) hO' hDt'
        exact ⟨a', hA', hO'.trans hO, he.magic.symm ▸ hM,
          fun hf => Bool.eq_false_iff.mpr fun ht => Bool.eq_false_iff.mp hf (let hp := isLiveDexMktBool_eq_true_iff.mp ht; isLiveDexMktBool_eq_true_iff.mpr ⟨he.liveMkt.mp hp.1, he.mktDex ▸ hp.2⟩),
          fun hf => Bool.eq_false_iff.mpr fun ht => Bool.eq_false_iff.mp hf (let hp := isLiveDexPflBool_eq_true_iff.mp ht; isLiveDexPflBool_eq_true_iff.mpr ⟨he.livePfl.mp hp.1, he.pflDex ▸ hp.2⟩)⟩
    · intro k a' hA' hC'
      by_cases hDk : k = k0 ∨ k = k1
      · exfalso; rcases hDk with rfl | rfl
        · rw [hdPost] at hA'; cases hA'
          rcases hC' with ⟨hL, _⟩ | ⟨hL, _⟩ | hkD
          · exact isLiveDexAcct_not_mkt hLDPost hL
          · exact isLiveDexAcct_not_pfl hLDPost hL
          · exact hNe0D hkD
        · rw [hmPost] at hA'; cases hA'
          rcases hC' with ⟨_, hD⟩ | ⟨hL, _⟩ | hkD
          · exact hDx (hMDexPost.symm.trans hD)
          · exact isLiveMktAcct_not_pfl ⟨hmPOwn.trans hmOwn, hmPSz.trans hmSz, hMagM'⟩ hL
          · exact hNe1D hkD
      · cases hPre : c.accts k with
        | some a => obtain ⟨a2, hA2, hO2, hD2⟩ := hEqData.1 k a hDk hPre; rw [hA2] at hA'; cases hA'; exact ⟨a, rfl, hO2.symm, hD2.symm⟩
        | none =>
          have hSz0 := hEqData.2 k a' hDk hPre hA'; obtain ⟨d0, hD0, _, _⟩ := hInv.2.2.2.1
          rcases hC' with ⟨hL, _⟩ | ⟨hL, _⟩ | rfl
          · exact absurd hL.2.1 (by rw [hSz0]; decide)
          · exact absurd hL.2.1 (by rw [hSz0]; decide)
          · rw [hD0] at hPre; cases hPre


end Percolator.Verify.WindDownReachability
