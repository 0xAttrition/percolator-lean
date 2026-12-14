import Percolator.Verify.TypedRewardBurnPre

/-!
Prerequisites, staging postcondition, and memory transport helpers for constructive native wSOL
sink settlement (`burnMode ≠ 0`) without any assumed `NativeSyscallStage` or escrow-backing premise.
-/
namespace Percolator.Verify.TypedRewardSinkPre

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardAccountDbClosureFinal
open Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardBurnPre

/-- Pre-execution account, readback, and native wSOL sink prerequisites on the serialized
transaction. Contains zero escrow-backing or `totalBids`-dependent premises: `debit`, `credit`,
`nativeDebit`, and `nativeCredit` are all derived from `CompleteRewardDbInv`. -/
structure SinkPre (a e : Pubkey) (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn)
    (v : Pubkey → AccountView) (au m p y : AccountView) : Prop where
  active : L.activeEpoch? = some e
  reads : RewardDbReadback L c v (t.serialize L c)
  geo : GeoS (v L.cfgKey) (v e) au (v L.targetEscrowKey) m p y
  sinkNW : y.toNat + 253 < 2 ^ 64
  cfgKey : accKey (t.serialize L c) (v L.cfgKey) = L.cfgKey
  auKey : accKey (t.serialize L c) au = a
  bumpEq : (t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump) =
    dbByte c L.cfgKey RewOff.pdaBump
  sinkCursor : AccountView.nextCursor p (t.serialize L c) = .ok y (t.serialize L c)
  sinkNonDup : ((t.serialize L c).readU8 y == ABI.nonDupMarker) = true
  sinkCfgKey : readPubkey (t.serialize L c) y.keyPtr =
    readPubkey (t.serialize L c) ((v L.cfgKey).dataPtr + RewOff.burnSinkTok)
  tokProg : accKey (t.serialize L c) p = splTokenProgId
  mintOwner : accOwner (t.serialize L c) m = splTokenProgId
  escOwner : accOwner (t.serialize L c) (v L.targetEscrowKey) = splTokenProgId
  sinkOwner : accOwner (t.serialize L c) y = splTokenProgId
  escMint : readPubkey (t.serialize L c) (v L.targetEscrowKey).dataPtr =
    accKey (t.serialize L c) m
  sinkMint : readPubkey (t.serialize L c) y.dataPtr = accKey (t.serialize L c) m
  escAuth : readPubkey (t.serialize L c) ((v L.targetEscrowKey).dataPtr + 32) =
    dbPubkey c L.targetEscrowKey 32
  escSize : (t.serialize L c).readU64 (v L.targetEscrowKey + 80) = 165
  mintSize : (t.serialize L c).readU64 (m + 80) = 82
  sinkSize : (t.serialize L c).readU64 (y + 80) = 165
  mintInit : (t.serialize L c).mem (m.dataPtr + 45) = 1
  mintDecimals : (t.serialize L c).mem (m.dataPtr + 44) =
    (t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals)
  escInit : (t.serialize L c).mem ((v L.targetEscrowKey).dataPtr + 108) =
    dbByte c L.targetEscrowKey 108
  sinkInit : (t.serialize L c).mem (y.dataPtr + 108) = 1
  sinkNative : (t.serialize L c).readU32 (y.dataPtr + 109) ≠ 0
  escDelegate : (t.serialize L c).readU32 ((v L.targetEscrowKey).dataPtr + 72) =
    byteArrayReadU32 (dbData c L.targetEscrowKey) 72
  escNativeLamports :
    ((t.serialize L c).readU64 ((v L.targetEscrowKey).dataPtr + 64)).toNat ≤
      ((t.serialize L c).readU64 (v L.targetEscrowKey + 72)).toNat
  sinkBalHeadroom :
    ((t.serialize L c).readU64 (y.dataPtr + 64)).toNat +
      ((t.serialize L c).readU64 ((v L.targetEscrowKey).dataPtr + 64)).toNat < 2 ^ 64
  sinkLamHeadroom :
    ((t.serialize L c).readU64 (y + 72)).toNat +
      ((t.serialize L c).readU64 (v L.targetEscrowKey + 72)).toNat < 2 ^ 64
  callerAccs : ∀ x ∈ [v L.targetEscrowKey, m, y, au], CallerAccount (t.serialize L c) x
  keysNodup : [accKey (t.serialize L c) (v L.targetEscrowKey),
    accKey (t.serialize L c) m, accKey (t.serialize L c) y, a].Nodup
  auSizeLe : (t.serialize L c).readU64 (au + 80) ≤ MAX_ACCOUNT_DATA_LEN
  privs : ∀ x ∈ [v L.targetEscrowKey, y],
    ∃ b, (t.serialize L c).callerSlotPrivileges (x + 72) = some (b, true)

abbrev sinkSbuf (z : SvmState) : Ptr := z.stackSp - 104

abbrev sinkBuf (z : SvmState) : Ptr := z.stackSp - 448

abbrev sinkLayout (z : SvmState) (esc m y au : AccountView) : CpiBufLayout :=
  metasFirstLayout (sinkBuf z)
    [(esc, 1, 0), (m, 0, 0), (y, 1, 0), (au, 0, 1)] [esc, m, y, au]
    (sinkSbuf z + 88) 1

/-- Marshalled stack buffers and metadata preserved by `settleNativeStage`. -/
structure SinkStagePost (z w : SvmState) (cfg esc m p y au : AccountView)
    (amt : UInt64) (dec bump : UInt8) : Prop where
  frame : CpiScratchFrame (sinkBuf z) z.stackSp z w
  cfgKept : CpiStaging.CfgKept z w
  ixHdr : IxHdrReady w (sinkBuf z) p.keyPtr (sinkBuf z + 40) 4 (sinkBuf z + 328) 10
  spec : CpiInvokeSpec z w (sinkLayout z esc m y au).call p ⟨sinkBuf z + 328, 10⟩
    (sinkLayout z esc m y au).entries (sinkLayout z esc m y au).views
  bytes : BytesReady w (sinkBuf z + 328) ([12] ++ u64ToLeBytes amt)
  decByte : w.mem (sinkBuf z + 328 + 9) = dec
  pdaBuf : SplTokenSpecs.Pda3BufAt w (sinkSbuf z + 32) TAG_REW_AUTH cfg.keyPtr bump

theorem sinkAccMem {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {cfg esc m p y au : AccountView} {z u : SvmState} {amt : UInt64} {dec bump : UInt8}
    (hz : BurnZone L c t z) (hw : SinkStagePost z u cfg esc m p y au amt dec bump)
    (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) :
    u.mem x = (t.serialize L c).mem x := by
  have hbig : z.stackSp.toNat ≤ x.toNat := Nat.le_trans hz.room.2 hx
  exact (hw.frame.outside x (Or.inr hbig)).trans (hz.accMem x hx)

theorem sinkInfosEq {cfg esc m p y au : AccountView} {z u : SvmState}
    {amt : UInt64} {dec bump : UInt8}
    (hw : SinkStagePost z u cfg esc m p y au amt dec bump) :
    ((sinkLayout z esc m y au).call.inv u).infos =
      [expectedCpiInfo z (sinkBuf z + 104) esc,
       expectedCpiInfo z (sinkBuf z + 104 + 56) m,
       expectedCpiInfo z (sinkBuf z + 104 + 56 + 56) y,
       expectedCpiInfo z (sinkBuf z + 104 + 56 + 56 + 56) au] := by
  have h := hw.spec.infos
  simp only [sinkLayout, metasFirstLayout, CpiBufLayout.call, expectedCpiInfosList] at h ⊢
  exact h

theorem sinkScratchBudget {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {z : SvmState} (hz : BurnZone L c t z) :
    CpiScratchBudget z 448 (sinkBuf z) :=
  ⟨hz.room.mono (by decide),
   UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) hz.room.1), rfl⟩

theorem sinkOpcodeAmtDec {cfg esc m p y au : AccountView} {z u : SvmState}
    {amt : UInt64} {dec bump : UInt8}
    (hw : SinkStagePost z u cfg esc m p y au amt dec bump) :
    let I := (sinkLayout z esc m y au).call.inv u
    10 ≤ I.dataLen ∧ u.mem I.dataPtr = 12 ∧
      memReadU64 u.mem (I.dataPtr + 1) = amt ∧ u.mem (I.dataPtr + 9) = dec := by
  intro I
  have hd : I.dataPtr = sinkBuf z + 328 := hw.spec.dataPtr
  have hl : I.dataLen = 10 := hw.spec.dataLen
  have hlen8 : (u64ToLeBytes amt).length = 8 := by simp [u64ToLeBytes]
  have h9 : memReadBytes u.mem (sinkBuf z + 328) 9 = [12] ++ u64ToLeBytes amt := by
    have h := hw.bytes.2
    rw [List.length_append, hlen8] at h
    exact h
  have h1 : u.mem (sinkBuf z + 328) = 12 := by
    have h := congrArg List.head? h9
    simp [memReadBytes] at h
    exact h
  have h8 : memReadBytes u.mem (sinkBuf z + 328 + 1) 8 = u64ToLeBytes amt := by
    have h := h9
    rw [show (9 : Nat) = 1 + 8 from rfl, memReadBytes] at h
    have hh := congrArg List.tail h
    simp [memReadBytes] at hh
    exact hh
  have ha : u.readU64 (sinkBuf z + 328 + 1) = amt :=
    u64ToLeBytes_injective
      ((memReadBytes_8_eq_u64ToLeBytes u.mem (sinkBuf z + 328 + 1)).symm.trans h8)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hl]
    exact Nat.le_refl 10
  · rw [hd]
    exact h1
  · rw [hd]
    exact ha
  · rw [hd]
    exact hw.decByte

theorem sinkReadU32_acc {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {cfg esc m p y au : AccountView} {z u : SvmState} {amt : UInt64} {dec bump : UInt8}
    (hz : BurnZone L c t z) (hw : SinkStagePost z u cfg esc m p y au amt dec bump)
    (q : Ptr) (hq : STACK_MEM_HI.toNat ≤ q.toNat) (hnw : q.toNat + 4 ≤ 2 ^ 64) :
    memReadU32 u.mem q = (t.serialize L c).readU32 q := by
  rw [memReadU32_eq_readU32]
  refine readU32_eq_of_mem_agree hnw ?_
  intro x hx
  exact sinkAccMem hz hw x (Nat.le_trans hq hx.1)

theorem sinkReadPubkey_acc {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {cfg esc m p y au : AccountView} {z u : SvmState} {amt : UInt64} {dec bump : UInt8}
    (hz : BurnZone L c t z) (hw : SinkStagePost z u cfg esc m p y au amt dec bump)
    (q : Ptr) (hq : STACK_MEM_HI.toNat ≤ q.toNat) (hnw : q.toNat + 32 ≤ 2 ^ 64) :
    readPubkey u q = readPubkey (t.serialize L c) q := by
  refine readPubkey_eq_of_mem_agree hnw ?_
  intro x hx
  exact sinkAccMem hz hw x (Nat.le_trans hq hx.1)

theorem sinkReadU64_acc {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {cfg esc m p y au : AccountView} {z u : SvmState} {amt : UInt64} {dec bump : UInt8}
    (hz : BurnZone L c t z) (hw : SinkStagePost z u cfg esc m p y au amt dec bump)
    (q : Ptr) (hq : STACK_MEM_HI.toNat ≤ q.toNat) (hnw : q.toNat + 8 ≤ 2 ^ 64) :
    memReadU64 u.mem q = (t.serialize L c).readU64 q := by
  rw [memReadU64_eq_readU64]
  refine readU64_eq_of_mem_agree hnw ?_
  intro x hx
  exact sinkAccMem hz hw x (Nat.le_trans hq hx.1)

end Percolator.Verify.TypedRewardSinkPre

#print axioms Percolator.Verify.TypedRewardSinkPre.sinkOpcodeAmtDec
#print axioms Percolator.Verify.TypedRewardSinkPre.sinkAccMem
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardSinkPre."
