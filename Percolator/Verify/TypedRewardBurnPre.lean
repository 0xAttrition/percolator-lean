import Percolator.Verify.TypedRewardAccountDbOpPres

/-!
Prerequisites, staging postcondition, and memory transport helpers for constructive SPL burn
settlement without any assumed `BurnSyscallStage` premise.
-/
namespace Percolator.Verify.TypedRewardBurnPre

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardAccountDbClosureFinal
open Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardAccountDbLiveness
  (SettlementCpiRuntimeInput settlementBurnMem completeRewardDbTrace_preserves_inv_iff)

/-- Pre-execution account, readback, and SPL-burn prerequisites on the serialized transaction. -/
structure BurnPre (a e : Pubkey) (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn)
    (v : Pubkey → AccountView) (au m p y : AccountView) : Prop where
  active : L.activeEpoch? = some e
  reads : RewardDbReadback L c v (t.serialize L c)
  geo : GeoS (v L.cfgKey) (v e) au (v L.targetEscrowKey) m p y
  cfgKey : accKey (t.serialize L c) (v L.cfgKey) = L.cfgKey
  auKey : accKey (t.serialize L c) au = a
  bumpEq : (t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump) =
    dbByte c L.cfgKey RewOff.pdaBump
  tokProg : accKey (t.serialize L c) p = splTokenProgId
  mintOwner : accOwner (t.serialize L c) m = splTokenProgId
  escOwner : accOwner (t.serialize L c) (v L.targetEscrowKey) = splTokenProgId
  escMint : readPubkey (t.serialize L c) (v L.targetEscrowKey).dataPtr =
    accKey (t.serialize L c) m
  escAuth : readPubkey (t.serialize L c) ((v L.targetEscrowKey).dataPtr + 32) =
    dbPubkey c L.targetEscrowKey 32
  escSize : (t.serialize L c).readU64 (v L.targetEscrowKey + 80) = 165
  mintSize : (t.serialize L c).readU64 (m + 80) = 82
  mintInit : (t.serialize L c).mem (m.dataPtr + 45) = 1
  escInit : (t.serialize L c).mem ((v L.targetEscrowKey).dataPtr + 108) =
    dbByte c L.targetEscrowKey 108
  escNonNative : (t.serialize L c).readU32 ((v L.targetEscrowKey).dataPtr + 109) = 0
  escDelegate : (t.serialize L c).readU32 ((v L.targetEscrowKey).dataPtr + 72) =
    byteArrayReadU32 (dbData c L.targetEscrowKey) 72
  supplyGe : (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids) ≤
    (t.serialize L c).readU64 (m.dataPtr + 36)
  callerAccs : ∀ x ∈ [v L.targetEscrowKey, m, au], CallerAccount (t.serialize L c) x
  keysNodup : [accKey (t.serialize L c) (v L.targetEscrowKey),
    accKey (t.serialize L c) m, a].Nodup
  auSizeLe : (t.serialize L c).readU64 (au + 80) ≤ MAX_ACCOUNT_DATA_LEN
  privs : ∀ x ∈ [v L.targetEscrowKey, m],
    ∃ b, (t.serialize L c).callerSlotPrivileges (x + 72) = some (b, true)

/-- Entry state of the burn stage inside `handleSettleEpoch`. -/
structure BurnZone (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn)
    (z : SvmState) : Prop where
  room : StackRoom z 457
  accMem : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = (t.serialize L c).mem x
  tailMeta : TailMeta (t.serialize L c) z

abbrev burnBuf (z : SvmState) : Ptr := z.stackSp - 344

abbrev burnLayout (z : SvmState) (esc m au : AccountView) : CpiBufLayout :=
  metasFirstLayout (burnBuf z) [(esc, 1, 0), (m, 1, 0), (au, 0, 1)] [esc, m, au]
    (burnBuf z + 272 + 56) 1

/-- Marshalled stack buffers and metadata preserved by `settleBurnStage`. -/
structure BurnStagePost (z w : SvmState) (cfg esc m p au : AccountView)
    (amt : UInt64) (bump : UInt8) : Prop where
  frame : CpiScratchFrame (burnBuf z) z.stackSp z w
  cfgKept : CpiStaging.CfgKept z w
  ixHdr : IxHdrReady w (burnBuf z) p.keyPtr (burnBuf z + 40) 3 (burnBuf z + 256) 9
  spec : CpiInvokeSpec z w (burnLayout z esc m au).call p ⟨burnBuf z + 256, 9⟩
    (burnLayout z esc m au).entries (burnLayout z esc m au).views
  bytes : BytesReady w (burnBuf z + 256) ([8] ++ u64ToLeBytes amt)
  pdaBuf : SplTokenSpecs.Pda3BufAt w (burnBuf z + 272) TAG_REW_AUTH cfg.keyPtr bump

theorem burnAccMem {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {cfg esc m p au : AccountView} {z u : SvmState} {amt : UInt64} {bump : UInt8}
    (hz : BurnZone L c t z) (hw : BurnStagePost z u cfg esc m p au amt bump)
    (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) :
    u.mem x = (t.serialize L c).mem x := by
  have hbig : z.stackSp.toNat ≤ x.toNat := Nat.le_trans hz.room.2 hx
  exact (hw.frame.outside x (Or.inr hbig)).trans (hz.accMem x hx)

theorem burnInfosEq {cfg esc m p au : AccountView} {z u : SvmState}
    {amt : UInt64} {bump : UInt8}
    (hw : BurnStagePost z u cfg esc m p au amt bump) :
    ((burnLayout z esc m au).call.inv u).infos =
      [expectedCpiInfo z (burnBuf z + 88) esc,
       expectedCpiInfo z (burnBuf z + 88 + 56) m,
       expectedCpiInfo z (burnBuf z + 88 + 56 + 56) au] := by
  have h := hw.spec.infos
  simp only [burnLayout, metasFirstLayout, CpiBufLayout.call, expectedCpiInfosList] at h ⊢
  exact h

theorem burnScratchBudget {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {z : SvmState} (hz : BurnZone L c t z) :
    CpiScratchBudget z 344 (burnBuf z) :=
  ⟨hz.room.mono (by decide),
   UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) hz.room.1), rfl⟩

theorem burnOpcodeAndAmt {cfg esc m p au : AccountView} {z u : SvmState}
    {amt : UInt64} {bump : UInt8}
    (_hz : StackRoom z 457) (hw : BurnStagePost z u cfg esc m p au amt bump) :
    let I := (burnLayout z esc m au).call.inv u
    9 ≤ I.dataLen ∧ u.mem I.dataPtr = 8 ∧ memReadU64 u.mem (I.dataPtr + 1) = amt := by
  intro I
  have hd : I.dataPtr = burnBuf z + 256 := hw.spec.dataPtr
  have hl : I.dataLen = 9 := hw.spec.dataLen
  have hlen8 : (u64ToLeBytes amt).length = 8 := by simp [u64ToLeBytes]
  have h9 : memReadBytes u.mem (burnBuf z + 256) 9 = [8] ++ u64ToLeBytes amt := by
    have h := hw.bytes.2
    rw [List.length_append, hlen8] at h
    exact h
  have h1 : u.mem (burnBuf z + 256) = 8 := by
    have h := congrArg List.head? h9
    simp [memReadBytes] at h
    exact h
  have h8 : memReadBytes u.mem (burnBuf z + 256 + 1) 8 = u64ToLeBytes amt := by
    have h := h9
    rw [show (9 : Nat) = 1 + 8 from rfl, memReadBytes] at h
    have hh := congrArg List.tail h
    simp [memReadBytes] at hh
    exact hh
  have ha : u.readU64 (burnBuf z + 256 + 1) = amt :=
    u64ToLeBytes_injective
      ((memReadBytes_8_eq_u64ToLeBytes u.mem (burnBuf z + 256 + 1)).symm.trans h8)
  refine ⟨?_, ?_, ?_⟩
  · rw [hl]
    exact Nat.le_refl 9
  · rw [hd]
    exact h1
  · rw [hd]
    exact ha

theorem burnReadU32_acc {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {cfg esc m p au : AccountView} {z u : SvmState} {amt : UInt64} {bump : UInt8}
    (hz : BurnZone L c t z) (hw : BurnStagePost z u cfg esc m p au amt bump)
    (q : Ptr) (hq : STACK_MEM_HI.toNat ≤ q.toNat) (hnw : q.toNat + 4 ≤ 2 ^ 64) :
    memReadU32 u.mem q = (t.serialize L c).readU32 q := by
  rw [memReadU32_eq_readU32]
  refine readU32_eq_of_mem_agree hnw ?_
  intro x hx
  exact burnAccMem hz hw x (Nat.le_trans hq hx.1)

theorem burnReadPubkey_acc {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {cfg esc m p au : AccountView} {z u : SvmState} {amt : UInt64} {bump : UInt8}
    (hz : BurnZone L c t z) (hw : BurnStagePost z u cfg esc m p au amt bump)
    (q : Ptr) (hq : STACK_MEM_HI.toNat ≤ q.toNat) (hnw : q.toNat + 32 ≤ 2 ^ 64) :
    readPubkey u q = readPubkey (t.serialize L c) q := by
  refine readPubkey_eq_of_mem_agree hnw ?_
  intro x hx
  exact burnAccMem hz hw x (Nat.le_trans hq hx.1)

theorem burnReadU64_acc {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {cfg esc m p au : AccountView} {z u : SvmState} {amt : UInt64} {bump : UInt8}
    (hz : BurnZone L c t z) (hw : BurnStagePost z u cfg esc m p au amt bump)
    (q : Ptr) (hq : STACK_MEM_HI.toNat ≤ q.toNat) (hnw : q.toNat + 8 ≤ 2 ^ 64) :
    memReadU64 u.mem q = (t.serialize L c).readU64 q := by
  rw [memReadU64_eq_readU64]
  refine readU64_eq_of_mem_agree hnw ?_
  intro x hx
  exact burnAccMem hz hw x (Nat.le_trans hq hx.1)

theorem burnReadU64_z {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {z : SvmState} (hz : BurnZone L c t z)
    (q : Ptr) (hq : STACK_MEM_HI.toNat ≤ q.toNat) (hnw : q.toNat + 8 ≤ 2 ^ 64) :
    z.readU64 q = (t.serialize L c).readU64 q := by
  refine readU64_eq_of_mem_agree hnw ?_
  intro x hx
  exact hz.accMem x (Nat.le_trans hq hx.1)

theorem accSpanOfBounds {acc : AccountView} {off : UInt64} {w : Nat}
    (hhi : STACK_MEM_HI.toNat ≤ acc.toNat) (hnw : acc.toNat + off.toNat + w < 2 ^ 64) :
    STACK_MEM_HI.toNat ≤ (acc + off).toNat ∧ (acc + off).toNat + w ≤ 2 ^ 64 := by
  have hadd : (acc + off).toNat = acc.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  omega

theorem accDataSpan {acc : AccountView} {off : UInt64} {w : Nat}
    (hhi : STACK_MEM_HI.toNat ≤ acc.toNat) (hnw : acc.toNat + 88 + off.toNat + w < 2 ^ 64) :
    STACK_MEM_HI.toNat ≤ (acc.dataPtr + off).toNat ∧ (acc.dataPtr + off).toNat + w ≤ 2 ^ 64 := by
  have h88 : (acc + 88).toNat = acc.toNat + 88 := by
    have : (88 : UInt64).toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have hadd : (acc.dataPtr + off).toNat = acc.toNat + 88 + off.toNat := by
    change ((acc + 88) + off).toNat = _
    rw [u64_add_toNat_noWrap (by omega), h88]
  omega

end Percolator.Verify.TypedRewardBurnPre

#print axioms Percolator.Verify.TypedRewardBurnPre.burnOpcodeAndAmt
#print axioms Percolator.Verify.TypedRewardBurnPre.burnAccMem
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardBurnPre."
