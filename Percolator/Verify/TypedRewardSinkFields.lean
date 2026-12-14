import Percolator.Verify.TypedRewardSinkPre

/-!
Per-field native wSOL sink CPI input checks and word geometry transported from
`CompleteRewardDbInv`, `SinkPre`, and `SinkStagePost`.
-/
namespace Percolator.Verify.TypedRewardSinkFields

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
open Percolator.Verify.TypedRewardSinkPre

abbrev sinkF0 (z : SvmState) (esc : AccountView) : CpiAccountInfo :=
  expectedCpiInfo z (sinkBuf z + 104) esc

abbrev sinkM0 (z : SvmState) (m : AccountView) : CpiAccountInfo :=
  expectedCpiInfo z (sinkBuf z + 104 + 56) m

abbrev sinkD0 (z : SvmState) (y : AccountView) : CpiAccountInfo :=
  expectedCpiInfo z (sinkBuf z + 104 + 56 + 56) y

abbrev sinkA0 (z : SvmState) (au : AccountView) : CpiAccountInfo :=
  expectedCpiInfo z (sinkBuf z + 104 + 56 + 56 + 56) au

theorem sink_progId {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (pre : SinkPre a e L c t v au m p y) (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    isSplTokenV1Inv u.mem ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u) := by
  have hpki : ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).progKeyPtr = p + 8 :=
    hw.spec.programPtr
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hsp := accSpanOfBounds (acc := p) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  have h4 : readPubkey u (p + 8) = splTokenProgId :=
    (sinkReadPubkey_acc hz hw (p + 8) hsp.1 hsp.2).trans pre.tokProg
  apply (isSplTokenV1Inv_iff_readPubkey u _).mpr
  rw [hpki]
  exact h4

theorem sink_owner_eq {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y acc : AccountView} {z u : SvmState}
    (pre : SinkPre a e L c t v au m p y) (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump)))
    (hhi : STACK_MEM_HI.toNat ≤ acc.toNat) (hnw : acc.toNat + 72 < 2 ^ 64)
    (hown : accOwner (t.serialize L c) acc = splTokenProgId) :
    memEq32 u.mem (acc + 40)
      ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).progKeyPtr = true := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hsp1 := accSpanOfBounds (acc := acc) (off := 40) (w := 32) hhi (by svm_frame_arith)
  have hsp2 := accSpanOfBounds (acc := p) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  have h1 := sinkReadPubkey_acc hz hw (acc + 40) hsp1.1 hsp1.2
  have h2 := sinkReadPubkey_acc hz hw (p + 8) hsp2.1 hsp2.2
  have h5 : readPubkey u (acc + 40) = readPubkey u (p + 8) :=
    h1.trans (hown.trans (pre.tokProg.symm.trans h2.symm))
  rw [hw.spec.programPtr]
  exact (memEq32_iff_readPubkey u _ _).mpr h5

theorem sink_len_eq {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y acc : AccountView} {z : SvmState} {len : UInt64}
    (_pre : SinkPre a e L c t v au m p y) (hz : BurnZone L c t z)
    (hhi : STACK_MEM_HI.toNat ≤ acc.toNat) (hnw : acc.toNat + 88 < 2 ^ 64)
    (hlen : (t.serialize L c).readU64 (acc + 80) = len) :
    z.readU64 (acc + 80) = len := by
  have hs := accSpanOfBounds (acc := acc) (off := 80) (w := 8) hhi (by svm_frame_arith)
  rw [burnReadU64_z hz (acc + 80) hs.1 hs.2]
  exact hlen

theorem sink_esc_mint {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (pre : SinkPre a e L c t v au m p y) (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    memEq32 u.mem (sinkF0 z (v L.targetEscrowKey)).dataPtr (sinkM0 z m).keyPtr = true := by
  change memEq32 u.mem (v L.targetEscrowKey).dataPtr m.keyPtr = true
  rw [memEq32_iff_readPubkey]
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs1 := accDataSpan (acc := v L.targetEscrowKey) (off := 0) (w := 32)
    (by omega) (by svm_frame_arith)
  rw [UInt64.add_zero] at hs1
  have hs2 := accSpanOfBounds (acc := m) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  rw [show m.keyPtr = m + 8 from rfl,
    sinkReadPubkey_acc hz hw _ hs1.1 hs1.2, sinkReadPubkey_acc hz hw _ hs2.1 hs2.2]
  exact pre.escMint

theorem sink_dst_mint {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (pre : SinkPre a e L c t v au m p y) (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    memEq32 u.mem (sinkF0 z (v L.targetEscrowKey)).dataPtr (sinkD0 z y).dataPtr = true := by
  change memEq32 u.mem (v L.targetEscrowKey).dataPtr y.dataPtr = true
  rw [memEq32_iff_readPubkey]
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs1 := accDataSpan (acc := v L.targetEscrowKey) (off := 0) (w := 32)
    (by omega) (by svm_frame_arith)
  rw [UInt64.add_zero] at hs1
  have hs2 := accDataSpan (acc := y) (off := 0) (w := 32)
    (by omega) (by
      have := pre.sinkNW
      svm_frame_arith)
  rw [UInt64.add_zero] at hs2
  rw [sinkReadPubkey_acc hz hw _ hs1.1 hs1.2, sinkReadPubkey_acc hz hw _ hs2.1 hs2.2]
  exact pre.escMint.trans pre.sinkMint.symm

theorem sink_esc_auth {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    memEq32 u.mem ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 32) (sinkA0 z au).keyPtr = true := by
  change memEq32 u.mem ((v L.targetEscrowKey).dataPtr + 32) au.keyPtr = true
  rw [memEq32_iff_readPubkey]
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs1 := accDataSpan (acc := v L.targetEscrowKey) (off := 32) (w := 32)
    (by omega) (by svm_frame_arith)
  have hs2 := accSpanOfBounds (acc := au) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  rw [show au.keyPtr = au + 8 from rfl, sinkReadPubkey_acc hz hw _ hs1.1 hs1.2,
    sinkReadPubkey_acc hz hw _ hs2.1 hs2.2, pre.escAuth, inv.custody.targetAuthority]
  exact pre.auKey.symm

theorem sink_noDelegate {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    (memReadU32 u.mem ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 72) == 1 &&
      memEq32 u.mem ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 76)
        (sinkA0 z au).keyPtr) = false := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs := accDataSpan (acc := v L.targetEscrowKey) (off := 72) (w := 4)
    (by omega) (by svm_frame_arith)
  have hread := sinkReadU32_acc hz hw ((v L.targetEscrowKey).dataPtr + 72) hs.1 hs.2
  change (memReadU32 u.mem ((v L.targetEscrowKey).dataPtr + 72) == 1 && _) = false
  rw [hread, pre.escDelegate, inv.custody.targetDelegate]
  rfl

theorem sink_native_match {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (pre : SinkPre a e L c t v au m p y) (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump)))
    (native : (t.serialize L c).readU32 ((v L.targetEscrowKey).dataPtr + 109) ≠ 0) :
    (memReadU32 u.mem ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 109) != 0) =
      (memReadU32 u.mem ((sinkD0 z y).dataPtr + 109) != 0) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs1 := accDataSpan (acc := v L.targetEscrowKey) (off := 109) (w := 4)
    (by omega) (by svm_frame_arith)
  have hs2 := accDataSpan (acc := y) (off := 109) (w := 4)
    (by omega) (by
      have := pre.sinkNW
      svm_frame_arith)
  change (memReadU32 u.mem ((v L.targetEscrowKey).dataPtr + 109) != 0) =
    (memReadU32 u.mem (y.dataPtr + 109) != 0)
  rw [sinkReadU32_acc hz hw _ hs1.1 hs1.2, sinkReadU32_acc hz hw _ hs2.1 hs2.2,
    bne_iff_ne.mpr native, bne_iff_ne.mpr pre.sinkNative]

theorem sink_distinct {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (pre : SinkPre a e L c t v au m p y) (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    memEq32 u.mem (sinkF0 z (v L.targetEscrowKey)).keyPtr (sinkD0 z y).keyPtr = false := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs1 := accSpanOfBounds (acc := v L.targetEscrowKey) (off := 8) (w := 32)
    (by omega) (by svm_frame_arith)
  have hs2 := accSpanOfBounds (acc := y) (off := 8) (w := 32)
    (by omega) (by
      have := pre.sinkNW
      svm_frame_arith)
  have hnd := pre.keysNodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  apply Bool.eq_false_iff.mpr
  intro heq
  have eq := (memEq32_iff_readPubkey u _ _).mp heq
  have hk1 : readPubkey u (v L.targetEscrowKey).keyPtr =
      accKey (t.serialize L c) (v L.targetEscrowKey) := sinkReadPubkey_acc hz hw _ hs1.1 hs1.2
  have hk2 : readPubkey u y.keyPtr = accKey (t.serialize L c) y :=
    sinkReadPubkey_acc hz hw _ hs2.1 hs2.2
  exact hnd.1.2.1 (hk1.symm.trans (eq.trans hk2))

theorem sink_words {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z : SvmState}
    (pre : SinkPre a e L c t v au m p y) :
    NativeSinkWordGeometry (sinkF0 z (v L.targetEscrowKey)) (sinkD0 z y) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hYnw := pre.sinkNW
  have hE88 : (v L.targetEscrowKey + 88).toNat = (v L.targetEscrowKey).toNat + 88 := by
    have : (88 : UInt64).toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have hE64 : ((v L.targetEscrowKey).dataPtr + 64).toNat = (v L.targetEscrowKey).toNat + 152 := by
    change ((v L.targetEscrowKey + 88) + 64).toNat = _
    have : (64 : UInt64).toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega), hE88, this]
  have hY88 : (y + 88).toNat = y.toNat + 88 := by
    have : (88 : UInt64).toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have hY64 : (y.dataPtr + 64).toNat = y.toNat + 152 := by
    change ((y + 88) + 64).toNat = _
    have : (64 : UInt64).toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega), hY88, this]
  have hE72 : (v L.targetEscrowKey + 72).toNat = (v L.targetEscrowKey).toNat + 72 := by
    have : (72 : UInt64).toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have hY72 : (y + 72).toNat = y.toNat + 72 := by
    have : (72 : UInt64).toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [sinkF0, expectedCpiInfo]
    omega
  · dsimp only [sinkD0, expectedCpiInfo]
    omega
  · dsimp only [sinkF0, expectedCpiInfo, ABI.accLamportsOffset]
    omega
  · dsimp only [sinkD0, expectedCpiInfo, ABI.accLamportsOffset]
    omega
  · dsimp only [sinkF0, sinkD0, expectedCpiInfo, spansDisjoint]
    omega
  · dsimp only [sinkF0, expectedCpiInfo, ABI.accLamportsOffset, spansDisjoint]
    omega
  · dsimp only [sinkF0, sinkD0, expectedCpiInfo, ABI.accLamportsOffset, spansDisjoint]
    omega
  · dsimp only [sinkF0, sinkD0, expectedCpiInfo, ABI.accLamportsOffset, spansDisjoint]
    omega
  · dsimp only [sinkD0, expectedCpiInfo, ABI.accLamportsOffset, spansDisjoint]
    omega
  · dsimp only [sinkF0, sinkD0, expectedCpiInfo, ABI.accLamportsOffset, spansDisjoint]
    omega

end Percolator.Verify.TypedRewardSinkFields

#print axioms Percolator.Verify.TypedRewardSinkFields.sink_progId
#print axioms Percolator.Verify.TypedRewardSinkFields.sink_esc_auth
#print axioms Percolator.Verify.TypedRewardSinkFields.sink_words
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardSinkFields."
