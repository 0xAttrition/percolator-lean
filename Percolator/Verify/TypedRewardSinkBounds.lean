import Percolator.Verify.TypedRewardSinkFields

/-!
Invariant-derived token and lamport bounds (`debit`, `credit`, `nativeDebit`, `nativeCredit`),
initialization/decimal checks, and settlement footprint separation for native wSOL sink CPI.
-/
namespace Percolator.Verify.TypedRewardSinkBounds

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardAccountDbClosureFinal
open Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardClaimTail
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardBurnPre
open Percolator.Verify.TypedRewardSinkPre
open Percolator.Verify.TypedRewardSinkFields

theorem sink_esc_debit {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)).toNat ≤
      (memReadU64 u.mem ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 64)).toNat := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs := accDataSpan (acc := v L.targetEscrowKey) (off := 64) (w := 8)
    (by omega) (by svm_frame_arith)
  change _ ≤ (memReadU64 u.mem ((v L.targetEscrowKey).dataPtr + 64)).toNat
  have htot : ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)).toNat =
      (dbWord c e EpochOff.totalBids).toNat :=
    congrArg Epoch.totalBids (pre.reads.activeData e pre.active)
  have htarget : (t.serialize L c).readU64 ((v L.targetEscrowKey).dataPtr + 64) =
      dbWord c L.targetEscrowKey SPL_TOKEN_AMOUNT_OFF := pre.reads.target
  rw [sinkReadU64_acc hz hw _ hs.1 hs.2, htot, htarget]
  exact inv.accounting.targetBacking e pre.active

theorem sink_dst_credit {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let amt := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let src := sinkF0 z (v L.targetEscrowKey)
    let dst := sinkD0 z y
    (memReadU64 (memWriteU64 u.mem (src.dataPtr + 64)
      (memReadU64 u.mem (src.dataPtr + 64) - amt)) (dst.dataPtr + 64)).toNat +
      amt.toNat < 2 ^ 64 := by
  dsimp only
  have gw := sink_words (z := z) pre
  rw [memReadU64_writeU64_disjoint _ _ _ _ gw.sourceAmount gw.sinkAmount gw.amounts]
  have hdeb := sink_esc_debit inv pre hz hw
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hsE := accDataSpan (acc := v L.targetEscrowKey) (off := 64) (w := 8)
    (by omega) (by svm_frame_arith)
  have hsY := accDataSpan (acc := y) (off := 64) (w := 8) (by omega) (by
    have := pre.sinkNW
    svm_frame_arith)
  have hE : memReadU64 u.mem ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 64) =
      (t.serialize L c).readU64 ((v L.targetEscrowKey).dataPtr + 64) :=
    sinkReadU64_acc hz hw _ hsE.1 hsE.2
  have hY : memReadU64 u.mem ((sinkD0 z y).dataPtr + 64) =
      (t.serialize L c).readU64 (y.dataPtr + 64) :=
    sinkReadU64_acc hz hw _ hsY.1 hsY.2
  rw [hE] at hdeb
  rw [hY]
  have hroom := pre.sinkBalHeadroom
  omega

theorem sink_native_debit {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let amt := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let src := sinkF0 z (v L.targetEscrowKey)
    let dst := sinkD0 z y
    amt.toNat ≤ (memReadU64 (sinkTokenMem u.mem src dst amt) src.lamportsPtr).toNat := by
  dsimp only
  have gw := sink_words (z := z) pre
  unfold sinkTokenMem
  rw [memReadU64_writeU64_disjoint _ _ _ _ gw.sinkAmount gw.sourceLamports gw.sinkSource,
    memReadU64_writeU64_disjoint _ _ _ _ gw.sourceAmount gw.sourceLamports gw.sourceSource]
  have hdeb := sink_esc_debit inv pre hz hw
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hsE := accDataSpan (acc := v L.targetEscrowKey) (off := 64) (w := 8)
    (by omega) (by svm_frame_arith)
  have hsL := accSpanOfBounds (acc := v L.targetEscrowKey) (off := 72) (w := 8)
    (by omega) (by svm_frame_arith)
  have hE : memReadU64 u.mem ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 64) =
      (t.serialize L c).readU64 ((v L.targetEscrowKey).dataPtr + 64) :=
    sinkReadU64_acc hz hw _ hsE.1 hsE.2
  have hL : memReadU64 u.mem (sinkF0 z (v L.targetEscrowKey)).lamportsPtr =
      (t.serialize L c).readU64 (v L.targetEscrowKey + 72) :=
    sinkReadU64_acc hz hw _ hsL.1 hsL.2
  rw [hE] at hdeb
  rw [hL]
  exact Nat.le_trans hdeb pre.escNativeLamports

theorem sink_native_credit {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    let amt := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let src := sinkF0 z (v L.targetEscrowKey)
    let dst := sinkD0 z y
    (memReadU64 (sinkTokenMem u.mem src dst amt) dst.lamportsPtr).toNat + amt.toNat < 2 ^ 64 := by
  dsimp only
  have gw := sink_words (z := z) pre
  unfold sinkTokenMem
  rw [memReadU64_writeU64_disjoint _ _ _ _ gw.sinkAmount gw.sinkLamports gw.sinkSink,
    memReadU64_writeU64_disjoint _ _ _ _ gw.sourceAmount gw.sinkLamports gw.sourceSink]
  have hdeb := sink_esc_debit inv pre hz hw
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hsE := accDataSpan (acc := v L.targetEscrowKey) (off := 64) (w := 8)
    (by omega) (by svm_frame_arith)
  have hsYL := accSpanOfBounds (acc := y) (off := 72) (w := 8) (by omega) (by
    have := pre.sinkNW
    svm_frame_arith)
  have hE : memReadU64 u.mem ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 64) =
      (t.serialize L c).readU64 ((v L.targetEscrowKey).dataPtr + 64) :=
    sinkReadU64_acc hz hw _ hsE.1 hsE.2
  have hYL : memReadU64 u.mem (sinkD0 z y).lamportsPtr = (t.serialize L c).readU64 (y + 72) :=
    sinkReadU64_acc hz hw _ hsYL.1 hsYL.2
  rw [hE] at hdeb
  rw [hYL]
  have hnat := pre.escNativeLamports
  have hroom := pre.sinkLamHeadroom
  omega

theorem sink_inits {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    u.mem ((sinkM0 z m).dataPtr + 45) = 1 ∧
      u.mem ((sinkM0 z m).dataPtr + 44) =
        u.mem (((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).dataPtr + 9) ∧
      u.mem ((sinkF0 z (v L.targetEscrowKey)).dataPtr + 108) = 1 ∧
      u.mem ((sinkD0 z y).dataPtr + 108) = 1 ∧
      (sinkA0 z au).dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hYnw := pre.sinkNW
  have hm45 := accDataSpan (acc := m) (off := 45) (w := 1) (by omega) (by svm_frame_arith)
  have hm44 := accDataSpan (acc := m) (off := 44) (w := 1) (by omega) (by svm_frame_arith)
  have he108 := accDataSpan (acc := v L.targetEscrowKey) (off := 108) (w := 1)
    (by omega) (by svm_frame_arith)
  have hy108 := accDataSpan (acc := y) (off := 108) (w := 1) (by omega) (by svm_frame_arith)
  have hau := accSpanOfBounds (acc := au) (off := 80) (w := 8) (by omega) (by svm_frame_arith)
  obtain ⟨_, _, _, hdec⟩ := sinkOpcodeAmtDec hw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show u.mem (m.dataPtr + 45) = 1
    rw [sinkAccMem hz hw _ hm45.1]
    exact pre.mintInit
  · show u.mem (m.dataPtr + 44) = _
    rw [sinkAccMem hz hw _ hm44.1, hdec]
    exact pre.mintDecimals
  · show u.mem ((v L.targetEscrowKey).dataPtr + 108) = 1
    rw [sinkAccMem hz hw _ he108.1, pre.escInit, inv.custody.targetInitialized]
  · show u.mem (y.dataPtr + 108) = 1
    rw [sinkAccMem hz hw _ hy108.1]
    exact pre.sinkInit
  · change z.readU64 (au + 80) ≤ MAX_ACCOUNT_DATA_LEN
    rw [burnReadU64_z hz _ hau.1 hau.2]
    exact pre.auSizeLe

theorem sink_geometry {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView}
    (pre : SinkPre a e L c t v au m p y) :
    (∀ q ∈ settleNativeWords (v L.targetEscrowKey) y, q.toNat + 8 ≤ 2 ^ 64 ∧
      ∀ x, Sp q 8 x → ¬ WsettleAccounts (v L.cfgKey) (v e) x) ∧
    (∀ x, Sp (v L.cfgKey).dataPtr 400 x ∨ Sp (v e).dataPtr 112 x →
      ¬ WsettleNativeCpi (v L.targetEscrowKey) y x) := by
  have dp := settleDpFacts (v L.cfgKey) (v e) au (v L.targetEscrowKey) m p y pre.geo
  have dCfg := dp.dCfg
  have dEp := dp.dEp
  have dEsc := dp.dEsc
  have dSink := dp.dSink
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hYnw := pre.sinkNW
  have hE64 : ((v L.targetEscrowKey).dataPtr + 64).toNat = (v L.targetEscrowKey).toNat + 152 := by
    have : (64 : UInt64).toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega), dEsc, this]
  have hY64 : (y.dataPtr + 64).toNat = y.toNat + 152 := by
    have : (64 : UInt64).toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega), dSink, this]
  have hE72 : (v L.targetEscrowKey + 72).toNat = (v L.targetEscrowKey).toNat + 72 := by
    have : (72 : UInt64).toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have hY72 : (y + 72).toNat = y.toNat + 72 := by
    have : (72 : UInt64).toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  constructor
  · intro q hq
    simp only [settleNativeWords, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals refine ⟨by omega, fun x hx hacc => ?_⟩
    all_goals rcases hacc with hstk | hcfg | hep
    all_goals unfold Sp at *
    all_goals omega
  · intro x hce hnat
    rcases hnat with hstk | ⟨q, hq, hxq⟩
    · rcases hce with hcfg | hep
      all_goals unfold Sp at *
      all_goals omega
    · simp only [settleNativeWords, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      all_goals rcases hce with hcfg | hep
      all_goals unfold Sp at *
      all_goals omega

end Percolator.Verify.TypedRewardSinkBounds

#print axioms Percolator.Verify.TypedRewardSinkBounds.sink_esc_debit
#print axioms Percolator.Verify.TypedRewardSinkBounds.sink_native_debit
#print axioms Percolator.Verify.TypedRewardSinkBounds.sink_geometry
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardSinkBounds."
