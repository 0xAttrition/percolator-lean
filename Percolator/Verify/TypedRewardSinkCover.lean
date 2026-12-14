import Percolator.Verify.TypedRewardSinkLens

/-!
Writable-window coverage for all four words modified by the native wSOL sink CPI proposal
`settlementNativeSinkMem`: source/sink token balances and source/sink lamports.
-/
namespace Percolator.Verify.TypedRewardSinkCover

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardAccountDbClosureFinal Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardAccountDbLiveness (settlementNativeSinkMem)
open Percolator.Verify.TypedRewardBurnPre Percolator.Verify.TypedRewardSinkPre
open Percolator.Verify.TypedRewardSinkFields Percolator.Verify.TypedRewardSinkLens

theorem cpiMetaAllowsWrite_of_calleeWritable {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {idx : Nat} {info : CpiAccountInfo}
    (h : cpiCalleeIsWritable mem inv idx info = true) :
    cpiMetaAllowsWrite mem inv info = true := by
  unfold cpiCalleeIsWritable at h
  unfold cpiMetaAllowsWrite
  split at h
  · cases h
  · rename_i hguard
    simp only [hguard]
    cases hget : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? with
    | none =>
      rw [hget] at h
      cases h
    | some mt =>
      rw [hget] at h
      exact List.any_eq_true.mpr ⟨mt, List.mem_of_getElem? hget, h⟩

private theorem subLt (base off : Ptr) (k : Nat) (ho : off.toNat = k)
    (hk : k + 8 < 2 ^ 64) (hNo : base.toNat + k + 8 ≤ 2 ^ 64)
    {x : Ptr} (hx : inSpanNat (base + off) 8 x) :
    x - base < UInt64.ofNat (k + 8) := by
  have hadd : (base + off).toNat = base.toNat + k := by
    rw [u64_add_toNat_noWrap (by omega), ho]
  unfold inSpanNat at hx
  apply UInt64.lt_iff_toNat_lt.mpr
  rw [u64_sub_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk]
  omega

theorem sinkCovered {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : SinkPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : SinkStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p y au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.targetDecimals))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump)))
    (hW0 : cpiCalleeIsWritable u.mem ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u) 0
      (sinkF0 z (v L.targetEscrowKey)) = true)
    (hW2 : cpiCalleeIsWritable u.mem ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u) 2
      (sinkD0 z y) = true) :
    let F0 := sinkF0 z (v L.targetEscrowKey)
    let D0 := sinkD0 z y
    let N0 := (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)
    let P0 := settlementNativeSinkMem u.mem F0 D0 N0
    let I0 := (sinkLayout z (v L.targetEscrowKey) m y au).call.inv u
    ∀ q ∈ [F0.dataPtr + 64, D0.dataPtr + 64, F0.lamportsPtr, D0.lamportsPtr],
      ∀ x, inSpanNat q 8 x →
        ((I0.infos.filterMap (cpiWriteWindowOf u.mem P0 I0 · (cpiModeOf u I0))).any
          (·.contains x)) = true := by
  dsimp only
  have hInfos := sinkInfosEq hw
  have hSizes := sinkSizes inv pre hz hw
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hYnw := pre.sinkNW
  have hOwnF := sink_owner_eq pre hz hw (by omega) (by omega) pre.escOwner
  have hOwnD := sink_owner_eq pre hz hw (by omega) (by omega) pre.sinkOwner
  have hLenF : (sinkF0 z (v L.targetEscrowKey)).dataLen = 165 :=
    sink_len_eq pre hz (by omega) (by omega) pre.escSize
  have hLenD : (sinkD0 z y).dataLen = 165 :=
    sink_len_eq pre hz (by omega) (by omega) pre.sinkSize
  have hMemF : sinkF0 z (v L.targetEscrowKey) ∈
      ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).infos := by
    rw [hInfos]
    simp
  have hMemD : sinkD0 z y ∈
      ((sinkLayout z (v L.targetEscrowKey) m y au).call.inv u).infos := by
    rw [hInfos]
    simp
  have hPF := (hSizes _ hMemF).1
  have hPD := (hSizes _ hMemD).1
  let I0 := (sinkLayout z (v L.targetEscrowKey) m y au).call.inv u
  let P0 := settlementNativeSinkMem u.mem (sinkF0 z (v L.targetEscrowKey)) (sinkD0 z y)
    ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
  have coverOne (info : CpiAccountInfo) (hMem : info ∈ I0.infos)
      (hAl : cpiMetaAllowsWrite u.mem I0 info = true)
      (hOwn : memEq32 u.mem info.ownerPtr I0.progKeyPtr = true)
      (hLen : info.dataLen = 165)
      (hProp : memReadU64 P0 (info.infoPtr + 16) = info.dataLen)
      (x : Ptr) (hHit : x - info.lamportsPtr < 8 ∨ x - info.dataPtr < 165) :
      ((I0.infos.filterMap (cpiWriteWindowOf u.mem P0 I0 · (cpiModeOf u I0))).any
        (·.contains x)) = true := by
    apply List.any_eq_true.mpr
    let w : CpiWriteWindow :=
      { lamportsPtr := info.lamportsPtr
        lamportsAllowed := true
        ownerPtr := info.ownerPtr
        infoPtr := info.infoPtr
        dataPtr := info.dataPtr
        maxLen := 165
        isOwned := true }
    have hwSome : cpiWriteWindowOf u.mem P0 I0 info (cpiModeOf u I0) = some w := by
      unfold cpiWriteWindowOf
      simp only [w, hAl, hOwn, hProp, hLen, Bool.not_true, Bool.false_eq_true, Bool.or_true,
        Bool.true_or, ↓reduceIte]
      have h165 : cpiWritebackDataLen 165 165 = 165 := by decide
      rw [h165]
    have hCont : w.contains x = true := by
      unfold CpiWriteWindow.contains
      dsimp only [w]
      rcases hHit with hL | hD
      · simp [decide_eq_true hL]
      · simp [decide_eq_true hD]
    exact ⟨w, List.mem_filterMap.mpr ⟨info, hMem, hwSome⟩, hCont⟩
  have hE88 : (v L.targetEscrowKey + 88).toNat = (v L.targetEscrowKey).toNat + 88 := by
    have : (88 : UInt64).toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have hY88 : (y + 88).toNat = y.toNat + 88 := by
    have : (88 : UInt64).toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have hE72 : (v L.targetEscrowKey + 72).toNat = (v L.targetEscrowKey).toNat + 72 := by
    have : (72 : UInt64).toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have hY72 : (y + 72).toNat = y.toNat + 72 := by
    have : (72 : UInt64).toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  intro q hq x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · refine coverOne _ hMemF (cpiMetaAllowsWrite_of_calleeWritable hW0) hOwnF hLenF hPF x (Or.inr ?_)
    have h1 := subLt (sinkF0 z (v L.targetEscrowKey)).dataPtr 64 64 rfl (by decide) (by
      change (v L.targetEscrowKey + 88).toNat + 64 + 8 ≤ 2 ^ 64
      omega) hx
    exact UInt64.lt_trans h1 (by decide)
  · refine coverOne _ hMemD (cpiMetaAllowsWrite_of_calleeWritable hW2) hOwnD hLenD hPD x (Or.inr ?_)
    have h1 := subLt (sinkD0 z y).dataPtr 64 64 rfl (by decide) (by
      change (y + 88).toNat + 64 + 8 ≤ 2 ^ 64
      omega) hx
    exact UInt64.lt_trans h1 (by decide)
  · refine coverOne _ hMemF (cpiMetaAllowsWrite_of_calleeWritable hW0) hOwnF hLenF hPF x (Or.inl ?_)
    exact subLt (sinkF0 z (v L.targetEscrowKey)).lamportsPtr 0 0 rfl (by decide) (by
      change (v L.targetEscrowKey + 72).toNat + 0 + 8 ≤ 2 ^ 64
      omega) (by simpa only [UInt64.add_zero] using hx)
  · refine coverOne _ hMemD (cpiMetaAllowsWrite_of_calleeWritable hW2) hOwnD hLenD hPD x (Or.inl ?_)
    exact subLt (sinkD0 z y).lamportsPtr 0 0 rfl (by decide) (by
      change (y + 72).toNat + 0 + 8 ≤ 2 ^ 64
      omega) (by simpa only [UInt64.add_zero] using hx)

end Percolator.Verify.TypedRewardSinkCover

#print axioms Percolator.Verify.TypedRewardSinkCover.sinkCovered
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardSinkCover."
