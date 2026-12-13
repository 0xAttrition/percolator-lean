import Percolator.Verify.TypedRewardBurnPre

/-!
Per-field SPL burn CPI input checks transported from `CompleteRewardDbInv`, `BurnPre`, and
`BurnStagePost`.
-/
namespace Percolator.Verify.TypedRewardBurnFields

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

theorem burn_progId {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (_inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    isSplTokenV1Inv u.mem ((burnLayout z (v L.targetEscrowKey) m au).call.inv u) := by
  have hpki : ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).progKeyPtr = p + 8 :=
    hw.spec.programPtr
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hsp := accSpanOfBounds (acc := p) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  have h1 := burnReadPubkey_acc hz hw (p + 8) hsp.1 hsp.2
  have h4 : readPubkey u (p + 8) = splTokenProgId := h1.trans pre.tokProg
  apply (isSplTokenV1Inv_iff_readPubkey u _).mpr
  rw [hpki]
  exact h4

theorem burn_esc_owner {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (_inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    memEq32 u.mem (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).ownerPtr
      ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).progKeyPtr = true := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hsp1 := accSpanOfBounds (acc := v L.targetEscrowKey) (off := 40) (w := 32)
    (by omega) (by svm_frame_arith)
  have hsp2 := accSpanOfBounds (acc := p) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  have h1 := burnReadPubkey_acc hz hw (v L.targetEscrowKey + 40) hsp1.1 hsp1.2
  have h4 := burnReadPubkey_acc hz hw (p + 8) hsp2.1 hsp2.2
  have h5 : readPubkey u (v L.targetEscrowKey + 40) = readPubkey u (p + 8) :=
    h1.trans (pre.escOwner.trans (pre.tokProg.symm.trans h4.symm))
  rw [show (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).ownerPtr =
    v L.targetEscrowKey + 40 from rfl, hw.spec.programPtr]
  exact (memEq32_iff_readPubkey u _ _).mpr h5

theorem burn_mint_owner {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (_inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    memEq32 u.mem (expectedCpiInfo z (burnBuf z + 88 + 56) m).ownerPtr
      ((burnLayout z (v L.targetEscrowKey) m au).call.inv u).progKeyPtr = true := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hsp1 := accSpanOfBounds (acc := m) (off := 40) (w := 32) (by omega) (by svm_frame_arith)
  have hsp2 := accSpanOfBounds (acc := p) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  have h1 := burnReadPubkey_acc hz hw (m + 40) hsp1.1 hsp1.2
  have h2 := burnReadPubkey_acc hz hw (p + 8) hsp2.1 hsp2.2
  have h5 : readPubkey u (m + 40) = readPubkey u (p + 8) :=
    h1.trans (pre.mintOwner.trans (pre.tokProg.symm.trans h2.symm))
  rw [show (expectedCpiInfo z (burnBuf z + 88 + 56) m).ownerPtr = m + 40 from rfl,
    hw.spec.programPtr]
  exact (memEq32_iff_readPubkey u _ _).mpr h5

theorem burn_esc_len {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (_inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (_hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).dataLen = 165 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hspan := accSpanOfBounds (acc := v L.targetEscrowKey) (off := 80) (w := 8)
    (by omega) (by svm_frame_arith)
  change z.readU64 (v L.targetEscrowKey + 80) = 165
  rw [burnReadU64_z hz _ hspan.1 hspan.2]
  exact pre.escSize

theorem burn_mint_len {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (_inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (_hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    (expectedCpiInfo z (burnBuf z + 88 + 56) m).dataLen = 82 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hspan := accSpanOfBounds (acc := m) (off := 80) (w := 8) (by omega) (by svm_frame_arith)
  change z.readU64 (m + 80) = 82
  rw [burnReadU64_z hz (m + 80) hspan.1 hspan.2]
  exact pre.mintSize

theorem burn_esc_mint {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (_inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    memEq32 u.mem (expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).dataPtr
      (expectedCpiInfo z (burnBuf z + 88 + 56) m).keyPtr = true := by
  change memEq32 u.mem (v L.targetEscrowKey).dataPtr m.keyPtr = true
  rw [memEq32_iff_readPubkey]
  obtain ⟨o0, o1, o2, o3, o4, o5, hhi, hnws⟩ := pre.geo
  have hs1 := accDataSpan (acc := v L.targetEscrowKey) (off := 0) (w := 32)
    (by omega) (by svm_frame_arith)
  rw [UInt64.add_zero] at hs1
  have hs2 := accSpanOfBounds (acc := m) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  rw [show m.keyPtr = m + 8 from rfl,
    burnReadPubkey_acc hz hw _ hs1.1 hs1.2, burnReadPubkey_acc hz hw _ hs2.1 hs2.2]
  exact pre.escMint

theorem burn_esc_auth {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    memEq32 u.mem ((expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).dataPtr + 32)
      (expectedCpiInfo z (burnBuf z + 88 + 56 + 56) au).keyPtr = true := by
  change memEq32 u.mem ((v L.targetEscrowKey).dataPtr + 32) au.keyPtr = true
  rw [memEq32_iff_readPubkey]
  obtain ⟨o0, o1, o2, o3, o4, o5, hcfg, hnws⟩ := pre.geo
  have hs1 := accDataSpan (acc := v L.targetEscrowKey) (off := 32) (w := 32)
    (by omega) (by svm_frame_arith)
  have hs2 := accSpanOfBounds (acc := au) (off := 8) (w := 32) (by omega) (by svm_frame_arith)
  rw [show au.keyPtr = au + 8 from rfl, burnReadPubkey_acc hz hw _ hs1.1 hs1.2,
    burnReadPubkey_acc hz hw _ hs2.1 hs2.2, pre.escAuth, inv.custody.targetAuthority]
  exact pre.auKey.symm

theorem burn_esc_init {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    u.mem ((expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).dataPtr + 108) = 1 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs := accDataSpan (acc := v L.targetEscrowKey) (off := 108) (w := 1)
    (by omega) (by svm_frame_arith)
  show u.mem ((v L.targetEscrowKey).dataPtr + 108) = 1
  rw [burnAccMem hz hw _ hs.1, pre.escInit, inv.custody.targetInitialized]

theorem burn_esc_nonNative {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (_inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    memReadU32 u.mem
      ((expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).dataPtr + 109) = 0 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs := accDataSpan (acc := v L.targetEscrowKey) (off := 109) (w := 4)
    (by omega) (by svm_frame_arith)
  change memReadU32 u.mem ((v L.targetEscrowKey).dataPtr + 109) = 0
  rw [burnReadU32_acc hz hw _ hs.1 hs.2]
  exact pre.escNonNative

theorem burn_noDelegate {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    (memReadU32 u.mem
      ((expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).dataPtr + 72) == 1 &&
      memEq32 u.mem
        ((expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).dataPtr + 76)
        (expectedCpiInfo z (burnBuf z + 88 + 56 + 56) au).keyPtr) = false := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs := accDataSpan (acc := v L.targetEscrowKey) (off := 72) (w := 4)
    (by omega) (by svm_frame_arith)
  have hread := burnReadU32_acc hz hw ((v L.targetEscrowKey).dataPtr + 72) hs.1 hs.2
  change (memReadU32 u.mem ((v L.targetEscrowKey).dataPtr + 72) == 1 && _) = false
  rw [hread, pre.escDelegate, inv.custody.targetDelegate]
  rfl

theorem burn_esc_balanceGe {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids) ≤
      memReadU64 u.mem
        ((expectedCpiInfo z (burnBuf z + 88) (v L.targetEscrowKey)).dataPtr + 64) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hcfg, hnws⟩ := pre.geo
  have hs := accDataSpan (acc := v L.targetEscrowKey) (off := 64) (w := 8)
    (by omega) (by svm_frame_arith)
  change (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids) ≤
    memReadU64 u.mem ((v L.targetEscrowKey).dataPtr + 64)
  have htot : ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids)).toNat =
      (dbWord c e EpochOff.totalBids).toNat :=
    congrArg Epoch.totalBids (pre.reads.activeData e pre.active)
  have htarget : (t.serialize L c).readU64 ((v L.targetEscrowKey).dataPtr + 64) =
      dbWord c L.targetEscrowKey SPL_TOKEN_AMOUNT_OFF := pre.reads.target
  rw [burnReadU64_acc hz hw _ hs.1 hs.2, UInt64.le_iff_toNat_le, htot, htarget]
  exact inv.accounting.targetBacking e pre.active

theorem burn_mint_init {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (_inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    u.mem ((expectedCpiInfo z (burnBuf z + 88 + 56) m).dataPtr + 45) = 1 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs := accDataSpan (acc := m) (off := 45) (w := 1) (by omega) (by svm_frame_arith)
  show u.mem (m.dataPtr + 45) = 1
  rw [burnAccMem hz hw (m.dataPtr + 45) hs.1]
  exact pre.mintInit

theorem burn_mint_supplyGe {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (_inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    (t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids) ≤
      memReadU64 u.mem ((expectedCpiInfo z (burnBuf z + 88 + 56) m).dataPtr + 36) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs := accDataSpan (acc := m) (off := 36) (w := 8) (by omega) (by svm_frame_arith)
  change _ ≤ memReadU64 u.mem (m.dataPtr + 36)
  rw [burnReadU64_acc hz hw (m.dataPtr + 36) hs.1 hs.2]
  exact pre.supplyGe

theorem burn_au_len_le {a e : Pubkey} {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView} {z u : SvmState}
    (_inv : CompleteRewardDbInv a L c) (pre : BurnPre a e L c t v au m p y)
    (hz : BurnZone L c t z)
    (_hw : BurnStagePost z u (v L.cfgKey) (v L.targetEscrowKey) m p au
      ((t.serialize L c).readU64 ((v e).dataPtr + EpochOff.totalBids))
      ((t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.pdaBump))) :
    (expectedCpiInfo z (burnBuf z + 88 + 56 + 56) au).dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := pre.geo
  have hs := accSpanOfBounds (acc := au) (off := 80) (w := 8) (by omega) (by svm_frame_arith)
  change z.readU64 (au + 80) ≤ MAX_ACCOUNT_DATA_LEN
  rw [burnReadU64_z hz (au + 80) hs.1 hs.2]
  exact pre.auSizeLe

end Percolator.Verify.TypedRewardBurnFields

#print axioms Percolator.Verify.TypedRewardBurnFields.burn_progId
#print axioms Percolator.Verify.TypedRewardBurnFields.burn_esc_balanceGe
#print axioms Percolator.Verify.TypedRewardBurnFields.burn_esc_auth
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardBurnFields."
