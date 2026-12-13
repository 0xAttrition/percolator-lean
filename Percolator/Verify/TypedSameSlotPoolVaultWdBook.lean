import Percolator.Verify.TypedSameSlotPoolVaultWdBookHelper

/-!
Bookkeeping stage (`initial → u`) for `PercolatorVault` Op 3 (`WithdrawVault`)
in Issue #138: proves the pre-CPI footprint, pool timing preservation, and
lockup/delay/receipt field readbacks on `u`.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultWdBook

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
open Percolator.Verify.TypedSameSlotPoolTypes Percolator.Verify.TypedSameSlotPoolVaultPres
open Percolator.Verify.TypedSameSlotPoolVaultDepCfg Percolator.Verify.TypedSameSlotPoolVaultWdHelper
open Percolator.Verify.TypedSameSlotPoolVaultWdSteps Percolator.Verify.TypedSameSlotPoolVaultWdPre
open Percolator.Verify.TypedSameSlotPoolVaultWdBookHelper

structure WdStaged (p : Pool) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler)
    (a : Percolator.Verify.TypedVaultWithdrawExists.Accs) (payout mk nm : UInt64)
    (u t : SvmState) (b : TxSlotBundle c metas signers ix p.program 11) : Prop where
  nd : ∀ i, b.nonDup i = true
  bindings : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
    a.mint, a.dexVault, a.tokProg, a.percProg] =
    [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
     b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10]
  frame : MemStackOr b.sPre u (withdrawFootprint b)
  handler : u.cpiHandler = hCpi
  unlinked : u.linkedCalleeProgs = []
  room : 1265 ≤ u.stackSp.toNat
  hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat
  fitCount : 11 + nm.toNat ≤ metas.length
  trailEq : 0 < nm → mk = b.slotPtr 11
  pflSize : (b.acct 5).data.size ≠ 165
  poolWr : TxCommitFrame.WritableSlot b 0
  recWr : TxCommitFrame.WritableSlot b 1
  poolOwn : (b.acct 0).owner = p.program
  recOwn : (b.acct 1).owner = p.program
  poolSz : (b.acct 0).data.size = PvOff.size.toNat
  recSz : (b.acct 1).data.size = PvRecOff.size.toNat
  ixLen : 9 ≤ ix.size
  oldMag : b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC
  oldVault : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0
  oldOwner : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.owner) = b.key 2
  lockOk : (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.lastDepositSlot)).toNat +
    (b.sPre.readU64 (b.dataPtr 0 + PvOff.lockupSlots)).toNat ≤ c.slot.toNat
  covered : byteArrayReadU64 ix 1 ≤ b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)
  delayOk : 0 < (b.sPre.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots)).toNat →
    byteArrayReadU64 ix 1 ≤ b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) ∧
    b.sPre.readU64 (b.dataPtr 1 + PvRecOff.withdrawUnlockSlot) ≤ c.slot
  closed : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) = byteArrayReadU64 ix 1 →
    u.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_CLOSED
  partialEff : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) ≠ byteArrayReadU64 ix 1 →
    (u.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat =
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat - (byteArrayReadU64 ix 1).toNat ∧
    (u.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat =
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat -
        (byteArrayReadU64 ix 1).toNat ∧
    u.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC ∧
    readPubkey u (b.dataPtr 1 + PvRecOff.vault) = b.key 0 ∧
    readPubkey u (b.dataPtr 1 + PvRecOff.owner) = b.key 2
  tim : timing p (commitTx c metas signers u) = timing p c
  cpiRun : Percolator.Verify.TypedVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t

theorem wd_bookkeeping {p : Pool} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState} (hk : p.kind = .vault)
    (bounds : AgaveTxBounds c metas signers ix) (inv : PoolLedger p c)
    (run : handleWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    ∃ a payout mk nm u b, WdStaged p c metas signers ix hCpi a payout mk nm u t b := by
  obtain ⟨a, entry, slot, clocked, hRecOwn, hClk, hNav⟩ := wd_entry_extra run
  obtain ⟨b, pb⟩ := wd_pre_bundle bounds entry hRecOwn
  obtain ⟨hsp0', hslot0', hhand0', hlink0'⟩ := stc_fields c metas signers ix p.program hCpi
  have hmem0' : (serializeTxWithCpi c metas signers ix p.program hCpi).mem = b.sPre.mem :=
    serializeTxWithCpi_mem c metas signers ix p.program hCpi
  generalize serializeTxWithCpi c metas signers ix p.program hCpi = initial at hClk hsp0' hslot0' hhand0' hlink0' hmem0'
  have hBind : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
       b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10] := by
    simp only [pb.ev, pb.er, pb.eo, pb.ed, pb.edx, pb.epfl, pb.eauth, pb.emt, pb.edv, pb.etp, pb.epr]
  have hRm0 : 10000 ≤ initial.stackSp.toNat := by
    rw [hsp0']
    decide
  have hHi0 : initial.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hsp0']
    exact Nat.le_refl _
  obtain ⟨hSlEq, hClkFr, hClkSt, hClkCfg⟩ := wd_clock_extra (by omega) hHi0 hClk
  obtain ⟨mk, cap, nm, qSt, vSt, aligned, hLockClk, hQFr, _, hNavFr, hSpotFr, hNavSt, hB1,
    hFitCnt, hCursor, hPflLen, hNavCfg, hQHi, hVHi⟩ :=
    wd_nav_extra pb.vspan (by rw [pb.cntNat]
                              exact b.hLen) (by rw [pb.cntNat]
                                                exact bounds.1)
      (by have := hClkSt.1
          omega) (Nat.le_trans hClkSt.2 hHi0) hNav
  obtain ⟨payout, booked, hB1Fr, hB1St, hCovAl, _, _, hDelAl, hB2, hB1Cfg⟩ :=
    wd_b1_extra pb.vspan pb.rspan pb.disjVR (by have := hNavSt.1
                                                have := hClkSt.1
                                                omega)
      (Nat.le_trans hNavSt.2 (Nat.le_trans hClkSt.2 hHi0)) hB1
  obtain ⟨u, hB2Fr, hB2St, hClosed, hPart, hB2Cfg, hCpiRun⟩ :=
    wd_b2_extra pb.rFull pb.oSpan pb.disjRO (by have := hB1St.1
                                                have := hNavSt.1
                                                have := hClkSt.1
                                                omega)
      (Nat.le_trans hB1St.2 (Nat.le_trans hNavSt.2 (Nat.le_trans hClkSt.2 hHi0))) hCovAl hB2
  have hF0 : MemStackOr b.sPre initial (withdrawFootprint b) := fun x _ => congrFun hmem0' x
  have hFW {s1 s2 : SvmState} (f : MemStackOr s1 s2 (fun _ => False)) :
      MemStackOr s1 s2 (withdrawFootprint b) := f.weaken (fun _ h => h.elim)
  have hQW : MemStackOr clocked qSt (withdrawFootprint b) := hQFr.weaken (fun _ hx => by
    rw [pb.ev] at hx
    exact wd_dirty_mem (i := 0) b pb.nd (by decide) (by rw [pb.poolSz]
                                                        decide) hx)
  have hNavW : MemStackOr qSt vSt (withdrawFootprint b) :=
    hFW (hNavFr.to_memStackOr (Nat.le_trans hQHi (Nat.le_trans hClkSt.2 hHi0)))
  have hSpotW : MemStackOr vSt aligned (withdrawFootprint b) :=
    hFW (hSpotFr.to_memStackOr (Nat.le_trans hVHi (Nat.le_trans hClkSt.2 hHi0)))
  have hB1W : MemStackOr aligned booked (withdrawFootprint b) := hB1Fr.weaken (fun _ hx => by
    rcases hx with h0 | h1
    · rw [pb.ev] at h0
      exact wd_dirty_mem (i := 0) b pb.nd (by decide) (by rw [pb.poolSz]
                                                          decide) h0
    · rw [pb.er] at h1
      exact wd_dirty_mem (i := 1) b pb.nd (by decide) (by rw [pb.recSz]
                                                          decide) h1)
  have hB2W : MemStackOr booked u (withdrawFootprint b) := hB2Fr.weaken (fun x hx => by
    rcases hx with h0 | h1 | h2
    · rw [pb.er] at h0
      have h0' : inSpan (b.dataPtr 1 + 0) PvRecOff.size x := by
        simpa only [UInt64.add_zero, TxSlotBundle.dataPtr, AccountView.dataPtr] using h0
      exact wd_dirty_mem (i := 1) b pb.nd (by decide) (by rw [pb.recSz]
                                                          decide) h0'
    · exact Or.inr (Or.inl (pb.er ▸ h1))
    · exact Or.inr (Or.inr (pb.eo ▸ h2)))
  have hPreAl : MemStackOr b.sPre aligned (withdrawFootprint b) :=
    hF0.trans_same ((hFW hClkFr).trans_same (hQW.trans_same (hNavW.trans_same hSpotW)))
  have hFrame : MemStackOr b.sPre u (withdrawFootprint b) :=
    hPreAl.trans_same (hB1W.trans_same hB2W)
  have hF0' : MemStackOr b.sPre initial (fun _ => False) := fun x _ => congrFun hmem0' x
  have hPreClk : MemStackOr b.sPre clocked (fun _ => False) := hF0'.trans_same hClkFr
  have hBurnAl : aligned.readU64 (entry.slice.ptr + 1) = byteArrayReadU64 ix 1 :=
    wd_burn_read (hCpi := hCpi) bounds pb.nd pb.ixEq pb.ixLen hPreAl
  obtain ⟨hRecAl, hRecBk⟩ := wd_rec_prefix_mem pb.vspan pb.rspan pb.disjVR hPreClk hQFr hNavFr
    (Nat.le_trans hQHi (Nat.le_trans hClkSt.2 hHi0)) hSpotFr
    (Nat.le_trans hVHi (Nat.le_trans hClkSt.2 hHi0)) hB1Fr
  have hVaultField (off : UInt64) (hf : off.toNat + 8 ≤ PvOff.size.toNat)
      (hd1 : off.toNat + 8 ≤ PvOff.totalShares.toNat ∨ PvOff.totalShares.toNat + 8 ≤ off.toNat)
      (hd2 : off.toNat + 8 ≤ PvOff.totalPendingShares.toNat) :=
    wd_vault_u64_pres (p0 := a.vault) (p1 := a.receipt) (p2 := a.owner)
      pb.vspan pb.rspan pb.rFull pb.oSpan pb.disjVR
      (by rw [pb.ev, pb.er]
          exact FrameAuto.slots_disjoint pb.sp0 pb.sp1F (by decide) (pb.nd 0) (pb.nd 1))
      (by rw [pb.ev, pb.eo]
          exact FrameAuto.slots_disjoint pb.sp0 pb.sp2H (by decide) (pb.nd 0) (pb.nd 2))
      hPreClk hQFr hNavFr (Nat.le_trans hQHi (Nat.le_trans hClkSt.2 hHi0))
      hSpotFr (Nat.le_trans hVHi (Nat.le_trans hClkSt.2 hHi0)) hB1Fr hB2Fr hf hd1 hd2
  have hLockPres := hVaultField PvOff.lockupSlots (by decide) (Or.inl (by decide)) (by decide)
  have hDelPres := hVaultField PvOff.withdrawDelaySlots (by decide) (Or.inr (by decide)) (by decide)
  have hLockU : u.readU64 (b.dataPtr 0 + PvOff.lockupSlots) =
      b.sPre.readU64 (b.dataPtr 0 + PvOff.lockupSlots) := by
    have h := hLockPres.2.2
    rw [pb.ev] at h
    exact h
  have hDelU : u.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots) =
      b.sPre.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots) := by
    have h := hDelPres.2.2
    rw [pb.ev] at h
    exact h
  have hTim : timing p (commitTx c metas signers u) = timing p c :=
    wd_timing_eq hk bounds inv pb.nd pb.poolWr pb.poolSz pb.recSz hFrame hLockU hDelU
  have hTrailEq : 0 < nm → mk = b.slotPtr 11 := by
    intro hpos
    obtain ⟨w, hwFr, hCur⟩ := hCursor hpos
    rw [pb.epr] at hCur
    exact wd_trail_eq (hCpi := hCpi) bounds pb.nd
      (hF0.trans_same ((hFW hClkFr).trans_same (hwFr.weaken (fun _ hx => by
        rw [pb.ev] at hx
        exact wd_dirty_mem (i := 0) b pb.nd (by decide) (by rw [pb.poolSz]
                                                            decide) hx)))) hCur
  have hPflSz : (b.acct 5).data.size ≠ 165 := by
    obtain ⟨w, hwFr, hSz⟩ := hPflLen
    rw [pb.epfl] at hSz
    exact wd_pfl_size pb.nd
      (hF0.trans_same ((hFW hClkFr).trans_same (hwFr.weaken (fun _ hx => by
        rw [pb.ev] at hx
        exact wd_dirty_mem (i := 0) b pb.nd (by decide) (by rw [pb.poolSz]
                                                            decide) hx)))) hSz
  have hCfgU : DepCfg initial u :=
    ⟨hB2Cfg.1.trans (hB1Cfg.1.trans (hNavCfg.1.trans hClkCfg.1)),
     hB2Cfg.2.trans (hB1Cfg.2.trans (hNavCfg.2.trans hClkCfg.2))⟩
  have hRecBkSp : SpanValid a.receipt.dataPtr PvRecOff.cumShareSlots := ⟨pb.rspan.1, by
    have := pb.rspan.2
    change a.receipt.dataPtr.toNat + 152 < 2 ^ 64 at this
    change a.receipt.dataPtr.toNat + 136 < 2 ^ 64
    omega⟩
  have hAlR (off : UInt64) (hf : off.toNat + 8 ≤ PvRecOff.size.toNat) :
      aligned.readU64 (a.receipt.dataPtr + off) = b.sPre.readU64 (a.receipt.dataPtr + off) :=
    (hRecAl.readU64 pb.rspan hf).symm
  refine ⟨a, payout, mk, nm, u, b, pb.nd, hBind, hFrame, hCfgU.1.trans hhand0',
    hCfgU.2.trans hlink0',
    by have := hB2St.1
       have := hB1St.1
       have := hNavSt.1
       have := hClkSt.1
       omega,
    Nat.le_trans hB2St.2 (Nat.le_trans hB1St.2 (Nat.le_trans hNavSt.2 (Nat.le_trans hClkSt.2 hHi0))),
    by rwa [pb.cntNat] at hFitCnt, hTrailEq, hPflSz, pb.poolWr, pb.recWr, pb.poolOwn, pb.recOwn,
    pb.poolSz, pb.recSz, pb.ixLen, pb.oldMag, pb.oldVault, pb.oldOwner, ?_, ?_, ?_, ?_, ?_,
    hTim, hCpiRun⟩
  · have hlk1 : clocked.readU64 (b.dataPtr 0 + PvOff.lockupSlots) =
        b.sPre.readU64 (b.dataPtr 0 + PvOff.lockupSlots) := by
      have h := hLockPres.1
      rw [pb.ev] at h
      exact h
    have hrl : clocked.readU64 (a.receipt.dataPtr + PvRecOff.lastDepositSlot) =
        b.sPre.readU64 (a.receipt.dataPtr + PvRecOff.lastDepositSlot) :=
      wd_u64_out hPreClk pb.rspan (by decide) (fun _ _ h => h)
    rw [hrl, pb.er, pb.ev] at hLockClk
    change (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.lastDepositSlot)).toNat +
      (clocked.readU64 (b.dataPtr 0 + PvOff.lockupSlots)).toNat ≤ slot.toNat at hLockClk
    rw [hlk1, hSlEq, hslot0'] at hLockClk
    exact hLockClk
  · rw [hBurnAl, hAlR PvRecOff.shares (by decide), pb.er] at hCovAl
    exact hCovAl
  · intro hpos
    have hdl1 : aligned.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots) =
        b.sPre.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots) := by
      have h := hDelPres.2.1
      rw [pb.ev] at h
      exact h
    rw [pb.ev, hBurnAl, hAlR PvRecOff.pendingWithdrawShares (by decide),
      hAlR PvRecOff.withdrawUnlockSlot (by decide), pb.er, hSlEq, hslot0'] at hDelAl
    change 0 < (aligned.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots)).toNat → _ at hDelAl
    rw [hdl1] at hDelAl
    exact hDelAl hpos
  · intro heq
    rw [hBurnAl, hAlR PvRecOff.shares (by decide), pb.er] at hClosed
    exact hClosed heq
  · intro hne
    rw [hBurnAl, hAlR PvRecOff.shares (by decide), pb.er] at hPart
    obtain ⟨hs, hp, hm, hv, ho⟩ := hPart hne
    rw [← pb.er] at hs hp hm hv ho
    rw [(hRecBk.readU64 hRecBkSp (off := PvRecOff.pendingWithdrawShares) (by decide)).symm] at hp
    rw [(hRecBk.readU32 hRecBkSp (off := PvRecOff.magic) (by decide)).symm] at hm
    rw [(hRecBk.readPubkey hRecBkSp (off := PvRecOff.vault) (by decide)).symm] at hv
    rw [(hRecBk.readPubkey hRecBkSp (off := PvRecOff.owner) (by decide)).symm] at ho
    rw [pb.er] at hs hp hm hv ho
    exact ⟨hs, hp, hm.trans pb.oldMag, hv.trans pb.oldVault, ho.trans pb.oldOwner⟩

end Percolator.Verify.TypedSameSlotPoolVaultWdBook

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultWdBook."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultWdBook.wd_bookkeeping
