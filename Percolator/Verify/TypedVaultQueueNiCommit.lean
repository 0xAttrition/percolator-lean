import Percolator.Verify.TypedVaultQueueNiDepositCommit
import Percolator.Verify.TypedVaultQueueNiWithdraw
import LeanSVM.Verify.Hygiene

/-!
# Commit-Level Op 3 (`WithdrawVault`) Bridge and Non-Vacuous CPI Contract
-/

namespace Percolator.Verify.TypedVaultQueueNiCommit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CpiInvokeAuto
open Percolator PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedVaultQueueNiSteps Percolator.Verify.TypedVaultQueueNiReadback
open Percolator.Verify.TypedVaultQueueNiDepositCommit Percolator.Verify.TypedVaultQueueNiWithdrawAux
open Percolator.Verify.TypedVaultQueueNiWithdraw

/-- Non-vacuous CPI contract for positive-payout compiled Op 3 (`WithdrawVault`)
`hwCpi` executions (`uB2.cpiHandler = hCpi`, `payout ≠ 0`). -/
def VaultWithdrawCpiContract (vaultProgId percProgId vault vaultPfl : Pubkey) (c : Chain)
    (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) : Prop :=
  ∀ (b : TxSlotBundle c metas sg ix vaultProgId 11)
    (a : Percolator.Verify.TypedVaultWithdrawExists.Accs)
    (payout mk nm : UInt64) (uB2 post : SvmState),
    (∀ i : Fin 11, b.nonDup i = true) →
    b.key 0 = vault → b.key 5 = vaultPfl →
    WritableSlot b 0 →
    a.vault = b.slotPtr 0 → a.vaultPfl = b.slotPtr 5 →
    uB2.cpiHandler = hCpi →
    MemStackOr b.sPre uB2 (BelowSlot3 b) →
    AccMemUnchanged b.sPre uB2 (b.slotPtr 0) 92 →
    payout ≠ 0 →
    Percolator.Verify.TypedVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () post →
    AccMemUnchanged uB2 post (b.slotPtr 0) 92 ∧
    post.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) ∧
    WritableSlot b 5 ∧
    accOwner post (b.slotPtr 5) = percProgId ∧
    post.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) = PflOff.size ∧
    post.readU32 (b.dataPtr 5) = MAGIC_PORTFOLIO ∧
    vaultNavNat post (b.slotPtr 5) = vaultNavNat uB2 (b.slotPtr 5) - payout.toNat

private theorem bundle_key_of_getElem? {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas sg ix progId n) (i : Fin n) {k : Pubkey}
    (hk : (metas[i.val]?).map TxAccMeta.key = some k) : b.key i = k := by
  have hLt : i.val < metas.length := Nat.lt_of_lt_of_le i.isLt b.hLen
  rw [List.getElem?_eq_getElem hLt] at hk
  exact Option.some.inj hk

private theorem zero_payout_pfl_unchanged {vaultProgId percProgId vaultPfl : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {uB2 : SvmState}
    (b : TxSlotBundle c metas sg ix vaultProgId 11) (hNd : ∀ i : Fin 11, b.nonDup i = true)
    (hK5 : b.key 5 = vaultPfl) (hLive : isLiveVaultPfl percProgId c vaultPfl)
    (hB3 : MemStackOr b.sPre uB2 (BelowSlot3 b)) :
    (commitTx c metas sg uB2).accts vaultPfl = c.accts vaultPfl := by
  obtain ⟨a, ha, _, _, _⟩ := hLive
  rw [commitTx_acct_unchanged_of_mem_agree c metas sg ix vaultProgId uB2 vaultPfl a b.hB ha]
  · exact ha.symm
  · intro j hj hKeyJ hNdJ p x hx
    have h5Lt : 5 < metas.length := Nat.lt_of_lt_of_le (5 : Fin 11).isLt b.hLen
    have hEq5 : j = 5 := txAccSpecs_nonDup_unique c metas sg hj h5Lt hNdJ
      (b.hNonDup 5 (hNd 5)) (hKeyJ.trans hK5.symm)
    subst hEq5
    have hGe35 : (b.slotPtr 3).toNat ≤ (b.slotPtr 5).toNat := slot_ge_three b (j := 5) (by decide)
    have hHi5 : (b.slotPtr 5).toNat + 88 + (b.acct 5).data.size + 10240 < 2 ^ 64 :=
      (b.slot_info (hNd 5)).2.1
    have h40 : (b.slotPtr 5 + 40).toNat = (b.slotPtr 5).toNat + 40 :=
      u64_add_toNat_noWrap (by change (b.slotPtr 5).toNat + 40 < 2 ^ 64
                               omega)
    change (b.slotPtr 5 + 40).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 5 + 40).toNat + (48 + a.data.size) at hx
    rw [h40] at hx
    exact belowSlot3_mem_ge b hNd hB3 (by omega)

/-- Compiled Op 3 (`WithdrawVault`) commit-level liveness and ratio monotonicity. -/
theorem vault_withdraw_commit_preserves {vaultProgId percProgId vault vaultPfl : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (live : VaultLive vaultProgId percProgId vault vaultPfl c)
    (bounds : AgaveTxBounds c metas sg ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3)
    (hK0 : (metas[0]?).map TxAccMeta.key = some vault)
    (hK5 : (metas[5]?).map TxAccMeta.key = some vaultPfl)
    (hCpiOk : VaultWithdrawCpiContract vaultProgId percProgId vault vaultPfl c metas sg ix hCpi) :
    let c' := executeChainTxnWithCpi c vaultProgId PercolatorVault.dispatch metas sg ix hCpi
    VaultLive vaultProgId percProgId vault vaultPfl c' ∧
      vaultCapNav c vaultPfl * vaultTotalShares c' vault ≤
        vaultCapNav c' vaultPfl * vaultTotalShares c vault := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix vaultProgId hCpi) with
  | err _ _ => exact ⟨live, Nat.le_refl _⟩
  | ok res post =>
    cases res
    obtain ⟨b, a, burn, payout, mk, nm, uB2, hNd, hw0, ev, epfl, _, _, hBurnLe, hDead,
      hPayLe, hCpiRun, hSh2, hNav2, hB2B3, hHdr0, hU2Cpi⟩ :=
      vault_withdraw_dispatch_ratio_mono bounds nonempty opcode run
    have key0 : b.key 0 = vault := bundle_key_of_getElem? b 0 hK0
    have key5 : b.key 5 = vaultPfl := bundle_key_of_getElem? b 5 hK5
    have hPreS : ((serializeTxWithCpi c metas sg ix vaultProgId hCpi).readU64
        (b.dataPtr 0 + PvOff.totalShares)).toNat = vaultTotalShares c vault :=
      bundle_pre_vaultTotalShares (hCpi := hCpi) b 0 (hNd 0) key0 live.1
    have hPreN : vaultNavNat (serializeTxWithCpi c metas sg ix vaultProgId hCpi) (b.slotPtr 5) =
        vaultCapNav c vaultPfl :=
      bundle_pre_vaultCapNav (hCpi := hCpi) b 5 (hNd 5) key5 live.2.1
    have hDeadPos : 0 < DEAD_PV_SHARES.toNat := by decide
    have hTotPos : 0 < ((serializeTxWithCpi c metas sg ix vaultProgId hCpi).readU64
        (b.dataPtr 0 + PvOff.totalShares)).toNat := by omega
    by_cases hp : payout = 0
    · subst hp
      have hEqU : post = uB2 := vault_withdraw_zero_cpi_state hCpiRun
      subst hEqU
      obtain ⟨hRb0, hMag0⟩ := slot_readback_and_magic_of_unchanged92 hw0 key0 live.1 hHdr0
      have hV := slotReadback_isLiveVault hRb0 key0 live.1 hMag0
      have hV2 : vaultTotalShares (commitTx c metas sg post) vault =
          (post.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat := hV.2
      have hPflEq := zero_payout_pfl_unchanged b hNd key5 live.2.1 hB2B3
      have hPflLive' : isLiveVaultPfl percProgId (commitTx c metas sg post) vaultPfl := by
        obtain ⟨ap, hap, ho, hs, hm⟩ := live.2.1
        exact ⟨ap, hPflEq.trans hap, ho, hs, hm⟩
      have hCapEq' : vaultCapNav (commitTx c metas sg post) vaultPfl = vaultCapNav c vaultPfl := by
        unfold vaultCapNav Chain.acctOrEmpty
        rw [hPflEq]
      have hShNat : (post.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
          ((serializeTxWithCpi c metas sg ix vaultProgId hCpi).readU64
            (b.dataPtr 0 + PvOff.totalShares)).toNat - burn.toNat := by
        rw [hSh2, u64_sub_toNat_noWrap hBurnLe]
      have hShPos' : 0 < vaultTotalShares (commitTx c metas sg post) vault := by
        rw [hV2, hShNat]
        omega
      refine ⟨⟨hV.1, hPflLive', hShPos'⟩, ?_⟩
      rw [hV2, hCapEq', ← hPreS, hShNat]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    · obtain ⟨hHdr0P, hShP, hw5, hOwn5P, hLen5P, hMag5P, hNav5P⟩ :=
        hCpiOk b a payout mk nm uB2 post hNd key0 key5 hw0 ev epfl hU2Cpi hB2B3 hHdr0 hp hCpiRun
      obtain ⟨hRb0, hMag0⟩ := slot_readback_and_magic_of_unchanged92 hw0 key0 live.1
        (hHdr0.trans hHdr0P)
      obtain ⟨ap, hap, hOwnP, hSzP, _⟩ := live.2.1
      have hAcct5 : b.acct 5 = ap := by
        simp only [TxSlotBundle.acct, key5, AgaveAuto.acctOrEmpty_eq_of_lookup hap]
      have hRb5 : SlotReadback b post 5 := readback_of_fields hw5
        (by rw [hAcct5, hOwnP]
            exact hOwn5P)
        (by rw [hAcct5, hSzP]
            exact congrArg UInt64.toNat hLen5P)
      have hV := slotReadback_isLiveVault hRb0 key0 live.1 hMag0
      have hP := slotReadback_isLiveVaultPfl hRb5 key5 live.2.1 hMag5P
      have hV2 : vaultTotalShares (commitTx c metas sg post) vault =
          (post.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat := hV.2
      have hP2 : vaultCapNav (commitTx c metas sg post) vaultPfl =
          vaultNavNat post (b.slotPtr 5) := hP.2
      have hShNat : (post.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
          ((serializeTxWithCpi c metas sg ix vaultProgId hCpi).readU64
            (b.dataPtr 0 + PvOff.totalShares)).toNat - burn.toNat := by
        rw [hShP, hSh2, u64_sub_toNat_noWrap hBurnLe]
      have hShPos' : 0 < vaultTotalShares (commitTx c metas sg post) vault := by
        rw [hV2, hShNat]
        omega
      refine ⟨⟨hV.1, hP.1, hShPos'⟩, ?_⟩
      rw [hV2, hP2, ← hPreS, ← hPreN, hShNat, hNav5P, hNav2]
      exact (withdraw_ratio_mono (F := 0) hTotPos hBurnLe hPayLe).1

/-- Reject-all CPI handler (used for zero-payout / non-CPI transactions). -/
def rejectCpiHandler : VerifyCpiHandler := fun mem _ => (1, mem)

private theorem cpi_writeMeta_cpi {p : Ptr} {a : AccountView} {w sg : UInt8} {s t : SvmState}
    (run : CPI.writeMeta p a w sg s = .ok () t) : t.cpiHandler = s.cpiHandler := by
  unfold CPI.writeMeta at run
  repeat (obtain ⟨_, _, hStep, run⟩ := (bind_ok_iff ..).mp run
          try cases hStep)
  cases run
  rfl

private theorem cpi_writeInfo_cpi {p : Ptr} {a : AccountView} {s t : SvmState}
    (run : CPI.writeAccountInfo p a s = .ok () t) : t.cpiHandler = s.cpiHandler := by
  unfold CPI.writeAccountInfo at run
  repeat (obtain ⟨_, _, hStep, run⟩ := (bind_ok_iff ..).mp run
          try cases hStep)
  cases run
  rfl

private theorem cpi_writeInst_cpi {p : Ptr} {prog : AccountView} {mp n dp dl : UInt64}
    {s t : SvmState} (run : CPI.writeInstruction p prog mp n dp dl s = .ok () t) :
    t.cpiHandler = s.cpiHandler := by
  unfold CPI.writeInstruction at run
  repeat (obtain ⟨_, _, hStep, run⟩ := (bind_ok_iff ..).mp run
          try cases hStep)
  cases run
  rfl

private theorem appendTrail_cpi {cur mp ip idx n : UInt64} {s t : SvmState}
    (run : appendTrailReadonlyLoop cur mp ip idx n s = .ok () t) : t.cpiHandler = s.cpiHandler := by
  rw [appendTrailReadonlyLoop.eq_def] at run
  by_cases h16 : idx < 16
  · simp only [h16, ↓reduceDIte] at run
    by_cases hLt : idx < n
    · simp only [hLt, ↓reduceIte] at run
      obtain ⟨_, u0, h0, r0⟩ := (bind_ok_iff (PercolatorVault.requireNonDup cur) ..).mp run
      obtain ⟨_, u1, h1, r1⟩ := (bind_ok_iff (CPI.writeMeta (mp + idx * 16) cur 0 0) ..).mp r0
      obtain ⟨_, u2, h2, r2⟩ := (bind_ok_iff (CPI.writeAccountInfo (ip + idx * 56) cur) ..).mp r1
      have hc0 : u0 = s := SvmPeel.PureOp.pureM s () u0 h0
      have hc12 : u2.cpiHandler = s.cpiHandler := by
        rw [cpi_writeInfo_cpi h2, cpi_writeMeta_cpi h1, hc0]
      by_cases hN : idx + 1 < n
      · simp only [hN, ↓reduceIte] at r2
        obtain ⟨next, u3, h3, r3⟩ := (bind_ok_iff (AccountView.nextCursor cur) ..).mp r2
        have hc3 : u3 = u2 := SvmPeel.PureOp.pureM u2 next u3 h3
        rw [appendTrail_cpi r3, hc3, hc12]
      · simp only [hN, ↓reduceIte] at r2
        cases r2
        exact hc12
    · simp only [hLt, ↓reduceIte] at run
      cases run
      rfl
  · simp only [h16, ↓reduceDIte] at run
    cases run
    rfl
termination_by 16 - idx.toNat
decreasing_by
  have hL : idx.toNat < 16 := UInt64.lt_iff_toNat_lt.mp h16
  rw [u64_add_toNat_noWrap (by change idx.toNat + 1 < 2 ^ 64
                               omega)]
  change 16 - (idx.toNat + 1) < 16 - idx.toNat
  omega

private theorem seeds_cpi {p vk : Ptr} {bump : UInt8} {r : Ptr} {s t : SvmState}
    (run : writePvPdaSeeds p vk bump s = .ok r t) : t.cpiHandler = s.cpiHandler := by
  unfold writePvPdaSeeds at run
  repeat
    obtain ⟨_, _, hStep, run⟩ := (bind_ok_iff ..).mp run
    try cases hStep
  cases run
  rfl

/-- Non-vacuity check: `rejectCpiHandler` satisfies `VaultWithdrawCpiContract`. -/
theorem rejectCpiHandler_withdraw_contract {vaultProgId percProgId vault vaultPfl : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} :
    VaultWithdrawCpiContract vaultProgId percProgId vault vaultPfl c metas sg ix
      rejectCpiHandler := by
  intro b a payout mk nm uB2 post _ _ _ _ _ _ hCpiEq _ _ hPos hRun
  have hGt : payout > 0 := UInt64.lt_iff_toNat_lt.mpr (by
    have hNe : payout.toNat ≠ 0 := fun h => hPos (UInt64.toNat_inj.mp h)
    change 0 < payout.toNat
    omega)
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwCpi at hRun
  simp only [hGt, ite_true] at hRun
  obtain ⟨accs, s1, hAlloc, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hC1 : s1.cpiHandler = rejectCpiHandler := by
    cases hAlloc
    exact hCpiEq
  iterate 8 (obtain ⟨_, _, hStep, hRun⟩ := (bind_ok_iff ..).mp hRun
             cases hStep)
  obtain ⟨_, _, hXfer, _⟩ := (bind_ok_iff ..).mp hRun
  unfold cpiVaultTransfer7 at hXfer
  obtain ⟨_, _, hReq, hXfer⟩ := (bind_ok_iff ..).mp hXfer
  unfold SolanaM.require at hReq
  split at hReq
  · cases hReq
    iterate 7 (obtain ⟨_, _, hLd, hXfer⟩ := (bind_ok_iff ..).mp hXfer
               cases hLd)
    obtain ⟨buf, sB, hAlB, hXfer⟩ := (bind_ok_iff ..).mp hXfer
    have hCB : sB.cpiHandler = rejectCpiHandler := by
      cases hAlB
      exact hC1
    obtain ⟨_, _, hSt1, hXfer⟩ := (bind_ok_iff ..).mp hXfer
    cases hSt1
    obtain ⟨_, _, hSt2, hXfer⟩ := (bind_ok_iff ..).mp hXfer
    cases hSt2
    have hCM : _ := hCB
    iterate 7 (obtain ⟨_, _, hM, hXfer⟩ := (bind_ok_iff ..).mp hXfer
               have hCM := (cpi_writeMeta_cpi hM).trans hCM)
    iterate 7 (obtain ⟨_, _, hI, hXfer⟩ := (bind_ok_iff ..).mp hXfer
               have hCM := (cpi_writeInfo_cpi hI).trans hCM)
    split at hXfer
    · obtain ⟨_, _, hTr, hXfer⟩ := (bind_ok_iff ..).mp hXfer
      have hCM := (appendTrail_cpi hTr).trans hCM
      obtain ⟨_, _, hIn, hXfer⟩ := (bind_ok_iff ..).mp hXfer
      obtain ⟨_, _, hSd, hXfer⟩ := (bind_ok_iff ..).mp hXfer
      have hEq := (signedCall_of_checked hXfer).success
      rw [(seeds_cpi hSd).trans ((cpi_writeInst_cpi hIn).trans hCM)] at hEq
      cases hEq
    · obtain ⟨_, _, hIn, hXfer⟩ := (bind_ok_iff ..).mp hXfer
      obtain ⟨_, _, hSd, hXfer⟩ := (bind_ok_iff ..).mp hXfer
      have hEq := (signedCall_of_checked hXfer).success
      rw [(seeds_cpi hSd).trans ((cpi_writeInst_cpi hIn).trans hCM)] at hEq
      cases hEq
  · cases hReq

#print axioms vault_withdraw_commit_preserves
#print axioms rejectCpiHandler_withdraw_contract

end Percolator.Verify.TypedVaultQueueNiCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiCommit."
