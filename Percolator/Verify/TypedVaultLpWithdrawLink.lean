import Percolator.Verify.TypedVaultLpVaultLink

/-!
Commit-level outer-Vault withdrawal linkage under `deferredCoreCpiHandler`, fixing Astra 6.3
Findings #2 and #3 (Issue #131).

Binds `(a, payout, mk, nm, uB2)` deterministically to `pvWithdrawPreCpi` + `hwCpi`, deriving:
- `VaultLiveAt` and exact `vaultTotalShares cPv = vaultTotalShares c - burn`,
- pro-rata cap on THAT EXACT `payout` and `NavPerShareNonDecreasing`,
- `cPv.accts lpPflKey = c.accts lpPflKey` EVEN WHEN `lpPflKey` IS WRITABLE in `pvMetas`,
- exact preservation of every account outside slots `{0, 1, 2}`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpWithdrawLink

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultQueueNiSteps Percolator.Verify.TypedVaultQueueNiWithdrawAux
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultLpDeferredCpi Percolator.Verify.TypedVaultLpDeferredFrames
open Percolator.Verify.TypedVaultLpWithdrawPre Percolator.Verify.TypedVaultLpWithdrawPreProof
open Percolator.Verify.TypedVaultLpVaultLink
open LeanSVM.Verify.AgaveAuto (acctOrEmpty_eq_of_lookup)

private theorem read_slot5_u64 {progId k : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat} {a : ChainAcct}
    (b : TxSlotBundle c metas sg ix progId n) (h5 : 5 < n) (nd5 : b.nonDup ⟨5, h5⟩ = true)
    (hK : b.key ⟨5, h5⟩ = k) (ha : c.accts k = some a) (hSz : a.data.size = PflOff.size.toNat)
    (off : UInt64) (hFit : off.toNat + 8 ≤ PflOff.size.toNat) :
    b.sPre.readU64 (b.dataPtr 5 + off) = byteArrayReadU64 a.data off.toNat := by
  have hAcct5 : b.acct ⟨5, h5⟩ = a := by
    simp only [TxSlotBundle.acct, hK, acctOrEmpty_eq_of_lookup ha]
  have hBytes := (b.slot_info nd5).2.2.2.2.2.2.2.2.2
  have byteEq (i : Nat) (hi : i < 8) :
      b.sPre.mem (b.dataPtr 5 + off + UInt64.ofNat i) = byteArrayRead a.data (off.toNat + i) := by
    have hEq := hBytes (off.toNat + i) (by rw [hAcct5, hSz]
                                           omega)
    rw [UInt64.ofNat_add, UInt64.ofNat_toNat, ← u64_add_assoc, hAcct5] at hEq
    simpa only [TxSlotBundle.dataPtr] using hEq
  have hRd32 (base : Nat) (hBase : base + 4 ≤ 8) :
      b.sPre.readU32 (b.dataPtr 5 + off + UInt64.ofNat base) =
        byteArrayReadU32 a.data (off.toNat + base) := by
    have step (j : Nat) (hj : j < 4) :
        b.sPre.mem (b.dataPtr 5 + off + UInt64.ofNat base + UInt64.ofNat j) =
          byteArrayRead a.data (off.toNat + base + j) := by
      rw [u64_add_assoc, ← UInt64.ofNat_add, Nat.add_assoc]
      exact byteEq (base + j) (by omega)
    unfold SvmState.readU32 byteArrayReadU32
    have s0 := step 0 (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at s0
    rw [s0, show (1 : UInt64) = UInt64.ofNat 1 from rfl, step 1 (by decide),
      show (2 : UInt64) = UInt64.ofNat 2 from rfl, step 2 (by decide),
      show (3 : UInt64) = UInt64.ofNat 3 from rfl, step 3 (by decide)]
  unfold SvmState.readU64 byteArrayReadU64
  have r0 := hRd32 0 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at r0
  rw [r0, show (4 : UInt64) = UInt64.ofNat 4 from rfl, hRd32 4 (by decide)]

/-- Deterministic compiled `handleWithdrawVault` (`pvWithdrawPreCpi >>= hwCpi`) under
`deferredCoreCpiHandler` commits exact `vaultTotalShares = totSh - burn`, exact pro-rata cap on
THAT EXACT `payout`, `NavPerShareNonDecreasing`, and preserves `lpPflKey` (even when WRITABLE!)
plus every account outside slots `{0, 1, 2}`. -/
theorem pv_withdraw_commit_supply_and_nav {vaultProgId vaultKey lpPflKey : Pubkey} {c : Chain}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray}
    {a : TypedVaultWithdrawExists.Accs} {payout mk nm : UInt64} {uB2 tPv : SvmState}
    {prePfl : ChainAcct}
    (bounds : AgaveTxBounds c pvMetas pvSigners pvIx)
    (hKey0 : (pvMetas[0]?).map TxAccMeta.key = some vaultKey)
    (hKey5 : (pvMetas[5]?).map TxAccMeta.key = some lpPflKey)
    (hLive : VaultLiveAt vaultProgId vaultKey c)
    (hPfl : c.accts lpPflKey = some prePfl) (hPflSz : prePfl.data.size = PflOff.size.toNat)
    (hPre : pvWithdrawPreCpi ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId deferredCoreCpiHandler) =
        .ok (a, payout, mk, nm) uB2)
    (hCpiRun : TypedVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () tPv) :
    let cPv := commitTx c pvMetas pvSigners tPv
    let burn := byteArrayReadU64 pvIx 1
    0 < burn.toNat ∧ burn.toNat ≤ vaultTotalShares c vaultKey ∧
    DEAD_PV_SHARES.toNat ≤ vaultTotalShares c vaultKey - burn.toNat ∧
    VaultLiveAt vaultProgId vaultKey cPv ∧
    vaultTotalShares cPv vaultKey = vaultTotalShares c vaultKey - burn.toNat ∧
    payout.toNat * vaultTotalShares c vaultKey ≤ burn.toNat * VaultRealizedEquity prePfl ∧
    payout.toNat ≤ VaultRealizedEquity prePfl ∧
    NavPerShareNonDecreasing (VaultRealizedEquity prePfl)
      (VaultRealizedEquity prePfl - payout.toNat)
      (vaultTotalShares c vaultKey) (vaultTotalShares cPv vaultKey) ∧
    cPv.accts lpPflKey = c.accts lpPflKey ∧
    (∀ k acct, c.accts k = some acct →
      k ≠ vaultKey → (pvMetas[1]?).map TxAccMeta.key ≠ some k →
      (pvMetas[2]?).map TxAccMeta.key ≠ some k → cPv.accts k = c.accts k) := by
  obtain ⟨b, burn, hNd, hw0, _, _, _, _, _, _, _, _, _, _, _, hBurnEq, hBurnPos, hBurnLe,
      hDead, hPayDiv, hSh2, hB2B3, hHdr0, hSpLo, hSpHi, hCpiEq⟩ :=
    pvWithdrawPreCpi_bounds bounds hPre
  have hCpiFr : MemStackOr uB2 tPv (fun _ => False) :=
    hwCpi_deferred_frame hSpLo hSpHi hCpiEq hCpiRun
  have hTotFr : MemStackOr b.sPre tPv (BelowSlot3 b) :=
    (hB2B3.trans_union hCpiFr).weaken (fun _ h => h.elim id False.elim)
  have h0Lt : 0 < pvMetas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
  have h5Lt : 5 < pvMetas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
  have key0 : b.key 0 = vaultKey := Option.some.inj (by
    rw [List.getElem?_eq_getElem h0Lt] at hKey0
    exact hKey0)
  have key5 : b.key 5 = lpPflKey := Option.some.inj (by
    rw [List.getElem?_eq_getElem h5Lt] at hKey5
    exact hKey5)
  have hPreTot : ((serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId
      deferredCoreCpiHandler).readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
      vaultTotalShares c vaultKey := by
    rw [serializeTxWithCpi_readU64]
    exact vault_slot0_pre_totalShares b (by decide) key0 (hNd 0) hLive
  have hPreNav : vaultNavNat (serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId
      deferredCoreCpiHandler) (b.slotPtr 5) = VaultRealizedEquity prePfl := by
    unfold vaultNavNat VaultRealizedEquity pflOf
    rw [serializeTxWithCpi_readU64, serializeTxWithCpi_readU64]
    change (b.sPre.readU64 (b.dataPtr 5 + PflOff.capital)).toNat +
        (b.sPre.readU64 (b.dataPtr 5 + PflOff.totalLockedMm)).toNat = _
    rw [read_slot5_u64 b (by decide) (hNd 5) key5 hPfl hPflSz PflOff.capital (by decide),
      read_slot5_u64 b (by decide) (hNd 5) key5 hPfl hPflSz PflOff.totalLockedMm (by decide)]
    unfold PortfolioHeader.readBytes
    rfl
  have ⟨⟨va, hva, _, vSz, _⟩, hTotPos⟩ := hLive
  have hAcct0 : b.acct 0 = va := by
    simp only [TxSlotBundle.acct, key0, acctOrEmpty_eq_of_lookup hva]
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hHdr0T : AccMemUnchanged b.sPre tPv (b.slotPtr 0) 92 := fun x hx => by
    have hLo0 := (b.slot_info (hNd 0)).1
    dsimp only [Fin.val_zero] at hLo0
    have hEq := hCpiFr x (fun h => h.elim (by change (b.slotPtr 0).toNat ≤ _ ∧ _ at hx
                                              omega) id)
    exact (hHdr0 x hx).trans hEq.symm
  have hVSp : SpanValid (b.dataPtr 0) PvOff.size :=
    slot_data_spanValid b hNd 0 (by rw [hAcct0, vSz]
                                    exact Nat.le_refl _)
  have hShT : tPv.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      (serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId deferredCoreCpiHandler).readU64
        (b.dataPtr 0 + PvOff.totalShares) - burn :=
    (hCpiFr.readU64_outside hVSp (off := PvOff.totalShares) (by decide) (fun _ _ h => h)).trans hSh2
  obtain ⟨hRb0, hMag0⟩ :=
    TypedVaultQueueNiReadback.slot_readback_and_magic_of_unchanged92 hw0 key0 hLive.1 hHdr0T
  have hV := TypedVaultQueueNiReadback.slotReadback_isLiveVault hRb0 key0 hLive.1 hMag0
  have hSubNat : (tPv.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
      vaultTotalShares c vaultKey - burn.toNat := by
    rw [hShT, u64_sub_toNat_noWrap hBurnLe, hPreTot]
  have hDeadPos : 0 < DEAD_PV_SHARES.toNat := by decide
  have hTotEq : vaultTotalShares (commitTx c pvMetas pvSigners tPv) vaultKey =
      vaultTotalShares c vaultKey - burn.toNat := hV.2.trans hSubNat
  have hLive' : VaultLiveAt vaultProgId vaultKey (commitTx c pvMetas pvSigners tPv) :=
    ⟨hV.1, by rw [hTotEq]
              omega⟩
  have hProRata : payout.toNat * vaultTotalShares c vaultKey ≤
      burn.toNat * VaultRealizedEquity prePfl := by
    rw [hPreTot, hPreNav] at hPayDiv
    exact Nat.le_trans (Nat.mul_le_mul_right _ hPayDiv) (Nat.div_mul_le_self _ _)
  have hPayLe : payout.toNat ≤ VaultRealizedEquity prePfl := by
    have hM := Nat.le_trans hProRata (Nat.mul_le_mul_right _ (hPreTot ▸ hBurnLe))
    rw [Nat.mul_comm (vaultTotalShares c vaultKey)] at hM
    exact Nat.le_of_mul_le_mul_right hM hTotPos
  have hOutGe3 (k : Pubkey) (acct : ChainAcct) (ha : c.accts k = some acct)
      (hNe0 : k ≠ vaultKey) (hNe1 : (pvMetas[1]?).map TxAccMeta.key ≠ some k)
      (hNe2 : (pvMetas[2]?).map TxAccMeta.key ≠ some k) :
      (commitTx c pvMetas pvSigners tPv).accts k = c.accts k :=
    commitTx_acct_unchanged_of_memStackOr bounds ha hTotFr (fun j hj hKJ _ x hx hB3 => by
      have hGe3 : 3 ≤ j := by
        cases j with
        | zero => exact absurd (hKJ.symm.trans key0) hNe0
        | succ j1 =>
          cases j1 with
          | zero =>
            exact absurd (by rw [List.getElem?_eq_getElem hj]
                             exact congrArg some hKJ) hNe1
          | succ j2 =>
            cases j2 with
            | zero =>
              exact absurd (by rw [List.getElem?_eq_getElem hj]
                               exact congrArg some hKJ) hNe2
            | succ j3 => omega
      have h3Le : (b.slotPtr 3).toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c pvMetas pvSigners) j).toNat := by
        have hL := b.hLen
        change (accPtr ACC_MEM_LO b.specs 3).toNat ≤ (accPtr ACC_MEM_LO b.specs j).toNat
        rw [b.validInput.accPtr_toNat (by rw [TxSlotBundle.specs, txAccSpecs_length]
                                          omega),
          b.validInput.accPtr_toNat (by rw [TxSlotBundle.specs, txAccSpecs_length]
                                        exact Nat.le_of_lt hj)]
        have := accOffsetNat_mono (accs := b.specs) hGe3
          (by rw [TxSlotBundle.specs, txAccSpecs_length]
              exact Nat.le_of_lt hj)
        omega
      have hHiJ : (accPtr ACC_MEM_LO (txAccSpecs c pvMetas pvSigners) j).toNat + 40 < 2 ^ 64 := by
        have hB := b.hB.2.2
        have hOff := accOffsetNat_le_total (accs := txAccSpecs c pvMetas pvSigners) (k := j)
          (by rw [txAccSpecs_length]
              exact Nat.le_of_lt hj)
        change (accPtr ACC_MEM_LO b.specs j).toNat + 40 < 2 ^ 64
        rw [b.validInput.accPtr_toNat (by rw [TxSlotBundle.specs, txAccSpecs_length]
                                          exact Nat.le_of_lt hj)]
        change ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c pvMetas pvSigners) j + 40 < 2 ^ 64
        omega
      unfold inSpanNat at hx
      rw [u64_add_toNat_noWrap hHiJ] at hx
      unfold BelowSlot3 at hB3
      omega)
  have hPflEq : (commitTx c pvMetas pvSigners tPv).accts lpPflKey = c.accts lpPflKey := by
    refine commitTx_acct_unchanged_of_memStackOr bounds hPfl hTotFr (fun j hj hKJ hNdJ x hx hB3 => by
      have hEq5 : j = 5 := txAccSpecs_nonDup_unique c pvMetas pvSigners hj h5Lt hNdJ
        (b.hNonDup 5 (hNd 5)) (hKJ.trans key5.symm)
      subst hEq5
      have hGe35 : (b.slotPtr 3).toNat ≤ (b.slotPtr 5).toNat := slot_ge_three b (j := 5) (by decide)
      have hHi5 := (b.slot_info (hNd 5)).2.1
      change (b.slotPtr 5).toNat + 88 + (b.acct 5).data.size + ABI.maxPermittedDataIncrease.toNat <
          2 ^ 64 at hHi5
      unfold inSpanNat at hx
      change (b.slotPtr 5 + 40).toNat ≤ x.toNat ∧ _ at hx
      rw [u64_add_toNat_noWrap (by change (b.slotPtr 5).toNat + 40 < 2 ^ 64
                                   omega)] at hx
      unfold BelowSlot3 at hB3
      omega)
  subst hBurnEq
  rw [hPreTot] at hBurnLe hDead
  refine ⟨hBurnPos, hBurnLe, hDead, hLive', hTotEq, hProRata, hPayLe, ?_, hPflEq, hOutGe3⟩
  rw [hTotEq]
  exact navPerShare_nonDecreasing_of_withdraw_le (Nat.le_refl _) hBurnLe hPayLe hProRata

#print axioms pv_withdraw_commit_supply_and_nav

end Percolator.Verify.TypedVaultLpWithdrawLink

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpWithdrawLink."
