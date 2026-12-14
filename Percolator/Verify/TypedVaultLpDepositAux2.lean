import Percolator.Verify.TypedVaultLpDepositAux

/-!
Slot readback and size extraction helpers for 10-slot `handleDepositVault` bundles (Issue #131).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpDepositAux2

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedVaultLpDeferredCpi
open LeanSVM.Verify.AgaveAuto (acctOrEmpty_eq_of_lookup)

theorem read_slot5_u64_10 {progId k : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {a : ChainAcct}
    (b : TxSlotBundle c metas sg ix progId 10) (nd5 : b.nonDup 5 = true)
    (hK : b.key 5 = k) (ha : c.accts k = some a) (hSz : a.data.size = PflOff.size.toNat)
    (off : UInt64) (hFit : off.toNat + 8 ≤ PflOff.size.toNat) :
    b.sPre.readU64 (b.dataPtr 5 + off) = byteArrayReadU64 a.data off.toNat := by
  have hAcct5 : b.acct 5 = a := by
    simp only [TxSlotBundle.acct, hK, acctOrEmpty_eq_of_lookup ha]
  have hBytes := (b.slot_info nd5).2.2.2.2.2.2.2.2.2
  have byteEq (i : Nat) (hi : i < 8) :
      b.sPre.mem (b.dataPtr 5 + off + UInt64.ofNat i) = byteArrayRead a.data (off.toNat + i) := by
    have hEq := hBytes (off.toNat + i) (by rw [hAcct5, hSz]
                                           omega)
    rw [UInt64.ofNat_add, UInt64.ofNat_toNat, ← u64_add_assoc, hAcct5] at hEq
    exact hEq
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

theorem deposit_slot1_len {vaultProgId : Pubkey} {c : Chain}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx vaultProgId 10)
    (hNd : ∀ i : Fin 10, bPv.nonDup i = true)
    (hRun : handleDepositVault ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId deferredCoreCpiHandler) =
        .ok () tPv) :
    (bPv.acct 1).data.size = PvRecOff.size.toNat := by
  have hV := bPv.validInputWithCpi deferredCoreCpiHandler
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
  have hLen10 : 10 ≤ bPv.specs.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using bPv.hLen
  unfold handleDepositVault at hRun
  svm_symexec hRun using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  have hEq0 : vault = bPv.slotPtr 0 :=
    congrArg (fun r => r.2.1) (SvmStep.ok.inj (hparse.symm.trans hV.parseIxOnly_valid)).1
  have hEq1 : receipt = bPv.slotPtr 1 := by
    rw [hEq0] at hcursor
    change AccountView.nextCursor (accPtr ACC_MEM_LO bPv.specs 0) (bPv.sPreCpi _) = _ at hcursor
    rw [hV.nextCursor_at (by omega)] at hcursor
    exact (SvmStep.ok.inj hcursor).1.symm
  have hLen : (serializeTxWithCpi c pvMetas pvSigners pvIx vaultProgId
      deferredCoreCpiHandler).readU64 (bPv.slotPtr 1 + ABI.accDataLenOffset) = PvRecOff.size := by
    rw [← hEq1]
    assumption
  have hPre := (bPv.slot_info (hNd 1)).2.2.2.2.2.2.1
  change bPv.sPre.readU64 (bPv.slotPtr 1 + ABI.accDataLenOffset) =
    UInt64.ofNat (bPv.acct 1).data.size at hPre
  rw [serializeTxWithCpi_readU64] at hLen
  change bPv.sPre.readU64 (bPv.slotPtr 1 + ABI.accDataLenOffset) = PvRecOff.size at hLen
  rw [hPre] at hLen
  have hLt := (bPv.slot_info (hNd 1)).2.1
  have hNat := congrArg UInt64.toNat hLen
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hNat
  exact hNat

theorem deposit_commit_other_unchanged {vaultProgId vaultKey : Pubkey} {c : Chain}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx vaultProgId 10)
    (hNd : ∀ i : Fin 10, bPv.nonDup i = true) (hKey0 : bPv.key 0 = vaultKey)
    (hSz0 : (bPv.acct 0).data.size = PvOff.size.toNat)
    (hSz1 : (bPv.acct 1).data.size = PvRecOff.size.toNat)
    (hVSp : SpanValid (bPv.dataPtr 0) PvOff.size)
    (hFullFr : MemStackOr bPv.sPre tPv (fun x =>
      inSpan (bPv.dataPtr 1) PvRecOff.size x ∨
      inSpan (bPv.dataPtr 0 + PvOff.totalShares) 8 x ∨
      inSpan (bPv.dataPtr 0 + PvOff.totalDeposited) 8 x)) :
    ∀ k acct, c.accts k = some acct → k ≠ vaultKey → k ≠ bPv.key 1 →
      (commitTx c pvMetas pvSigners tPv).accts k = c.accts k := by
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
  have hLen10 : 10 ≤ bPv.specs.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using bPv.hLen
  have hHi0 := (bPv.slot_info (hNd 0)).2.1
  have hHi1 := (bPv.slot_info (hNd 1)).2.1
  change (bPv.slotPtr 0).toNat + 88 + (bPv.acct 0).data.size +
    ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hHi0
  change (bPv.slotPtr 1).toNat + 88 + (bPv.acct 1).data.size +
    ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hHi1
  have hDP0 : (bPv.dataPtr 0).toNat = (bPv.slotPtr 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := bPv.slotPtr 0) (by omega)
  have hDP1 : (bPv.dataPtr 1).toNat = (bPv.slotPtr 1).toNat + 88 :=
    dataPtr_toNat_of_lt (a := bPv.slotPtr 1) (by omega)
  have hF0 := hVSp.field_noWrap (by decide : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat)
  have hFD := hVSp.field_noWrap (by decide : PvOff.totalDeposited.toNat + 8 ≤ PvOff.size.toNat)
  have hSlotEnd (k : Fin 10) (hk : k.val < 2) :
      (bPv.slotPtr k.val).toNat + 88 + (bPv.acct k).data.size + 10240 ≤ (bPv.slotPtr 2).toNat := by
    have hOrd : (bPv.slotPtr k.val).toNat ≤ (bPv.slotPtr 2).toNat := by
      change (accPtr ACC_MEM_LO bPv.specs k.val).toNat ≤ (accPtr ACC_MEM_LO bPv.specs 2).toNat
      rw [bPv.validInput.accPtr_toNat (by omega), bPv.validInput.accPtr_toNat (by omega)]
      have := accOffsetNat_mono (accs := bPv.specs) (by omega : k.val ≤ 2) (by omega)
      omega
    have hD := slotDisjoint (b := bPv) (i := k) (j := 2) (fun h => by
      have := congrArg Fin.val h
      omega) (hNd k) (hNd 2)
    unfold SlotDisjoint at hD
    dsimp only [Fin.val_two] at hD
    omega
  intro k acct ha hNe0 hNe1
  refine Percolator.Verify.TypedVaultLpVaultLink.commitTx_acct_unchanged_of_memStackOr
    bPv.hB ha hFullFr (fun j hj hKJ _ x hx hW => by
    have hGe2 : 2 ≤ j := by
      cases j with
      | zero => exact absurd (hKJ.symm.trans hKey0) hNe0
      | succ j1 =>
        cases j1 with
        | zero => exact absurd (hKJ.symm.trans rfl) hNe1
        | succ _ => omega
    have h2Le : (bPv.slotPtr 2).toNat ≤
        (accPtr ACC_MEM_LO (txAccSpecs c pvMetas pvSigners) j).toNat := by
      change (accPtr ACC_MEM_LO bPv.specs 2).toNat ≤ (accPtr ACC_MEM_LO bPv.specs j).toNat
      rw [bPv.validInput.accPtr_toNat (by omega),
        bPv.validInput.accPtr_toNat (by rw [TxSlotBundle.specs, txAccSpecs_length]
                                        exact Nat.le_of_lt hj)]
      have := accOffsetNat_mono (accs := bPv.specs) hGe2
        (by rw [TxSlotBundle.specs, txAccSpecs_length]
            exact Nat.le_of_lt hj)
      omega
    have hHiJ : (accPtr ACC_MEM_LO (txAccSpecs c pvMetas pvSigners) j).toNat + 40 < 2 ^ 64 := by
      have hB := bPv.hB.2.2
      have hOff := accOffsetNat_le_total (accs := txAccSpecs c pvMetas pvSigners) (k := j)
        (by rw [txAccSpecs_length]
            exact Nat.le_of_lt hj)
      change (accPtr ACC_MEM_LO bPv.specs j).toNat + 40 < 2 ^ 64
      rw [bPv.validInput.accPtr_toNat (by rw [TxSlotBundle.specs, txAccSpecs_length]
                                          exact Nat.le_of_lt hj)]
      change ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c pvMetas pvSigners) j + 40 < 2 ^ 64
      omega
    unfold inSpanNat at hx
    rw [u64_add_toNat_noWrap hHiJ] at hx
    have hS0 := hSlotEnd 0 (by decide)
    have hS1 := hSlotEnd 1 (by decide)
    dsimp only [Fin.val_zero, Fin.val_one] at hS0 hS1
    have h304 : PvOff.size.toNat = 304 := rfl
    have h152 : PvRecOff.size.toNat = 152 := rfl
    rcases hW with hR | hS | hD
    · unfold inSpan at hR
      change (bPv.dataPtr 1).toNat ≤ _ ∧ _ < (bPv.dataPtr 1).toNat + 152 at hR
      omega
    · unfold inSpan at hS
      rw [hF0.1, hDP0] at hS
      change _ + 88 + 152 ≤ _ ∧ _ < _ + 88 + 152 + 8 at hS
      omega
    · unfold inSpan at hD
      rw [hFD.1, hDP0] at hD
      change _ + 88 + 272 ≤ _ ∧ _ < _ + 88 + 272 + 8 at hD
      omega)

#print axioms read_slot5_u64_10
#print axioms deposit_slot1_len
#print axioms deposit_commit_other_unchanged

end Percolator.Verify.TypedVaultLpDepositAux2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpDepositAux2."
