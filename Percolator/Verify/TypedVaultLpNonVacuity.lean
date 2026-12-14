import Percolator.Verify.TypedVaultLpHistory

/-! Concrete 3-account `AccountDb` non-vacuity witness for Issue #131 (`vault_lp_history_rule_bounded_ni`). -/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpNonVacuity

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedVaultLpNavMath
open Percolator.Verify.TypedVaultLpReceiptNi Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpStep Percolator.Verify.TypedVaultLpHistory

/-- Concrete deployment pubkeys distinct from Core, SPL Token, and Token-2022. -/
def sampleVaultProgId : Pubkey := ⟨0x5641554c545f5052, 0x4f47000000000001, 0, 1⟩
def sampleVaultKey : Pubkey := ⟨0x5641554c545f4143, 0x4354000000000002, 0, 2⟩
def sampleVaultAuthPda : Pubkey := ⟨0x5641554c545f4155, 0x5448000000000003, 0, 3⟩
def sampleLpPflKey : Pubkey := ⟨0x5641554c545f4c50, 0x50464c0000000004, 0, 4⟩
def sampleOtherRecKey : Pubkey := ⟨0x5641554c545f5245, 0x4354000000000005, 0, 5⟩
def sampleOtherLpOwner : Pubkey := ⟨0x5641554c545f4f57, 0x4e45520000000006, 0, 6⟩
def sampleExtProgId : Pubkey := ⟨0x4558545f50524f47, 0x0000000000000007, 0, 7⟩

/-- Concrete `VaultLpConfig` built on `concreteTypedWorld`. -/
def sampleVaultLpConfig : VaultLpConfig where
  w := concreteTypedWorld
  vaultProgId := sampleVaultProgId
  vaultKey := sampleVaultKey
  vaultAuthPda := sampleVaultAuthPda
  lpPflKey := sampleLpPflKey
  hProgNeSpl := by decide
  hVaultNeCore := by decide
  hVaultNeSpl := by decide
  hVaultNe2022 := by decide

private def memToBytes (n : Nat) (m : Ptr → UInt8) : ByteArray :=
  ByteArray.mk (Array.ofFn (fun i : Fin n => m (UInt64.ofNat i.val)))

private theorem memToBytes_size (n : Nat) (m : Ptr → UInt8) : (memToBytes n m).size = n := by
  simp only [memToBytes, ByteArray.size, Array.size_ofFn]

private theorem byteArrayRead_memToBytes {n i : Nat} {m : Ptr → UInt8} (h : i < n) :
    byteArrayRead (memToBytes n m) i = m (UInt64.ofNat i) := by
  unfold byteArrayRead
  have hSz : i < (memToBytes n m).size := (memToBytes_size n m).symm ▸ h
  simp only [hSz, ↓reduceDIte]
  exact Array.getElem_ofFn (h := (Array.size_ofFn (f := fun j : Fin n => m (UInt64.ofNat j.val))).symm ▸ h)

private theorem byteArrayReadU32_memToBytes {n off : Nat} {s : SvmState} (h : off + 4 ≤ n) :
    byteArrayReadU32 (memToBytes n s.mem) off = s.readU32 (UInt64.ofNat off) := by
  unfold byteArrayReadU32 SvmState.readU32
  rw [byteArrayRead_memToBytes (m := s.mem) (show off < n by omega),
    byteArrayRead_memToBytes (m := s.mem) (show off + 1 < n by omega),
    byteArrayRead_memToBytes (m := s.mem) (show off + 2 < n by omega),
    byteArrayRead_memToBytes (m := s.mem) (show off + 3 < n by omega),
    UInt64.ofNat_add, UInt64.ofNat_add, UInt64.ofNat_add]
  rfl

private theorem byteArrayReadU64_memToBytes {n off : Nat} {s : SvmState} (h : off + 8 ≤ n) :
    byteArrayReadU64 (memToBytes n s.mem) off = s.readU64 (UInt64.ofNat off) := by
  unfold byteArrayReadU64 SvmState.readU64
  rw [byteArrayReadU32_memToBytes (by omega), byteArrayReadU32_memToBytes (by omega), UInt64.ofNat_add]
  rfl

private theorem byteArrayReadPubkey_memToBytes {n off : Nat} {s : SvmState} (h : off + 32 ≤ n) :
    byteArrayReadPubkey (memToBytes n s.mem) off = readPubkey s (UInt64.ofNat off) := by
  unfold byteArrayReadPubkey readPubkey
  rw [byteArrayReadU64_memToBytes (by omega), byteArrayReadU64_memToBytes (by omega),
    byteArrayReadU64_memToBytes (by omega), byteArrayReadU64_memToBytes (by omega),
    UInt64.ofNat_add, UInt64.ofNat_add, UInt64.ofNat_add]
  rfl

private def samplePflState : SvmState :=
  let s0 := SvmState.empty.writeU32 PflOff.magic MAGIC_PORTFOLIO
  let s1 := writePubkey s0 PflOff.dex concreteTypedWorld.dexKey
  let s2 := writePubkey s1 PflOff.owner sampleVaultAuthPda
  s2.writeU64 PflOff.capital 1000000

private def sampleVaultState : SvmState :=
  (SvmState.empty.writeU32 PvOff.magic MAGIC_PVAULT).writeU64 PvOff.totalShares 1000000

private def sampleRecState : SvmState :=
  let s0 := SvmState.empty.writeU32 PvRecOff.magic MAGIC_PVREC
  let s1 := writePubkey s0 PvRecOff.vault sampleVaultKey
  let s2 := writePubkey s1 PvRecOff.owner sampleOtherLpOwner
  (s2.writeU64 PvRecOff.shares 400000).writeU64 PvRecOff.pendingWithdrawShares 50000

private def sampleLpPflAcct : ChainAcct :=
  ⟨sampleLpPflKey, concreteTypedWorld.progId, 1000000,
    memToBytes portfolioLayout.totalSize.toNat samplePflState.mem, false⟩

private def sampleVaultAcct : ChainAcct :=
  ⟨sampleVaultKey, sampleVaultProgId, 2000000,
    memToBytes PvOff.size.toNat sampleVaultState.mem, false⟩

private def sampleOtherRecAcct : ChainAcct :=
  ⟨sampleOtherRecKey, sampleVaultProgId, 500000,
    memToBytes PvRecOff.size.toNat sampleRecState.mem, false⟩

private def threeAcctDb (slot : UInt64) (a1 a2 a3 : ChainAcct)
    (hk1 : a1.key = sampleLpPflKey) (hk2 : a2.key = sampleVaultKey)
    (hk3 : a3.key = sampleOtherRecKey) : AccountDb where
  slot := slot
  accts := fun k =>
    if k = sampleLpPflKey then some a1
    else if k = sampleVaultKey then some a2
    else if k = sampleOtherRecKey then some a3
    else none
  keysConsistent := by
    intro k a h
    by_cases h1 : k = sampleLpPflKey
    · subst h1
      simp only [↓reduceIte] at h
      cases Option.some.inj h
      exact hk1
    · by_cases h2 : k = sampleVaultKey
      · subst h2
        simp only [h1, ↓reduceIte] at h
        cases Option.some.inj h
        exact hk2
      · by_cases h3 : k = sampleOtherRecKey
        · subst h3
          simp only [h1, h2, ↓reduceIte] at h
          cases Option.some.inj h
          exact hk3
        · simp only [h1, h2, h3, ↓reduceIte] at h
          cases h

private def sampleDb0 : AccountDb := threeAcctDb 10 sampleLpPflAcct sampleVaultAcct sampleOtherRecAcct rfl rfl rfl
private def sampleDb1 : AccountDb := { sampleDb0 with slot := 11 }
private def sampleDb2 : AccountDb :=
  threeAcctDb 12 { sampleLpPflAcct with lamports := 1000777 }
    { sampleVaultAcct with lamports := 2000111 } { sampleOtherRecAcct with lamports := 500555 } rfl rfl rfl

private theorem sample_pfl_open :
    OpenPortfolioAt sampleVaultLpConfig.w.progId sampleVaultLpConfig.w.dexKey
      sampleVaultLpConfig.vaultAuthPda sampleDb0 sampleVaultLpConfig.lpPflKey := by
  refine ⟨sampleLpPflAcct, by simp only [sampleDb0, threeAcctDb, sampleVaultLpConfig, ↓reduceIte],
    ⟨rfl, memToBytes_size .., ?_⟩, ?_, ?_⟩
  · change byteArrayReadU32 (memToBytes portfolioLayout.totalSize.toNat samplePflState.mem)
      PflOff.magic.toNat = MAGIC_PORTFOLIO
    rw [byteArrayReadU32_memToBytes (by decide)]
    decide
  · change byteArrayReadPubkey (memToBytes portfolioLayout.totalSize.toNat samplePflState.mem)
      PflOff.dex.toNat = concreteTypedWorld.dexKey
    rw [byteArrayReadPubkey_memToBytes (by decide)]
    decide
  · change byteArrayReadPubkey (memToBytes portfolioLayout.totalSize.toNat samplePflState.mem)
      PflOff.owner.toNat = sampleVaultAuthPda
    rw [byteArrayReadPubkey_memToBytes (by decide)]
    decide

private theorem sample_vault_live :
    VaultLiveAt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey sampleDb0 ∧
    vaultTotalShares sampleDb0 sampleVaultLpConfig.vaultKey = 1000000 := by
  have hNe : sampleVaultKey ≠ sampleLpPflKey := by decide
  have hLk : sampleDb0.accts sampleVaultKey = some sampleVaultAcct := by
    simp only [sampleDb0, threeAcctDb, hNe, ↓reduceIte]
  have hTot : vaultTotalShares sampleDb0 sampleVaultKey = 1000000 := by
    unfold vaultTotalShares Chain.acctOrEmpty
    rw [hLk]
    change (byteArrayReadU64 (memToBytes PvOff.size.toNat sampleVaultState.mem)
      PvOff.totalShares.toNat).toNat = 1000000
    rw [byteArrayReadU64_memToBytes (by decide)]
    decide
  refine ⟨⟨⟨sampleVaultAcct, hLk, rfl, memToBytes_size .., ?_⟩, hTot.symm ▸ (by decide)⟩, hTot⟩
  change byteArrayReadU32 (memToBytes PvOff.size.toNat sampleVaultState.mem) 0 = MAGIC_PVAULT
  rw [byteArrayReadU32_memToBytes (by decide)]
  decide

private theorem sample_rec_protected :
    ProtectedVaultReceipt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey
      sampleOtherRecKey sampleOtherLpOwner sampleDb0 := by
  have hNe1 : sampleOtherRecKey ≠ sampleLpPflKey := by decide
  have hNe2 : sampleOtherRecKey ≠ sampleVaultKey := by decide
  have hLk : sampleDb0.accts sampleOtherRecKey = some sampleOtherRecAcct := by
    simp only [sampleDb0, threeAcctDb, hNe1, hNe2, ↓reduceIte]
  have hRecSz : PvRecOff.owner.toNat + 32 ≤ sampleOtherRecAcct.data.size := by
    rw [show sampleOtherRecAcct.data.size = PvRecOff.size.toNat from memToBytes_size ..]
    decide
  refine ⟨⟨sampleOtherRecAcct, hLk, rfl, memToBytes_size .., ?_, ?_⟩,
    ⟨sampleOtherRecAcct, hLk, hRecSz, ?_⟩⟩
  · change byteArrayReadU32 (memToBytes PvRecOff.size.toNat sampleRecState.mem) 0 = MAGIC_PVREC
    rw [byteArrayReadU32_memToBytes (by decide)]
    decide
  · change byteArrayReadPubkey (memToBytes PvRecOff.size.toNat sampleRecState.mem)
      PvRecOff.vault.toNat = sampleVaultKey
    rw [byteArrayReadPubkey_memToBytes (by decide)]
    decide
  · change byteArrayReadPubkey (memToBytes PvRecOff.size.toNat sampleRecState.mem)
      PvRecOff.owner.toNat = sampleOtherLpOwner
    rw [byteArrayReadPubkey_memToBytes (by decide)]
    decide

private theorem sample_ext_step :
    AgaveExternalIxStep sampleExtProgId concreteTypedWorld.isOffCurve
      (fun k => k = concreteTypedWorld.vaultKey) concreteTypedWorld.allowedSigners
      sampleDb1 sampleDb2 := by
  refine ⟨by decide, ?_, ?_, fun h => absurd h (by decide)⟩
  · intro k a hLk _
    by_cases h1 : k = sampleLpPflKey
    · subst h1
      simp only [sampleDb1, sampleDb0, threeAcctDb, ↓reduceIte] at hLk
      cases Option.some.inj hLk
      exact ⟨1000777, by decide, by simp only [sampleDb2, threeAcctDb, ↓reduceIte]⟩
    · by_cases h2 : k = sampleVaultKey
      · subst h2
        simp only [sampleDb1, sampleDb0, threeAcctDb, h1, ↓reduceIte] at hLk
        cases Option.some.inj hLk
        exact ⟨2000111, by decide, by simp only [sampleDb2, threeAcctDb, h1, ↓reduceIte]⟩
      · by_cases h3 : k = sampleOtherRecKey
        · subst h3
          simp only [sampleDb1, sampleDb0, threeAcctDb, h1, h2, ↓reduceIte] at hLk
          cases Option.some.inj hLk
          exact ⟨500555, by decide, by simp only [sampleDb2, threeAcctDb, h1, h2, ↓reduceIte]⟩
        · simp only [sampleDb1, sampleDb0, threeAcctDb, h1, h2, h3, ↓reduceIte] at hLk
          cases hLk
  · intro targetProg k a' _ hPre hPost hOwn
    have hSameOwn : ∃ a, sampleDb1.accts k = some a ∧ a.owner = a'.owner := by
      by_cases h1 : k = sampleLpPflKey
      · subst h1
        simp only [sampleDb2, threeAcctDb, ↓reduceIte] at hPost
        cases Option.some.inj hPost
        exact ⟨sampleLpPflAcct, by simp only [sampleDb1, sampleDb0, threeAcctDb, ↓reduceIte], rfl⟩
      · by_cases h2 : k = sampleVaultKey
        · subst h2
          simp only [sampleDb2, threeAcctDb, h1, ↓reduceIte] at hPost
          cases Option.some.inj hPost
          exact ⟨sampleVaultAcct, by simp only [sampleDb1, sampleDb0, threeAcctDb, h1, ↓reduceIte], rfl⟩
        · by_cases h3 : k = sampleOtherRecKey
          · subst h3
            simp only [sampleDb2, threeAcctDb, h1, h2, ↓reduceIte] at hPost
            cases Option.some.inj hPost
            exact ⟨sampleOtherRecAcct,
              by simp only [sampleDb1, sampleDb0, threeAcctDb, h1, h2, ↓reduceIte], rfl⟩
          · simp only [sampleDb2, threeAcctDb, h1, h2, h3, ↓reduceIte] at hPost
            cases hPost
    obtain ⟨a, ha, hAOwn⟩ := hSameOwn
    rcases hPre with hN | ⟨a0, ha0, hNe⟩
    · rw [ha] at hN
      cases hN
    · cases Option.some.inj (ha.symm.trans ha0)
      exact absurd (hAOwn.trans hOwn) hNe

/-- Concrete 3-account `VaultLpHistory` (`tick` + `externalTx`) instantiating headline
`vault_lp_history_rule_bounded_ni` with live `OpenPortfolioAt`, live `VaultLiveAt`
(`vaultTotalShares = 1000000`), and `ProtectedVaultReceipt` (`shares = 400000`, `pending = 50000`). -/
theorem sample_vault_lp_history_nonvacuous :
    (∃ postPfl, sampleDb2.accts sampleVaultLpConfig.lpPflKey = some postPfl ∧
      OpenPortfolioAt sampleVaultLpConfig.w.progId sampleVaultLpConfig.w.dexKey
        sampleVaultLpConfig.vaultAuthPda sampleDb2 sampleVaultLpConfig.lpPflKey ∧
      VaultLpPortfolioTrace sampleVaultLpConfig sampleDb0 sampleLpPflAcct sampleDb2 postPfl) ∧
    VaultLiveAt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey sampleDb2 ∧
    (∃ postRec, sampleDb2.accts sampleOtherRecKey = some postRec ∧
      ProtectedVaultReceipt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey
        sampleOtherRecKey sampleOtherLpOwner sampleDb2 ∧
      vaultSharesOf sampleDb2 sampleOtherRecKey = 400000 ∧
      vaultPendingOf sampleDb2 sampleOtherRecKey = 50000) := by
  have hHist : VaultLpHistory sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner
      sampleDb0 sampleDb2 :=
    .snoc (.snoc (.refl sampleDb0) (.tick (c' := sampleDb1) (by decide) rfl))
      (.externalTx sampleExtProgId (by decide) (by decide) _ _ _ sample_ext_step)
  have hNe1 : sampleOtherRecKey ≠ sampleLpPflKey := by decide
  have hNe2 : sampleOtherRecKey ≠ sampleVaultKey := by decide
  have hPfl0 : sampleDb0.accts sampleVaultLpConfig.lpPflKey = some sampleLpPflAcct := by
    simp only [sampleDb0, threeAcctDb, sampleVaultLpConfig, ↓reduceIte]
  have hRec0 : sampleDb0.accts sampleOtherRecKey = some sampleOtherRecAcct := by
    simp only [sampleDb0, threeAcctDb, hNe1, hNe2, ↓reduceIte]
  obtain ⟨hPflOut, hLive2, ⟨postRec, hR2, _, _, hRec2, hSh2, hPend2⟩⟩ :=
    vault_lp_history_rule_bounded_ni hHist sample_pfl_open hPfl0 sample_vault_live.1
      sample_rec_protected hRec0
  have hSh0 : vaultSharesOf sampleDb0 sampleOtherRecKey = 400000 := by
    unfold vaultSharesOf Chain.acctOrEmpty
    rw [hRec0]
    change (byteArrayReadU64 (memToBytes PvRecOff.size.toNat sampleRecState.mem)
      PvRecOff.shares.toNat).toNat = 400000
    rw [byteArrayReadU64_memToBytes (by decide)]
    decide
  have hPend0 : vaultPendingOf sampleDb0 sampleOtherRecKey = 50000 := by
    unfold vaultPendingOf Chain.acctOrEmpty
    rw [hRec0]
    change (byteArrayReadU64 (memToBytes PvRecOff.size.toNat sampleRecState.mem)
      PvRecOff.pendingWithdrawShares.toNat).toNat = 50000
    rw [byteArrayReadU64_memToBytes (by decide)]
    decide
  exact ⟨hPflOut, hLive2, postRec, hR2, hRec2, hSh2.trans hSh0, hPend2.trans hPend0⟩

#print axioms sample_vault_lp_history_nonvacuous

end Percolator.Verify.TypedVaultLpNonVacuity

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpNonVacuity."
