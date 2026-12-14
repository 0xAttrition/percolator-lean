import Percolator.Verify.TypedVaultLpHistory

/-!
Shared concrete multi-account `AccountDb` fixture for Issue #131 non-vacuity witnesses
(Astra 6.3 Findings #1, #2, #4, #6).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpWitnessFixture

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
def sampleUser2Key : Pubkey := ⟨0x55534552325f4f57, 0x4e45520000000008, 0, 8⟩
def sampleUser2RecKey : Pubkey := ⟨0x55534552325f5245, 0x4354000000000009, 0, 9⟩
def sampleUser2TokKey : Pubkey := ⟨0x55534552325f544f, 0x4b0000000000000a, 0, 10⟩
def sampleMintKey : Pubkey := ⟨0x51554f54455f4d49, 0x4e5400000000000b, 0, 11⟩
def sampleDexVaultKey : Pubkey := ⟨0x4445585f5641554c, 0x540000000000000c, 0, 12⟩
def sampleMatcherProgId : Pubkey := ⟨0x414d4d5f50524f47, 0x000000000000000d, 0, 13⟩
def sampleAmmCtxKey : Pubkey := ⟨0x414d4d5f43545800, 0x000000000000000e, 0, 14⟩
def samplePayerKey : Pubkey := ⟨0x50415945525f4b45, 0x590000000000000f, 0, 15⟩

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

def wWord (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
    u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]

def wZeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)
def wPub (k : Pubkey) : ByteArray := wWord k.w0 ++ wWord k.w1 ++ wWord k.w2 ++ wWord k.w3
def wAcct (key owner : Pubkey) (lam : UInt64) (data : ByteArray) : ChainAcct :=
  ⟨key, owner, lam, data, false⟩

/-- 304-byte live `PercolatorVault`: `allowedCount = 1`, `allowedMarkets = [1]`,
`totalShares = 1000000`, `withdrawDelaySlots = 0`, `totalPendingShares = 100000`. -/
def sampleVaultData : ByteArray :=
  wWord (MAGIC_PVAULT.toUInt64 ||| ((1 : UInt64) <<< 40)) ++
    wPub concreteTypedWorld.progId ++ wPub concreteTypedWorld.dexKey ++ wPub sampleLpPflKey ++
    wZeros 32 ++ wWord 0 ++ wWord 0 ++ wWord 1000000 ++ wWord 0 ++
    wPub sampleMatcherProgId ++ wWord 1 ++ wZeros 56 ++
    wWord 0 ++ wWord 1000000 ++ wWord 0 ++ wWord 0 ++ wWord 100000

/-- 976-byte open `PortfolioHeader` (`capital = 1000000`, `totalIm = 0`, `matcherCtx = 0`). -/
def samplePflData : ByteArray :=
  wWord MAGIC_PORTFOLIO.toUInt64 ++ wWord 1 ++ wWord 0 ++
    wPub concreteTypedWorld.dexKey ++ wPub sampleVaultAuthPda ++
    wWord 1000000 ++ wWord 0 ++ wWord 0 ++ wZeros 32 ++ wZeros 832

/-- 136-byte live `Dex` (`decimals = 6`, `vaultBalance = 1000000`, `totalCapital = 1000000`). -/
def sampleDexData : ByteArray :=
  wWord (MAGIC_DEX.toUInt64 ||| ((6 : UInt64) <<< 48)) ++
    wPub sampleMintKey ++ wPub sampleDexVaultKey ++
    wWord 1 ++ wWord 2 ++ wWord 1000000 ++ wWord 1000000 ++ wZeros 32

/-- 152-byte protected receipt for `sampleOtherLpOwner` (`shares = 400000`, `pending = 50000`). -/
def sampleOtherRecData : ByteArray :=
  wWord MAGIC_PVREC.toUInt64 ++ wPub sampleVaultKey ++ wPub sampleOtherLpOwner ++
    wWord 400000 ++ wWord 0 ++ wWord 50000 ++ wZeros 56

/-- 152-byte active receipt for `sampleUser2Key` (`shares = 400000`, `pending = 50000`). -/
def sampleUser2RecData : ByteArray :=
  wWord MAGIC_PVREC.toUInt64 ++ wPub sampleVaultKey ++ wPub sampleUser2Key ++
    wWord 400000 ++ wWord 0 ++ wWord 50000 ++ wZeros 56

/-- 1856-byte live `OracleAmmMatcher` context (`paused = 0`, `allowedCount = 1`, `feedType = 1`,
`maxFeedAge = 60`, `maxConfBps = 100`, `baseSpreadBps = 10`, `confMultBps = 10000`,
`maxUtilBps = 10000`). -/
def sampleAmmCtxData : ByteArray :=
  wWord MAGIC_MRET.toUInt64 ++ wZeros 72 ++
    wPub sampleLpPflKey ++ wPub concreteTypedWorld.dexKey ++
    wWord 10 ++ wWord 5 ++ wWord 5 ++ wWord ((1 : UInt64) <<< 8) ++
    wWord 1 ++ wZeros 56 ++ wWord 0 ++ wWord 10000 ++ wWord 10000 ++ wZeros 8 ++
    wPub concreteTypedWorld.progId ++ wZeros 80 ++
    wWord 1 ++ wZeros 16 ++ wWord 60 ++ wWord 100 ++ wZeros 1432

def wTokData (mint owner : Pubkey) (amt : UInt64) : ByteArray :=
  wPub mint ++ wPub owner ++ wWord amt ++ wZeros 36 ++ ByteArray.mk #[1] ++ wZeros 56

def sampleMintData : ByteArray :=
  wZeros 44 ++ ByteArray.mk #[6, 1] ++ wZeros 36

def sampleLpPflAcct : ChainAcct := wAcct sampleLpPflKey concreteTypedWorld.progId 1000000 samplePflData
def sampleVaultAcct : ChainAcct := wAcct sampleVaultKey sampleVaultProgId 2000000 sampleVaultData
def sampleOtherRecAcct : ChainAcct := wAcct sampleOtherRecKey sampleVaultProgId 500000 sampleOtherRecData
def sampleUser2RecAcct : ChainAcct := wAcct sampleUser2RecKey sampleVaultProgId 500000 sampleUser2RecData
def sampleDexAcct : ChainAcct := wAcct concreteTypedWorld.dexKey concreteTypedWorld.progId 1000000 sampleDexData
def sampleUser2Acct : ChainAcct := wAcct sampleUser2Key systemProgId 1000000 .empty
def sampleUser2TokAcct : ChainAcct :=
  wAcct sampleUser2TokKey splTokenProgId 1000000 (wTokData sampleMintKey sampleUser2Key 500000)
def sampleMintAcct : ChainAcct := wAcct sampleMintKey splTokenProgId 1000000 sampleMintData
def sampleDexVaultAcct : ChainAcct :=
  wAcct sampleDexVaultKey splTokenProgId 1000000 (wTokData sampleMintKey sampleDexVaultKey 1000000)
def sampleVaultAuthAcct : ChainAcct := wAcct sampleVaultAuthPda systemProgId 1000000 .empty
def sampleTokProgAcct : ChainAcct := ⟨splTokenProgId, systemProgId, 1000000, .empty, true⟩
def sampleCoreProgAcct : ChainAcct := ⟨concreteTypedWorld.progId, systemProgId, 1000000, .empty, true⟩
def sampleAmmCtxAcct : ChainAcct := wAcct sampleAmmCtxKey sampleMatcherProgId 1000000 sampleAmmCtxData
def samplePayerAcct : ChainAcct := wAcct samplePayerKey systemProgId 1000000 .empty

def sampleAccts0 : List ChainAcct :=
  [sampleLpPflAcct, sampleVaultAcct, sampleOtherRecAcct, sampleUser2RecAcct, sampleDexAcct,
    sampleUser2Acct, sampleUser2TokAcct, sampleMintAcct, sampleDexVaultAcct, sampleVaultAuthAcct,
    sampleTokProgAcct, sampleCoreProgAcct, sampleAmmCtxAcct, samplePayerAcct]

def sampleDb0 : AccountDb where
  slot := 10
  accts := fun k => sampleAccts0.find? (fun a => a.key == k)
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

theorem sample_pfl_lk : sampleDb0.accts sampleLpPflKey = some sampleLpPflAcct := by
  change sampleAccts0.find? (fun a => a.key == sampleLpPflKey) = some sampleLpPflAcct
  unfold sampleAccts0
  apply List.find?_cons_of_pos
  decide +kernel

theorem sample_vault_lk : sampleDb0.accts sampleVaultKey = some sampleVaultAcct := by
  change sampleAccts0.find? (fun a => a.key == sampleVaultKey) = some sampleVaultAcct
  unfold sampleAccts0
  rw [List.find?_cons_of_neg (by decide +kernel)]
  apply List.find?_cons_of_pos
  decide +kernel

theorem sample_otherRec_lk : sampleDb0.accts sampleOtherRecKey = some sampleOtherRecAcct := by
  change sampleAccts0.find? (fun a => a.key == sampleOtherRecKey) = some sampleOtherRecAcct
  unfold sampleAccts0
  rw [List.find?_cons_of_neg (by decide +kernel), List.find?_cons_of_neg (by decide +kernel)]
  apply List.find?_cons_of_pos
  decide +kernel

theorem sample_pfl_open :
    OpenPortfolioAt sampleVaultLpConfig.w.progId sampleVaultLpConfig.w.dexKey
      sampleVaultLpConfig.vaultAuthPda sampleDb0 sampleVaultLpConfig.lpPflKey := by
  refine ⟨sampleLpPflAcct, sample_pfl_lk, ⟨rfl, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩

theorem sample_vault_live :
    VaultLiveAt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey sampleDb0 ∧
    vaultTotalShares sampleDb0 sampleVaultLpConfig.vaultKey = 1000000 := by
  have hTot : vaultTotalShares sampleDb0 sampleVaultKey = 1000000 := by
    unfold vaultTotalShares Chain.acctOrEmpty
    rw [sample_vault_lk]
    decide +kernel
  exact ⟨⟨⟨sampleVaultAcct, sample_vault_lk, rfl, by decide +kernel, by decide +kernel⟩,
    hTot.symm ▸ (by decide)⟩, hTot⟩

theorem sample_rec_protected :
    ProtectedVaultReceipt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey
      sampleOtherRecKey sampleOtherLpOwner sampleDb0 := by
  refine ⟨⟨sampleOtherRecAcct, sample_otherRec_lk, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel⟩, ⟨sampleOtherRecAcct, sample_otherRec_lk, by decide +kernel, by decide +kernel⟩⟩

/-- Helper turning a kernel-checked `Bool` success witness into `∃ t, run = .ok () t`. -/
theorem of_svm_ok {x : SvmStep Unit}
    (h : (match x with | .ok () _ => true | .err _ _ => false) = true) :
    ∃ t, x = .ok () t := by
  cases x with
  | ok u t =>
    cases u
    exact ⟨t, rfl⟩
  | err _ _ => cases h

/-- Helper turning a kernel-checked `pvWithdrawPreCpi` + `hwCpi` witness with exact `payout` into
concrete intermediate and post-states. -/
theorem of_withdraw_pre_cpi {s0 : SvmState} {p : UInt64}
    (h : (match TypedVaultLpWithdrawPre.pvWithdrawPreCpi ACC_MEM_LO s0 with
      | .ok (a, pay, mk, nm) u =>
        pay == p && match TypedVaultWithdrawExists.hwCpi a pay mk nm u with
          | .ok () _ => true | .err _ _ => false
      | .err _ _ => false) = true) :
    ∃ a mk nm u t,
      TypedVaultLpWithdrawPre.pvWithdrawPreCpi ACC_MEM_LO s0 = .ok (a, p, mk, nm) u ∧
      TypedVaultWithdrawExists.hwCpi a p mk nm u = .ok () t := by
  cases hPre : TypedVaultLpWithdrawPre.pvWithdrawPreCpi ACC_MEM_LO s0 with
  | err _ _ =>
    rw [hPre] at h
    cases h
  | ok r u =>
    rcases r with ⟨a, pay, mk, nm⟩
    rw [hPre] at h
    simp only [Bool.and_eq_true] at h
    have hEq : pay = p := beq_iff_eq.mp h.1
    subst hEq
    obtain ⟨t, hCpi⟩ := of_svm_ok h.2
    exact ⟨a, mk, nm, u, t, rfl, hCpi⟩

private theorem txAccSpecsAux_congr {c1 c2 : Chain} {allMetas : List TxAccMeta}
    {signers : List Pubkey} {sRev : List Pubkey} {ms : List TxAccMeta}
    (hEq : ∀ m ∈ ms, c1.accts m.key = c2.accts m.key) :
    txAccSpecsAux c1 allMetas signers sRev ms = txAccSpecsAux c2 allMetas signers sRev ms := by
  induction ms generalizing sRev with
  | nil => rfl
  | cons m rest ih =>
    unfold txAccSpecsAux
    have hm : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := by
      unfold Chain.acctOrEmpty
      rw [hEq m (List.Mem.head _)]
    rw [hm, ih (fun x hx => hEq x (List.Mem.tail _ hx))]

private theorem readAccsMem_congr {c1 c2 : Chain} {rel : Nat}
    {pairs : List (TxAccMeta × SerializedAccSpec)}
    (hEq : ∀ p ∈ pairs, c1.accts p.1.key = c2.accts p.1.key) :
    readAccsMem c1 rel pairs = readAccsMem c2 rel pairs := by
  induction pairs generalizing rel with
  | nil => rfl
  | cons p rest ih =>
    unfold readAccsMem
    have hp : c1.acctOrEmpty p.1.key = c2.acctOrEmpty p.1.key := by
      unfold Chain.acctOrEmpty
      rw [hEq p (List.Mem.head _)]
    rw [hp, ih (fun x hx => hEq x (List.Mem.tail _ hx))]

/-- When `commitTx c0 pvMetas pvSigners tPv` agrees with `c0` on every account in `coreMetas`,
`serializeTx` and `AgaveTxBounds` on the committed state equal those on `c0` directly! -/
theorem serializeTx_commit_eq {c0 : Chain} {pvMetas coreMetas : List TxAccMeta}
    {pvSigners coreSigners : List Pubkey} {tPv : SvmState} {coreIx : ByteArray} {progId : Pubkey}
    (hEq : ∀ m ∈ coreMetas, (commitTx c0 pvMetas pvSigners tPv).accts m.key = c0.accts m.key) :
    let c1 := commitTx c0 pvMetas pvSigners tPv
    serializeTx c1 coreMetas coreSigners coreIx progId =
      serializeTx c0 coreMetas coreSigners coreIx progId ∧
    (AgaveTxBounds c0 coreMetas coreSigners coreIx →
      AgaveTxBounds c1 coreMetas coreSigners coreIx) := by
  have hSp : txAccSpecs (commitTx c0 pvMetas pvSigners tPv) coreMetas coreSigners =
      txAccSpecs c0 coreMetas coreSigners :=
    txAccSpecsAux_congr hEq
  have hMem : serializeMem (commitTx c0 pvMetas pvSigners tPv) coreMetas coreSigners coreIx progId =
      serializeMem c0 coreMetas coreSigners coreIx progId := by
    funext addr
    unfold serializeMem
    dsimp only
    rw [hSp]
    have hRd : readAccsMem (commitTx c0 pvMetas pvSigners tPv)
        (addr.toNat - ACC_MEM_LO.toNat - 8) (coreMetas.zip (txAccSpecs c0 coreMetas coreSigners)) =
        readAccsMem c0 (addr.toNat - ACC_MEM_LO.toNat - 8)
          (coreMetas.zip (txAccSpecs c0 coreMetas coreSigners)) :=
      readAccsMem_congr (fun p hp => hEq p.1 (List.of_mem_zip hp).1)
    rw [hRd]
  refine ⟨?_, ?_⟩
  · unfold serializeTx
    rw [hMem, hSp]
    rfl
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun m hm => ?_, hSp.symm ▸ h3⟩
    have hmEq : (commitTx c0 pvMetas pvSigners tPv).acctOrEmpty m.key = c0.acctOrEmpty m.key := by
      unfold Chain.acctOrEmpty
      rw [hEq m hm]
    rw [hmEq]
    exact h2 m hm

#print axioms sample_pfl_open
#print axioms sample_vault_live
#print axioms sample_rec_protected
#print axioms of_svm_ok
#print axioms of_withdraw_pre_cpi

end Percolator.Verify.TypedVaultLpWitnessFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpWitnessFixture."
