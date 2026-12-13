import Percolator.Verify.TypedGenesisNonFlatBacking
import Percolator.Verify.TypedPoolBucketTrace

/-!
# SvmState-Level Genesis Backing Bridges for Pool and Vault Exits (Issue #136)

Lifts genesis/trace `AccountDb` backing bounds from `TypedGenesisNonFlatBacking` and
`TypedPoolBucketTrace` through `AcctViewSync` to the exact `SvmState` inequalities consumed by
`CorePoolCpiPremises` and `GeneralOp7TrailHyps`.
-/

namespace Percolator.Verify.TypedGenesisViewBacking

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedChainSums
open Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedVaultWithdrawExists
open Percolator.Verify.TypedGenesisNonFlatBacking Percolator.Verify.TypedPoolBucketTrace

/-- The four Core/SPL backing inequalities of `CorePoolCpiPremises` at `s`. -/
abbrev CorePoolBacking (kind : UInt8) (s : SvmState)
    (dex mkt vault : AccountView) (payout : UInt64) : Prop :=
  payout.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + poolCashOff kind)).toNat ∧
  payout.toNat ≤ (s.readU64 (AccountView.dataPtr dex +
    (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer))).toNat ∧
  payout.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat ∧
  payout.toNat ≤ (splBalance s vault).toNat

/-- Helper: `s.readU64 (mkt.dataPtr + poolCashOff kind)` equals `poolCredit kind m`. -/
theorem sync_mkt_poolCash {db : AccountDb} {s : SvmState} {mkt : AccountView}
    {mktKey : Pubkey} {m : ChainAcct} {kind : UInt8}
    (sMkt : AcctViewSync db s mkt mktKey m) (mSz : m.data.size = Market.size.toNat) :
    (s.readU64 (mkt.dataPtr + poolCashOff kind)).toNat = poolCredit kind m := by
  unfold poolCashOff poolCredit
  cases h0 : (kind == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg UInt64.toNat (sMkt.readU64 (off := MktOff.buffer) (mSz.symm ▸ (by decide)))
  · simp only [↓reduceIte]
    exact congrArg UInt64.toNat (sMkt.readU64 (off := MktOff.insurance) (mSz.symm ▸ (by decide)))

/-- Helper: `s.readU64 (dex.dataPtr + poolTotalOff)` equals `dexPoolTotal kind (dexOf d)`. -/
theorem sync_dex_poolTotal {db : AccountDb} {s : SvmState} {dex : AccountView}
    {dexKey : Pubkey} {d : ChainAcct} {kind : UInt8}
    (sDex : AcctViewSync db s dex dexKey d) (dSz : d.data.size = Dex.size.toNat) :
    (s.readU64 (dex.dataPtr +
      (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer))).toNat =
      dexPoolTotal kind (dexOf d) := by
  unfold dexPoolTotal
  cases h0 : (kind == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg UInt64.toNat (sDex.readU64 (off := DexOff.totalBuffer) (by
      have h1 : DexOff.totalBuffer.toNat = 128 := rfl
      have h2 : Dex.size.toNat = 136 := rfl
      omega))
  · simp only [↓reduceIte]
    exact congrArg UInt64.toNat (sDex.readU64 (off := DexOff.totalInsurance) (by
      have h1 : DexOff.totalInsurance.toNat = 104 := rfl
      have h2 : Dex.size.toNat = 136 := rfl
      omega))

/-- Unconditionally discharge all four `CorePoolBacking` inequalities (`cashGe`, `totGe`, `vBalGe`,
    and `debit`) from clean `InitDex` genesis, `VaultScopedTrace`, `WdGuards`, and `AcctViewSync`. -/
theorem corePoolBacking_from_genesis (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer mktKey : Pubkey} {kind : UInt8}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace)
    {s : SvmState} {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins payout : UInt64} {d m vlt : ChainAcct}
    (sDex : AcctViewSync cN s dex w.dexKey d) (sMkt : AcctViewSync cN s mkt mktKey m)
    (sVlt : AcctViewSync cN s vault w.vaultKey vlt)
    (hMkt : IsMktAcct w.progId m ∧ (mktOf m).dex = w.dexKey)
    (g : WdGuards s pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix)
    (mktCash : s.readU64 (mkt.dataPtr + poolCashOff kind) = ins)
    (hPay : payout.toNat = wdPayNat s ix pool.dataPtr receipt.dataPtr ins) :
    CorePoolBacking kind s dex mkt vault payout := by
  have hCashS : payout.toNat ≤ (s.readU64 (mkt.dataPtr + poolCashOff kind)).toNat := by
    rw [hPay, mktCash]
    exact wdPayNat_le_ins g
  have hCashM : payout.toNat ≤ poolCredit kind m :=
    (sync_mkt_poolCash sMkt hMkt.1.2.1) ▸ hCashS
  obtain ⟨hVb, hSpl, hDex, -, hVltSpl, -, -, -⟩ :=
    market_vault_backing_from_genesis w genesis step scope sDex.lookup sMkt.lookup sVlt.lookup
      hMkt hCashM
  have bucket := programAgaveTrace_poolBucketSum_from_genesis w kind genesis step scope
  have hTotM : payout.toNat ≤ dexPoolTotal kind (dexOf d) := by
    have le := bucket.market_le_dexTotal ⟨sMkt.lookup, hMkt⟩
    simp only [Chain.acctOrEmpty, sDex.lookup] at le
    exact Nat.le_trans hCashM le
  have dSz := hDex.2.1
  have hVbRd : s.readU64 (dex.dataPtr + DexOff.vaultBalance) = (dexOf d).vaultBalance :=
    sDex.readU64 (off := DexOff.vaultBalance) (by
      have h1 : DexOff.vaultBalance.toNat = 88 := rfl
      have h2 : Dex.size.toNat = 136 := rfl
      omega)
  have hTotRd := sync_dex_poolTotal sDex dSz (kind := kind)
  have hSplRd : splBalance s vault = vlt.splAmount :=
    sVlt.splBalance (by
      have h1 := hVltSpl.2.1
      omega)
  exact ⟨hCashS, hTotRd.symm ▸ hTotM, hVbRd.symm ▸ hVb, hSplRd.symm ▸ hSpl⟩

/-- The three DEX/vault/SPL backing inequalities of `GeneralOp7TrailHyps`. -/
abbrev VaultOp7Backing (s : SvmState) (a : Accs) (amount : UInt64) : Prop :=
  amount.toNat ≤ (s.readU64 (a.dex.dataPtr + DexOff.totalCapital)).toNat ∧
  amount.toNat ≤ (s.readU64 (a.dex.dataPtr + DexOff.vaultBalance)).toNat ∧
  amount.toNat ≤ (splBalance s a.dexVault).toNat

/-- Discharge `GeneralOp7TrailHyps.totalCapital`, `vaultBalance`, and `spl.debit` from genesis. -/
theorem vaultOp7Backing_from_genesis (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer pflKey : Pubkey}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace)
    {s : SvmState} {a : Accs} {d f vlt : ChainAcct} {amount : UInt64}
    (sDex : AcctViewSync cN s a.dex w.dexKey d)
    (sPfl : AcctViewSync cN s a.vaultPfl pflKey f)
    (sVlt : AcctViewSync cN s a.dexVault w.vaultKey vlt)
    (hPfl : IsPflAcct w.progId f ∧ (pflOf f).dex = w.dexKey)
    (capGe : amount.toNat ≤ (s.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat) :
    VaultOp7Backing s a amount := by
  have fSz := hPfl.1.2.1
  have hCapRd : s.readU64 (a.vaultPfl.dataPtr + PflOff.capital) = (pflOf f).capital :=
    sPfl.readU64 (off := PflOff.capital) (by
      have h1 : PflOff.capital.toNat = 88 := rfl
      have h2 : portfolioLayout.totalSize.toNat = 976 := rfl
      omega)
  obtain ⟨hTc, hVb, hSpl, hDex, -, hVltSpl, -, -, -⟩ :=
    portfolio_backing_from_genesis w genesis step scope sDex.lookup sPfl.lookup sVlt.lookup
      hPfl (hCapRd ▸ capGe)
  have dSz := hDex.2.1
  have hTcRd : s.readU64 (a.dex.dataPtr + DexOff.totalCapital) = (dexOf d).totalCapital :=
    sDex.readU64 (off := DexOff.totalCapital) (by
      have h1 : DexOff.totalCapital.toNat = 96 := rfl
      have h2 : Dex.size.toNat = 136 := rfl
      omega)
  have hVbRd : s.readU64 (a.dex.dataPtr + DexOff.vaultBalance) = (dexOf d).vaultBalance :=
    sDex.readU64 (off := DexOff.vaultBalance) (by
      have h1 : DexOff.vaultBalance.toNat = 88 := rfl
      have h2 : Dex.size.toNat = 136 := rfl
      omega)
  have hSplRd : splBalance s a.dexVault = vlt.splAmount :=
    sVlt.splBalance (by
      have h1 := hVltSpl.2.1
      omega)
  exact ⟨hTcRd.symm ▸ hTc, hVbRd.symm ▸ hVb, hSplRd.symm ▸ hSpl⟩

#print axioms corePoolBacking_from_genesis
#print axioms vaultOp7Backing_from_genesis

end Percolator.Verify.TypedGenesisViewBacking

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGenesisViewBacking."
