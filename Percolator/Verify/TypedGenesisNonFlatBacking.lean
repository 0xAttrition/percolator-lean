import Percolator.Verify.TypedMarketSumsTrace
import Percolator.Verify.TypedCoreCpiDischarge
import Percolator.Verify.TypedVaultOpenTrailGeneral

/-!
# Genesis and Trace Vault Backing for Non-Flat Exits (Issue #136)

Derives DEX capital/bucket/vault-balance and SPL vault backing premises from
`TypedChainGlobalInvAt`, `PortfolioSums`, `MarketSums`, and `PoolBucketSum`.
-/

namespace Percolator.Verify.TypedGenesisNonFlatBacking

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedChainSums
open Percolator.Verify.TypedCoreCpiDischarge Percolator.Verify.TypedInsWithdrawExists
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultOpenTrailGeneral

/-- Byte-exact agreement between `db.accts k = some acct` and a serialized `AccountView`. -/
structure AcctViewSync (db : AccountDb) (s : SvmState) (v : AccountView)
    (k : Pubkey) (acct : ChainAcct) : Prop where
  lookup : db.accts k = some acct
  keyEq : accKey s v = k
  ownerEq : accOwner s v = acct.owner
  lenEq : s.readU64 (v + ABI.accDataLenOffset) = UInt64.ofNat acct.data.size
  dataFit : v.dataPtr.toNat + acct.data.size ≤ 2 ^ 64
  dataEq : ∀ i : Nat, i < acct.data.size →
    s.mem (v.dataPtr + UInt64.ofNat i) = byteArrayRead acct.data i

theorem AcctViewSync.readU8 {db : AccountDb} {s : SvmState} {v : AccountView}
    {k : Pubkey} {acct : ChainAcct} (h : AcctViewSync db s v k acct)
    {off : UInt64} (fit : off.toNat < acct.data.size) :
    s.mem (v.dataPtr + off) = byteArrayRead acct.data off.toNat := by
  simpa only [UInt64.ofNat_toNat] using h.dataEq off.toNat fit

private theorem add_ofNat_u64 {base off : UInt64} {n j : Nat}
    (hfit : base.toNat + n ≤ 2 ^ 64) (hj : off.toNat + j < n) :
    base + off + UInt64.ofNat j = base + UInt64.ofNat (off.toNat + j) := by
  apply UInt64.toNat_inj.mp
  have h1 : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  rw [u64_add_ofNat_toNat_noWrap (by omega), h1, u64_add_ofNat_toNat_noWrap (by omega)]
  omega

theorem AcctViewSync.readU32 {db : AccountDb} {s : SvmState} {v : AccountView}
    {k : Pubkey} {acct : ChainAcct} (h : AcctViewSync db s v k acct)
    {off : UInt64} (fit : off.toNat + 4 ≤ acct.data.size) :
    s.readU32 (v.dataPtr + off) = byteArrayReadU32 acct.data off.toNat := by
  have b (j : Nat) (hj : j < 4) :
      s.mem (v.dataPtr + off + UInt64.ofNat j) = byteArrayRead acct.data (off.toNat + j) := by
    rw [add_ofNat_u64 h.dataFit (by omega)]
    exact h.dataEq (off.toNat + j) (by omega)
  have b0 : s.mem (v.dataPtr + off) = byteArrayRead acct.data off.toNat := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] using b 0 (by decide)
  have b1 : s.mem (v.dataPtr + off + 1) = byteArrayRead acct.data (off.toNat + 1) := b 1 (by decide)
  have b2 : s.mem (v.dataPtr + off + 2) = byteArrayRead acct.data (off.toNat + 2) := b 2 (by decide)
  have b3 : s.mem (v.dataPtr + off + 3) = byteArrayRead acct.data (off.toNat + 3) := b 3 (by decide)
  unfold SvmState.readU32 byteArrayReadU32
  rw [b0, b1, b2, b3]

theorem AcctViewSync.readU64 {db : AccountDb} {s : SvmState} {v : AccountView}
    {k : Pubkey} {acct : ChainAcct} (h : AcctViewSync db s v k acct)
    {off : UInt64} (fit : off.toNat + 8 ≤ acct.data.size) :
    s.readU64 (v.dataPtr + off) = byteArrayReadU64 acct.data off.toNat := by
  have lo := h.readU32 (off := off) (by omega)
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hfit := h.dataFit
  have o4 : (off + 4).toNat = off.toNat + 4 := u64_add_toNat_noWrap (by omega)
  have eq4 : v.dataPtr + off + 4 = v.dataPtr + (off + 4) := by
    have e := add_ofNat_u64 h.dataFit (off := off) (n := acct.data.size) (j := 4) (by omega)
    change v.dataPtr + off + 4 = _ at e
    rw [e, ← o4, UInt64.ofNat_toNat]
  have hi : s.readU32 (v.dataPtr + off + 4) = byteArrayReadU32 acct.data (off.toNat + 4) := by
    rw [eq4, h.readU32 (off := off + 4) (by omega), o4]
  unfold SvmState.readU64 byteArrayReadU64
  rw [lo, hi]

theorem AcctViewSync.readPubkey {db : AccountDb} {s : SvmState} {v : AccountView}
    {k : Pubkey} {acct : ChainAcct} (h : AcctViewSync db s v k acct)
    {off : UInt64} (fit : off.toNat + 32 ≤ acct.data.size) :
    readPubkey s (v.dataPtr + off) = byteArrayReadPubkey acct.data off.toNat := by
  have hfit := h.dataFit
  have w (m : Nat) (hm : m < 4) :
      s.readU64 (v.dataPtr + off + UInt64.ofNat (8 * m)) =
        byteArrayReadU64 acct.data (off.toNat + 8 * m) := by
    have om : (off + UInt64.ofNat (8 * m)).toNat = off.toNat + 8 * m :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have eqM : v.dataPtr + off + UInt64.ofNat (8 * m) = v.dataPtr + (off + UInt64.ofNat (8 * m)) := by
      have e := add_ofNat_u64 h.dataFit (off := off) (n := acct.data.size) (j := 8 * m) (by omega)
      rw [e, ← om, UInt64.ofNat_toNat]
    rw [eqM, h.readU64 (off := off + UInt64.ofNat (8 * m)) (by omega), om]
  have w0 : s.readU64 (v.dataPtr + off) = byteArrayReadU64 acct.data off.toNat := by
    simpa only [Nat.mul_zero, show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] using w 0 (by decide)
  have w1 : s.readU64 (v.dataPtr + off + 8) = byteArrayReadU64 acct.data (off.toNat + 8) := w 1 (by decide)
  have w2 : s.readU64 (v.dataPtr + off + 16) = byteArrayReadU64 acct.data (off.toNat + 16) := w 2 (by decide)
  have w3 : s.readU64 (v.dataPtr + off + 24) = byteArrayReadU64 acct.data (off.toNat + 24) := w 3 (by decide)
  unfold _root_.LeanSVM.Verify.readPubkey byteArrayReadPubkey
  rw [w0, w1, w2, w3]

theorem AcctViewSync.splBalance {db : AccountDb} {s : SvmState} {v : AccountView}
    {k : Pubkey} {acct : ChainAcct} (h : AcctViewSync db s v k acct)
    (sz : 72 ≤ acct.data.size) :
    LeanSVM.Verify.splBalance s v = acct.splAmount :=
  h.readU64 (off := 64) (by
    have h64 : (64 : UInt64).toNat = 64 := rfl
    omega)

/-- Any non-duplicate slot serialized by `TxSlotBundle` is byte-synced with `Chain`. -/
theorem acctViewSync_of_txSlotBundle {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas sg ix pid n)
    (i : Fin n) (nd : b.nonDup i = true) {a : ChainAcct} (ha : c.accts (b.key i) = some a) :
    AcctViewSync c b.sPre (b.slotPtr i.val) (b.key i) a := by
  have info := b.slot_info nd
  have eqA : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
  have nw := info.2.1
  rw [eqA] at nw
  have dp := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  exact ⟨ha, info.2.2.2.1, eqA ▸ info.2.2.2.2.1, eqA ▸ info.2.2.2.2.2.2.1, by omega,
    fun j hj => by simpa only [eqA] using info.2.2.2.2.2.2.2.2.2 j (eqA.symm ▸ hj)⟩

/-- Endpoint portfolio backing from `w.Inv` and `PortfolioSums`. -/
theorem portfolio_backing_of_sums {w : TypedWorld} {db : AccountDb}
    {pflKey : Pubkey} {d f vlt : ChainAcct} {amount : Nat}
    (inv : w.Inv db) (sums : PortfolioSums w.progId db w.dexKey)
    (hd : db.accts w.dexKey = some d) (hf : db.accts pflKey = some f)
    (hvlt : db.accts w.vaultKey = some vlt)
    (hPfl : IsPflAcct w.progId f ∧ (pflOf f).dex = w.dexKey)
    (capGe : amount ≤ (pflOf f).capital.toNat) :
    amount ≤ (dexOf d).totalCapital.toNat ∧
    amount ≤ (dexOf d).vaultBalance.toNat ∧
    amount ≤ vlt.splAmount.toNat ∧
    IsDexAcct w.progId d ∧ (dexOf d).vaultPda = w.vaultKey ∧
    vlt.isInitSplTokenV1 ∧ vlt.splMint = (dexOf d).quoteMint ∧
    vlt.splOwner = w.vaultKey ∧ vlt.splDelegateOpt = 0 := by
  have hCap := sums.portfolio_le_totalCapital ⟨hf, hPfl⟩
  obtain ⟨dA, vA, hdA, hDex, hVault, hBk, hvA, hSpl, hMint, hOwn, hDel, hBacked, _, _⟩ := inv
  cases Option.some.inj (hd.symm.trans hdA)
  cases Option.some.inj (hvlt.symm.trans hvA)
  simp only [Chain.acctOrEmpty, hd, portfolioCredit, DexBucketsConserved] at hCap hBk
  exact ⟨by omega, by omega, by omega, hDex, hVault, hSpl, hMint, hOwn, hDel⟩

/-- Unconditional portfolio backing from clean `InitDex` genesis along any scoped trace. -/
theorem portfolio_backing_from_genesis (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer pflKey : Pubkey}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace)
    {d f vlt : ChainAcct} {amount : Nat}
    (hd : cN.accts w.dexKey = some d) (hf : cN.accts pflKey = some f)
    (hvlt : cN.accts w.vaultKey = some vlt)
    (hPfl : IsPflAcct w.progId f ∧ (pflOf f).dex = w.dexKey)
    (capGe : amount ≤ (pflOf f).capital.toNat) :
    amount ≤ (dexOf d).totalCapital.toNat ∧
    amount ≤ (dexOf d).vaultBalance.toNat ∧
    amount ≤ vlt.splAmount.toNat ∧
    IsDexAcct w.progId d ∧ (dexOf d).vaultPda = w.vaultKey ∧
    vlt.isInitSplTokenV1 ∧ vlt.splMint = (dexOf d).quoteMint ∧
    vlt.splOwner = w.vaultKey ∧ vlt.splDelegateOpt = 0 := by
  obtain ⟨inv, sums⟩ := TypedPortfolioSumsTrace.programAgaveTrace_portfolioSums_from_genesis w genesis step scope
  exact portfolio_backing_of_sums inv sums hd hf hvlt hPfl capGe

/-- Per-bucket market cash credit (`kind = 0` insurance, `kind ≠ 0` buffer). -/
def poolCredit (kind : UInt8) (a : ChainAcct) : Nat :=
  if kind == 0 then (mktOf a).insurance.toNat else (mktOf a).buffer.toNat

/-- Per-bucket DEX aggregate (`kind = 0` `totalInsurance`, `kind ≠ 0` `totalBuffer`). -/
def dexPoolTotal (kind : UInt8) (d : Dex) : Nat :=
  if kind == 0 then d.totalInsurance.toNat else d.totalBuffer.toNat

open Classical in
noncomputable def poolCreditAt (kind : UInt8) (p d : Pubkey) : AccountDb → Pubkey → Nat :=
  accountCreditAt (fun a => IsMktAcct p a ∧ (mktOf a).dex = d) (poolCredit kind)

/-- Per-bucket market sum refining `MarketSums`: `Σ_m m.insurance = d.totalInsurance` (`kind = 0`)
    or `Σ_m m.buffer = d.totalBuffer` (`kind ≠ 0`). -/
def PoolBucketSum (kind : UInt8) (progId : Pubkey) (db : AccountDb) (dexKey : Pubkey) : Prop :=
  ∃ keys : List Pubkey, keys.Nodup ∧ (∀ k a, MarketAt progId dexKey db k a → k ∈ keys) ∧
    sumListMap (poolCreditAt kind progId dexKey db) keys =
      dexPoolTotal kind (dexOf (db.acctOrEmpty dexKey))

/-- Both per-bucket sums (`kind = 0` insurance and `kind = 1` buffer) hold at `InitDex` genesis. -/
theorem PoolBucketSum.of_initDex_genesis (w : TypedWorld)
    {c0 c1 : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey} (kind : UInt8)
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1) :
    PoolBucketSum kind w.progId c1 w.dexKey := by
  have f := (TypedGenesisReachable.genesis_initDex_establishes_globalInv w genesis step).2
  refine ⟨[], List.nodup_nil, fun k a h => (f.noMarket k a h.1 h.2.1).elim, ?_⟩
  simp only [sumListMap, dexPoolTotal, f.insurance, f.buffer, UInt64.toNat_zero, ite_self]

theorem PoolBucketSum.market_le_dexTotal {kind : UInt8} {p d mktKey : Pubkey} {db : AccountDb}
    {m : ChainAcct} (h : PoolBucketSum kind p db d) (live : MarketAt p d db mktKey m) :
    poolCredit kind m ≤ dexPoolTotal kind (dexOf (db.acctOrEmpty d)) := by
  obtain ⟨keys, _, cover, hs⟩ := h
  have le := sumListMap_mem_le (poolCreditAt kind p d db) keys (cover mktKey m live)
  rw [hs, poolCreditAt, accountCreditAt, live.1] at le
  simpa only [ite_eq_left live.2] using le

/-- Endpoint market vault backing from `w.Inv` and `MarketSums` (discharges `vBalGe` and `debit`). -/
theorem market_vault_backing_of_sums {w : TypedWorld} {db : AccountDb}
    {kind : UInt8} {mktKey : Pubkey} {d m vlt : ChainAcct} {amount : Nat}
    (inv : w.Inv db) (msums : MarketSums w.progId db w.dexKey)
    (hd : db.accts w.dexKey = some d) (hm : db.accts mktKey = some m)
    (hvlt : db.accts w.vaultKey = some vlt)
    (hMkt : IsMktAcct w.progId m ∧ (mktOf m).dex = w.dexKey)
    (cashGe : amount ≤ poolCredit kind m) :
    amount ≤ (dexOf d).vaultBalance.toNat ∧
    amount ≤ vlt.splAmount.toNat ∧
    IsDexAcct w.progId d ∧ (dexOf d).vaultPda = w.vaultKey ∧
    vlt.isInitSplTokenV1 ∧ vlt.splMint = (dexOf d).quoteMint ∧
    vlt.splOwner = w.vaultKey ∧ vlt.splDelegateOpt = 0 := by
  have hMC := msums.market_le_dexMarketCredit ⟨hm, hMkt⟩
  obtain ⟨dA, vA, hdA, hDex, hVault, hBk, hvA, hSpl, hMint, hOwn, hDel, hBacked, _, _⟩ := inv
  cases Option.some.inj (hd.symm.trans hdA)
  cases Option.some.inj (hvlt.symm.trans hvA)
  simp only [Chain.acctOrEmpty, hd, marketCredit, dexMarketCredit, DexBucketsConserved] at hMC hBk
  unfold poolCredit at cashGe
  split at cashGe
  · exact ⟨by omega, by omega, hDex, hVault, hSpl, hMint, hOwn, hDel⟩
  · exact ⟨by omega, by omega, hDex, hVault, hSpl, hMint, hOwn, hDel⟩

/-- Unconditional market vault backing from clean `InitDex` genesis along any scoped trace. -/
theorem market_vault_backing_from_genesis (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer mktKey : Pubkey} {kind : UInt8}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace)
    {d m vlt : ChainAcct} {amount : Nat}
    (hd : cN.accts w.dexKey = some d) (hm : cN.accts mktKey = some m)
    (hvlt : cN.accts w.vaultKey = some vlt)
    (hMkt : IsMktAcct w.progId m ∧ (mktOf m).dex = w.dexKey)
    (cashGe : amount ≤ poolCredit kind m) :
    amount ≤ (dexOf d).vaultBalance.toNat ∧
    amount ≤ vlt.splAmount.toNat ∧
    IsDexAcct w.progId d ∧ (dexOf d).vaultPda = w.vaultKey ∧
    vlt.isInitSplTokenV1 ∧ vlt.splMint = (dexOf d).quoteMint ∧
    vlt.splOwner = w.vaultKey ∧ vlt.splDelegateOpt = 0 := by
  obtain ⟨inv, msums⟩ := TypedMarketSumsTrace.programAgaveTrace_marketSums_from_genesis w genesis step scope
  exact market_vault_backing_of_sums inv msums hd hm hvlt hMkt cashGe

/-- When the other two DEX market buckets are bounded by this market's other two buckets
    (e.g. single-bucket DEX), `MarketSums` alone discharges `totGe` without `PoolBucketSum`. -/
theorem market_totGe_of_marketSums_other_le {p d mktKey : Pubkey} {db : AccountDb}
    {kind : UInt8} {dexAcct m : ChainAcct} {amount : Nat}
    (msums : MarketSums p db d) (hd : db.accts d = some dexAcct) (hm : db.accts mktKey = some m)
    (hMkt : IsMktAcct p m ∧ (mktOf m).dex = d) (cashGe : amount ≤ poolCredit kind m)
    (hOther : (if kind == 0 then (dexOf dexAcct).totalBuffer.toNat else (dexOf dexAcct).totalInsurance.toNat) +
        (dexOf dexAcct).totalRewards.toNat ≤
      (if kind == 0 then (mktOf m).buffer.toNat else (mktOf m).insurance.toNat) +
        (mktOf m).rewardAccrued.toNat) :
    amount ≤ dexPoolTotal kind (dexOf dexAcct) := by
  have hMC := msums.market_le_dexMarketCredit ⟨hm, hMkt⟩
  simp only [Chain.acctOrEmpty, hd, marketCredit, dexMarketCredit] at hMC
  unfold poolCredit at cashGe
  unfold dexPoolTotal
  cases h0 : (kind == 0)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at cashGe hOther ⊢
    omega
  · simp only [h0, ↓reduceIte] at cashGe hOther ⊢
    omega

/-- `wdPayNat` never exceeds market cash `ins`, discharged directly from `WdGuards`. -/
theorem wdPayNat_le_ins {s : SvmState}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (g : WdGuards s pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix) :
    wdPayNat s ix pool.dataPtr receipt.dataPtr ins ≤ ins.toNat := by
  have hle : (s.readU64 (ix.ptr + 1)).toNat ≤ (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp g.burnLeCur) (UInt64.le_iff_toNat_le.mp g.curLeTot)
  have hpos : 0 < (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat :=
    UInt64.lt_iff_toNat_lt.mp g.totPos
  have hmul : (s.readU64 (ix.ptr + 1)).toNat * ins.toNat ≤
      (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat * ins.toNat :=
    Nat.mul_le_mul_right _ hle
  have hdiv : (s.readU64 (ix.ptr + 1)).toNat * ins.toNat /
      (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat ≤ ins.toNat := by
    calc (s.readU64 (ix.ptr + 1)).toNat * ins.toNat /
          (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat
        ≤ (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat * ins.toNat /
          (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat := Nat.div_le_div_right hmul
      _ = ins.toNat := Nat.mul_div_right ins.toNat hpos
  exact Nat.le_trans (Nat.min_le_left _ _) (by simpa [floorMulDiv] using hdiv)

#print axioms portfolio_backing_from_genesis
#print axioms market_vault_backing_from_genesis
#print axioms PoolBucketSum.of_initDex_genesis
#print axioms wdPayNat_le_ins

end Percolator.Verify.TypedGenesisNonFlatBacking

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGenesisNonFlatBacking."
