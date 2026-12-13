import Percolator.Verify.TypedChainSums
import Percolator.Verify.TypedTradeAndLiqSpecs
import Percolator.Verify.TypedVaultSpecs
import Percolator.Verify.TypedMigrationBounty
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedCoreNoninterference
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums

/-- Exactly the requested account predicate. No constraint on flat legs' pending positive PnL.
`matcherCtx` is the sole delegation field in `PortfolioHeader`.
This predicate deliberately does not assert portfolio backing or transaction availability. -/
def FlatNonDelegatedPortfolioAt (progId dexKey ownerKey : Pubkey) (db : AccountDb)
    (pflKey : Pubkey) (minCap : Nat) : Prop :=
  ∃ a, db.accts pflKey = some a ∧ IsPflAcct progId a ∧ (pflOf a).dex = dexKey ∧
    (pflOf a).owner = ownerKey ∧
    (∀ j : Fin 8, (legOf a j).active = 0 ∨ (legOf a j).side = SIDE_FLAT) ∧
    (pflOf a).totalIm = 0 ∧ (pflOf a).totalLockedMm = 0 ∧
    (pflOf a).matcherCtx = Pubkey.zero ∧ minCap ≤ (pflOf a).capital.toNat

theorem FlatNonDelegatedPortfolioAt.mono {p d o k : Pubkey} {db : AccountDb} {m n : Nat}
    (h : FlatNonDelegatedPortfolioAt p d o db k n) (hm : m ≤ n) :
    FlatNonDelegatedPortfolioAt p d o db k m := by
  obtain ⟨a, ha, live, dex, owner, flat, im, lock, ctx, cap⟩ := h
  exact ⟨a, ha, live, dex, owner, flat, im, lock, ctx, Nat.le_trans hm cap⟩

theorem FlatNonDelegatedPortfolioAt.of_accts_eq {p d o k : Pubkey} {db post : AccountDb} {n : Nat}
    (h : FlatNonDelegatedPortfolioAt p d o db k n) (eq : post.accts = db.accts) :
    FlatNonDelegatedPortfolioAt p d o post k n := by
  simpa only [FlatNonDelegatedPortfolioAt, eq] using h

theorem FlatNonDelegatedPortfolioAt.of_external {w : TypedWorld} {ext o k : Pubkey}
    {db post : AccountDb} {n : Nat} (h : FlatNonDelegatedPortfolioAt w.progId w.dexKey o db k n)
    (ne : ext ≠ w.progId)
    (step : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey o post k n := by
  obtain ⟨a, ha, live, dex, owner, flat, im, lock, ctx, cap⟩ := h
  obtain ⟨lam, _, hp⟩ := ProgramAgaveStep.externalTx_preserves_progOwned ne step ha live.1
  exact ⟨{a with lamports := lam}, hp, live, dex, owner, flat, im, lock, ctx, cap⟩

theorem initPortfolio_preserves_flat_nondelegated
    {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p d o k : Pubkey} {n : Nat} {post : SvmState}
    (hFlat : FlatNonDelegatedPortfolioAt p d o c k n) (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleInitPortfolio ACC_MEM_LO (serializeTx c metas sg ix p) = .ok () post) :
    FlatNonDelegatedPortfolioAt p d o (commitTx c metas sg post) k n := by
  obtain ⟨a, ha, live, dex, owner, flat, im, lock, ctx, cap⟩ := hFlat
  obtain ⟨⟨b, _, _, others⟩, fresh⟩ := TypedSimpleSpecs.initPortfolio_effect bounds run
  have ne : k ≠ b.pflKey := by
    intro eq
    obtain ⟨old, hold, _, zero, _⟩ := fresh b
    rw [← eq, ha] at hold
    cases Option.some.inj hold
    have magic : byteArrayReadU32 a.data 0 = MAGIC_PORTFOLIO := live.2.2
    have impossible : MAGIC_PORTFOLIO = 0 := magic.symm.trans zero
    exact (by decide : MAGIC_PORTFOLIO ≠ 0) impossible
  have lookup := others k ne (fun missing => by simp [ha] at missing)
  exact ⟨a, lookup.trans ha, live, dex, owner, flat, im, lock, ctx, cap⟩

theorem setPortfolioMatcher_preserves_flat_nondelegated
    {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p d o k : Pubkey} {n : Nat} {post : SvmState}
    (hFlat : FlatNonDelegatedPortfolioAt p d o c k n) (absent : o ∉ sg)
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO
      (serializeTx c metas sg ix p) = .ok () post) :
    FlatNonDelegatedPortfolioAt p d o (commitTx c metas sg post) k n := by
  obtain ⟨a, ha, live, dex, owner, flat, im, lock, ctx, cap⟩ := hFlat
  obtain ⟨⟨b, old, hold, own, signed, _, _, _, _, _, _, others⟩, _⟩ :=
    TypedSimpleSpecs.setPortfolioMatcher_effect bounds run
  have ne : k ≠ b.pflKey := by
    intro eq
    rw [← eq, ha] at hold
    cases Option.some.inj hold
    exact absent ((owner.symm.trans own) ▸ signed)
  have lookup := others k ne (fun missing => by simp [ha] at missing)
  exact ⟨a, lookup.trans ha, live, dex, owner, flat, im, lock, ctx, cap⟩

/-- A tight endpoint backing lemma. Its sum hypothesis is essential, even for an empty trace.
`TypedChainFullInvAt` keeps this hypothesis separate from the weaker `TypedWorld.Inv`. -/
theorem portfolio_le_totalCapital {p d o k : Pubkey} {db : AccountDb} {n : Nat}
    (h : FlatNonDelegatedPortfolioAt p d o db k n)
    (sums : TypedChainBucketSumsConserved p db d) :
    n ≤ (pflOf (db.acctOrEmpty k)).capital.toNat ∧
    (pflOf (db.acctOrEmpty k)).capital.toNat ≤ (dexOf (db.acctOrEmpty d)).totalCapital.toNat := by
  obtain ⟨a, ha, live, dex, _, _, _, lock, _, cap⟩ := h
  have bound := sums.portfolio_le_totalCapital ⟨ha, live, dex⟩
  simpa only [Chain.acctOrEmpty, ha, portfolioCredit, lock, UInt64.toNat_zero, Nat.add_zero] using
    And.intro cap bound

theorem portfolio_le_vault {p v d o k : Pubkey} {db : AccountDb} {n : Nat}
    (h : FlatNonDelegatedPortfolioAt p d o db k n) (inv : TypedChainFullInvAt p v db d) :
    (pflOf (db.acctOrEmpty k)).capital.toNat ≤ (db.acctOrEmpty v).splAmount.toNat := by
  obtain ⟨a, ha, live, dex, _, _, _, lock, _, _⟩ := h
  have bound := inv.portfolio_le_vault ⟨ha, live, dex⟩
  simpa only [Chain.acctOrEmpty, ha, portfolioCredit, lock, UInt64.toNat_zero, Nat.add_zero] using bound

/-- The checked addition used by Ops 6 and 17 cannot wrap and cannot lower capital.
This is the actual compiled header accessor, not a natural-number model of it. -/
theorem capital_credit_monotone {s post : SvmState} {base pay result : UInt64} {minCap : Nat}
    (span : SpanValid base PortfolioHeader.size)
    (run : PortfolioHeader.add_capital base pay Err.arithmeticOverflow s = .ok result post)
    (lower : minCap ≤ (PortfolioHeader.read s base).capital.toNat) :
    minCap ≤ (PortfolioHeader.read post base).capital.toNat := by
  obtain ⟨header, resultEq, natEq, _, _⟩ := PortfolioHeader.read_after_add_capital base pay result s post span run
  rw [header]
  change minCap ≤ ((PortfolioHeader.read s base).capital + pay).toNat
  rw [← resultEq, natEq]
  omega

/-- Successful Op 23 cannot use the protected account as either trading portfolio.
The statement refers to the actual serialized account positions, including writable metas. -/
theorem matcher_excludes_protected {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {p d o k : Pubkey} {n : Nat} {post : SvmState}
    (flat : FlatNonDelegatedPortfolioAt p d o c k n) (absent : o ∉ sg)
    (bounds : AgaveTxBounds c metas sg ix) (cpi : VerifyCpiHandler)
    (run : Core.TradeAndLiqOps.handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix p cpi) = .ok () post) :
    ∀ b : TxSlotBundle c metas sg ix p 6, b.key 1 ≠ k ∧ b.key 3 ≠ k := by
  obtain ⟨a, ha, _, _, owner, _, _, _, ctx, _⟩ := flat
  obtain ⟨b, _, _, _, signed, taker, lp, _⟩ :=
    TypedTradeAndLiqSpecs.handleTradeWithMatcher_auth_spec bounds cpi run
  intro other
  change b.key 1 ≠ k ∧ b.key 3 ≠ k
  constructor
  · intro eq
    obtain ⟨t, ht, _, own⟩ := taker
    rw [eq, ha] at ht
    cases Option.some.inj ht
    exact absent ((owner.symm.trans own) ▸ signed)
  · intro eq
    obtain ⟨l, hl, _, _, enabled⟩ := lp
    rw [eq, ha] at hl
    cases Option.some.inj hl
    exact enabled ctx

/-- Full-capital withdrawal's portfolio-local checks follow directly from the exact predicate.
The separate DEX backing, SPL validity, signer eligibility and ABI bounds remain necessary. -/
theorem full_withdraw_local_checks {p d o k : Pubkey} {db : AccountDb} {n : Nat}
    (h : FlatNonDelegatedPortfolioAt p d o db k n) (positive : 0 < n) :
    let f := pflOf (db.acctOrEmpty k)
    0 < f.capital.toNat ∧ f.capital - f.capital = 0 ∧
    (f.capital.toNat - f.capital.toNat) + f.totalLockedMm.toNat < 2 ^ 64 ∧
    f.totalIm.toNat ≤ (f.capital.toNat - f.capital.toNat) + f.totalLockedMm.toNat := by
  obtain ⟨a, ha, _, _, _, _, im, lock, _, cap⟩ := h
  simp only [Chain.acctOrEmpty, ha]
  simp only [im, lock, UInt64.toNat_zero, Nat.sub_self, Nat.zero_add]
  exact ⟨by omega, UInt64.sub_self _, by decide, Nat.le_refl _⟩

/-- Every transaction in the indexed Agave trace omits the protected owner from its signers
and carries its vault-scope / Token-2022 guard certificate on the same step witness. -/
inductive NoOwnerSignTrace (w : TypedWorld) (ownerKey : Pubkey) :
    {c c' : AccountDb} → w.AgaveTrace c c' → Prop where
  | refl (c : AccountDb) : NoOwnerSignTrace w ownerKey (ProgramAgaveTrace.refl c)
  | step {c0 c1 c2 : AccountDb} {sg : List Pubkey} {tr : w.AgaveTrace c0 c1}
      {h : w.Step c1 c2 sg} (pre : NoOwnerSignTrace w ownerKey tr) (absent : ownerKey ∉ sg)
      (sc : TypedChainComposition.VaultScopedStep w h) :
      NoOwnerSignTrace w ownerKey (ProgramAgaveTrace.step tr h)

open TypedMigrationBounty TypedFrozenAndGenesis TypedOutageExit in
/-- Endpoint liveness: flatness and endpoint bucket sums discharge all portfolio and DEX
capital checks for a withdrawal of the entire current capital. -/
theorem core_full_flat_withdraw_of_endpoint
    (w : TypedWorld) {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN}
    (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (pflKey ownerKey destKey mintKey tokKey : Pubkey) (cap0 : Nat)
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey cN pflKey cap0)
    (positive : 0 < cap0) (sums : TypedChainBucketSumsConserved w.progId cN w.dexKey)
    (d dst mnt vlt : ChainAcct) (ix : ByteArray)
    (hOwnerSign : w.allowedSigners ownerKey ∧ ¬ w.isOffCurve ownerKey)
    (hSeedDom : ∀ bump : UInt8, w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT w.dexKey bump))
    (bounds : AgaveTxBounds cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
      [ownerKey] ix)
    (distinct : [w.dexKey, pflKey, ownerKey, destKey, mintKey, w.vaultKey, tokKey].Nodup)
    (hd : cN.accts w.dexKey = some d) (hdst : cN.accts destKey = some dst)
    (hmnt : cN.accts mintKey = some mnt) (hvlt : cN.accts w.vaultKey = some vlt)
    (ixOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (ixLen : 9 ≤ ix.size)
    (ixAmt : byteArrayReadU64 ix 1 = (pflOf (cN.acctOrEmpty pflKey)).capital)
    (tokId : tokKey = splTokenProgId) (dexMint : (dexOf d).quoteMint = mintKey)
    (splOwn : mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : mnt.data.size = 82 ∧ dst.data.size = 165)
    (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (dexOf d).decimals)
    (destSt : byteArrayRead dst.data 108 = 1) (destMint : byteArrayReadPubkey dst.data 0 = mintKey)
    (vaultNN : byteArrayReadU32 vlt.data 109 = 0) (destNN : byteArrayReadU32 dst.data 109 = 0)
    (splNoOv : dst.splAmount.toNat + (pflOf (cN.acctOrEmpty pflKey)).capital.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT w.dexKey (dexOf d).vaultBump)
      (pubkeyToBytes w.progId) = pubkeyToBytes w.vaultKey) :
    let amount := (pflOf (cN.acctOrEmpty pflKey)).capital
    cap0 ≤ amount.toNat ∧ ∃ (t : SvmState) (cOut : AccountDb),
      Core.dispatch ACC_MEM_LO
        (serializeTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
          [ownerKey] ix w.progId) = .ok () t ∧
      cOut = commitTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
        [ownerKey] t ∧
      (∃ trOut : w.AgaveTrace c0 cOut, VaultScopedTrace w trOut) ∧
      w.Inv cOut ∧ w.Frozen c0 cOut ∧ RulesFrozen w.progId w.dexKey c0 cOut ∧
      ∃ (f' vlt' dst' : ChainAcct),
        cOut.accts pflKey = some f' ∧ cOut.accts w.vaultKey = some vlt' ∧
        cOut.accts destKey = some dst' ∧ (pflOf f').capital = 0 ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  have backing := portfolio_le_totalCapital hFlat sums
  have localChecks := full_withdraw_local_checks hFlat positive
  obtain ⟨f, hf, live, dex, owner, flat, _, _, _, _⟩ := hFlat
  have readF : cN.acctOrEmpty pflKey = f := by simp only [Chain.acctOrEmpty, hf]
  rw [readF] at backing localChecks ixAmt splNoOv ⊢
  have total : (pflOf f).capital.toNat ≤ (dexOf d).totalCapital.toNat := by
    simpa only [Chain.acctOrEmpty, hd] using backing.2
  have flat8 : ∀ j : UInt64, j.toNat < 8 →
      (portfolioLayout.readSlotBytes f.data j.toNat).active = 0 ∨
      (portfolioLayout.readSlotBytes f.data j.toNat).side = SIDE_FLAT :=
    fun j hj => flat ⟨j.toNat, hj⟩
  obtain ⟨_, _, _, _, _, _, t, cOut, disp, commit, _, _, inv, frozen, rules, _, _,
      _, f', vlt', dst', _, hf', hv', hdst', _, _, capital, vault, dest⟩ :=
    bounty_core_frozen_and_withdraw_to_migrate w scope h0 pflKey ownerKey destKey mintKey tokKey
      d f dst mnt vlt ix (pflOf f).capital hOwnerSign hSeedDom bounds distinct hd hf hdst hmnt hvlt
      ixOp ixLen ixAmt localChecks.1 live.1 live.2.1 live.2.2 ⟨dex, owner⟩ tokId dexMint
      flat8 (Nat.le_refl _) localChecks.2.2.1 localChecks.2.2.2 total splOwn splSz mintInit mintDec
      destSt destMint vaultNN destNN splNoOv pda
  let metas := withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey
  have sign : ∀ k ∈ ([ownerKey] : List Pubkey), w.allowedSigners k ∧ ¬ w.isOffCurve k :=
    fun k hk => (List.mem_singleton.mp hk) ▸ hOwnerSign
  have exec : executeChainTxnWithCpi cN w.progId Core.dispatch metas [ownerKey] ix
      defaultCpiHandler = cOut := by
    unfold executeChainTxnWithCpi
    dsimp only
    rw [show serializeTxWithCpi cN metas [ownerKey] ix w.progId defaultCpiHandler =
      serializeTx cN metas [ownerKey] ix w.progId from rfl]
    rw [disp]
    exact commit.symm
  have extended := VaultScopedTrace.step scope (VaultScopedStep.targetTx bounds sign
    (fun _ _ _ _ _ _ bump => hSeedDom bump))
  have hScoped : ∃ trOut : w.AgaveTrace c0 cOut, VaultScopedTrace w trOut := by
    rw [← exec]
    exact ⟨_, extended⟩
  refine ⟨backing.1, t, cOut, disp, commit, hScoped, inv, frozen, rules,
    f', vlt', dst', hf', hv', hdst', ?_, vault, dest⟩
  exact capital.trans (UInt64.sub_self _)

/- Every dispatch opcode was inspected in Core/{Dispatch,SimpleOps,VaultOps,TradeAndLiqOps}.
  0 InitDex: fresh DEX, exact size and initialization check exclude a live portfolio.
  1 retired: invalid instruction.
  2 CreateMarket: fresh market, exact size excludes a live portfolio.
  3 retired: invalid instruction.
  4 UpdateOracle: exact market type, oracle signature.
  5 InitPortfolio: fresh-account check excludes reinitializing the protected portfolio.
  6 DepositCollateral: donor/source authority signs, NO portfolio owner match. CAN credit capital.
  7 WithdrawCollateral: portfolio owner signature.
  8 DepositInsurance: typed DEX/market and SPL accounts, no portfolio write.
  9 WithdrawInsurance: typed DEX/market and SPL accounts, no portfolio write.
 10 RefreshLeg: permissionless, CAN write flat active legs and credit pending positive PnL.
    Flat side skips losses, zero effective quantity gives zero new margins, then optional slot clearing.
    Probe mode requires non-flat side and positive raw basis, so cannot probe a flat portfolio.
 11 Trade: BOTH trading portfolios' owners sign.
 12 Liquidate: victim leg must be active, non-flat with positive raw basis.
    Takeover LP portfolio requires its owner's signature too.
 13 ClearDeadLeg: victim leg must be active, non-flat with positive raw basis.
 14 StartWindDown: unpack validates exact market size/magic/ownership, writes market status.
 15 retired: invalid instruction.
 16 ResolveMarket: typed DEX/market, no portfolio write.
 17 ClaimResolved: permissionless, CAN credit capital and clear flat pending claims.
    Payment uses checked addition, never subtraction, then frees an empty leg.
 18 retired: invalid instruction.
 19 CloseAccount: portfolio branch requires matching owner signature, even at zero capital.
 20 retired: invalid instruction.
 21 ClaimReward: typed DEX/market and SPL accounts, no portfolio write.
 22 SetPortfolioMatcher: owner signer attribute in Lifecycle.SetPortfolioMatcherBaseAccs.
 23 TradeWithMatcher: taker owner signs, LP matcherCtx must be nonzero.
 24 DepositBuffer: typed DEX/market and SPL accounts, no portfolio write.
 25 WithdrawBuffer: typed DEX/market and SPL accounts, no portfolio write.
These source findings are not a substitute for compiled per-op preservation proofs.
The all-Core single-step and trace preservation theorems are not established in this file.
-/

private def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
private def bytes (size : Nat) (fields : List (Nat × UInt8)) : ByteArray :=
  fields.foldl (fun ba field => ba.set! field.1 field.2) ⟨Array.replicate size 0⟩
private def unbackedDex : ChainAcct :=
  ⟨key 0, key 0, 0, bytes 136 [(0, 80), (1, 68), (2, 69), (3, 88), (40, 1)], false⟩
private def unbackedVault : ChainAcct :=
  ⟨key 1, splTokenProgId, 0, bytes 165 [(32, 1), (108, 1)], false⟩
private def unbackedPortfolio : ChainAcct :=
  ⟨key 2, key 0, 0, bytes 976 [(0, 80), (1, 70), (2, 76), (3, 79), (56, 3), (88, 1)], false⟩
private def unbackedDb : AccountDb where
  accts := fun k => if k = key 0 then some unbackedDex else
    if k = key 1 then some unbackedVault else if k = key 2 then some unbackedPortfolio else none
  keysConsistent := by
    intro k a h
    split at h
    · cases Option.some.inj h
      exact (show k = key 0 from ‹_›).symm
    · split at h
      · cases Option.some.inj h
        exact (show k = key 1 from ‹_›).symm
      · split at h
        · cases Option.some.inj h
          exact (show k = key 2 from ‹_›).symm
        · cases h

private theorem unbackedDb_accounts {k : Pubkey} {a : ChainAcct} (h : unbackedDb.accts k = some a) :
    a = unbackedDex ∨ a = unbackedVault ∨ a = unbackedPortfolio := by
  change (if k = key 0 then some unbackedDex else
    if k = key 1 then some unbackedVault else if k = key 2 then some unbackedPortfolio else none) = some a at h
  split at h
  · exact Or.inl (Option.some.inj h).symm
  · split at h
    · exact Or.inr (Or.inl (Option.some.inj h).symm)
    · split at h
      · exact Or.inr (Or.inr (Option.some.inj h).symm)
      · cases h

/-- Kernel-checked abstract ledger counterexample: the weaker global invariant admits capital 1
with totalCapital 0. No claim of reachability from correctly funded genesis is made. -/
theorem unbacked_flat_model :
    TypedChainGlobalInvAt (key 0) (key 1) unbackedDb (key 0) ∧
    FlatNonDelegatedPortfolioAt (key 0) (key 0) (key 3) unbackedDb (key 2) 1 ∧
    (pflOf (unbackedDb.acctOrEmpty (key 2))).capital.toNat = 1 ∧
    (dexOf (unbackedDb.acctOrEmpty (key 0))).totalCapital.toNat = 0 := by
  have noMarket : ∀ a, (a = unbackedDex ∨ a = unbackedVault ∨ a = unbackedPortfolio) →
      ¬ IsMktAcct (key 0) a := by
    intro a casesA
    rcases casesA with rfl | rfl | rfl
    all_goals unfold IsMktAcct
    all_goals decide +kernel
  have mm : ∀ a, (a = unbackedDex ∨ a = unbackedVault ∨ a = unbackedPortfolio) → PflMmExact a := by
    intro a casesA
    rcases casesA with rfl | rfl | rfl
    all_goals unfold PflMmExact
    all_goals decide +kernel
  have inv : TypedChainGlobalInvAt (key 0) (key 1) unbackedDb (key 0) := by
    refine ⟨unbackedDex, unbackedVault, rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold IsDexAcct
      decide +kernel
    · decide +kernel
    · unfold DexBucketsConserved
      decide +kernel
    · unfold ChainAcct.isInitSplTokenV1
      decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact fun k a ha hl _ => (noMarket a (unbackedDb_accounts ha) hl).elim
    · exact fun k a ha _ _ => mm a (unbackedDb_accounts ha)
  refine ⟨inv, ?_, ?_, ?_⟩
  · refine ⟨unbackedPortfolio, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold IsPflAcct
      decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Thus portfolio backing cannot be derived from the requested starting assumptions alone. -/
theorem globalInv_does_not_imply_backing :
    ¬ (∀ (p v d o k : Pubkey) (db : AccountDb), TypedChainGlobalInvAt p v db d →
      FlatNonDelegatedPortfolioAt p d o db k 1 →
      (pflOf (db.acctOrEmpty k)).capital.toNat ≤ (dexOf (db.acctOrEmpty d)).totalCapital.toNat) := by
  intro claim
  obtain ⟨inv, flat, cap, total⟩ := unbacked_flat_model
  have bound := claim (key 0) (key 1) (key 0) (key 3) (key 2) unbackedDb inv flat
  omega

/-- Even an immediate positive Op 7 fails on the countermodel's DEX.
The conclusion follows from the compiled handler's necessary vault-balance bound. -/
theorem unbacked_model_no_positive_withdraw {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds unbackedDb (⟨key 0, true⟩ :: metas) sg ix)
    (policy : CpiPolicyAgave (key 0) cpi) (positive : 0 < (byteArrayReadU64 ix 1).toNat) :
    Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO
      (serializeTxWithCpi unbackedDb (⟨key 0, true⟩ :: metas) sg ix (key 0) cpi) ≠ .ok () post := by
  intro run
  obtain ⟨b, _, _, _, _, bound, _⟩ :=
    TypedVaultSpecs.handleWithdrawCollateral_complete bounds policy (by decide) run
  have zero : (Dex.readBytes (b.acct 0).data).vaultBalance.toNat = 0 := by
    change (Dex.readBytes unbackedDex.data).vaultBalance.toNat = 0
    decide +kernel
  omega


open Lean Elab Command in
elab "#audit_namespace " ns:str : command => liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace ns.getString

#audit_namespace "Percolator.Verify.TypedCoreNoninterference."

end Percolator.Verify.TypedCoreNoninterference
