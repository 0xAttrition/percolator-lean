import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.ChainLegSum
import Percolator.Verify.TypedSimpleWire
import Percolator.Verify.TypedTradeWire1
namespace Percolator.Verify.TypedChainSums
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition
def PortfolioAt (progId dexKey : Pubkey) (db : AccountDb) (key : Pubkey) (a : ChainAcct) : Prop :=
  db.accts key = some a ∧ IsPflAcct progId a ∧ (pflOf a).dex = dexKey
def MarketAt (progId dexKey : Pubkey) (db : AccountDb) (key : Pubkey) (a : ChainAcct) : Prop :=
  db.accts key = some a ∧ IsMktAcct progId a ∧ (mktOf a).dex = dexKey
def portfolioCredit (a : ChainAcct) : Nat := (pflOf a).capital.toNat + (pflOf a).totalLockedMm.toNat
def marketCredit (a : ChainAcct) : Nat :=
  (mktOf a).insurance.toNat + (mktOf a).buffer.toNat + (mktOf a).rewardAccrued.toNat
def dexMarketCredit (d : Dex) : Nat := d.totalInsurance.toNat + d.totalBuffer.toNat + d.totalRewards.toNat
open Classical in
noncomputable def accountCreditAt (live : ChainAcct → Prop) (credit : ChainAcct → Nat)
    (db : AccountDb) (key : Pubkey) : Nat :=
  match db.accts key with | some a => if live a then credit a else 0 | none => 0
noncomputable def portfolioCreditAt (p d : Pubkey) : AccountDb → Pubkey → Nat :=
  accountCreditAt (fun a => IsPflAcct p a ∧ (pflOf a).dex = d) portfolioCredit
noncomputable def marketCreditAt (p d : Pubkey) : AccountDb → Pubkey → Nat :=
  accountCreditAt (fun a => IsMktAcct p a ∧ (mktOf a).dex = d) marketCredit
def PortfolioSums (progId : Pubkey) (db : AccountDb) (dexKey : Pubkey) : Prop :=
  ∃ keys : List Pubkey, keys.Nodup ∧ (∀ k a, PortfolioAt progId dexKey db k a → k ∈ keys) ∧
    sumListMap (portfolioCreditAt progId dexKey db) keys = (dexOf (db.acctOrEmpty dexKey)).totalCapital.toNat
def MarketSums (progId : Pubkey) (db : AccountDb) (dexKey : Pubkey) : Prop :=
  ∃ keys : List Pubkey, keys.Nodup ∧ (∀ k a, MarketAt progId dexKey db k a → k ∈ keys) ∧
    sumListMap (marketCreditAt progId dexKey db) keys = dexMarketCredit (dexOf (db.acctOrEmpty dexKey))
def TypedChainBucketSumsConserved (progId : Pubkey) (db : AccountDb) (dexKey : Pubkey) : Prop :=
  ∃ keys : List Pubkey, keys.Nodup ∧ (∀ k a, PortfolioAt progId dexKey db k a → k ∈ keys) ∧
    (∀ k a, MarketAt progId dexKey db k a → k ∈ keys) ∧
    sumListMap (portfolioCreditAt progId dexKey db) keys = (dexOf (db.acctOrEmpty dexKey)).totalCapital.toNat ∧
    sumListMap (marketCreditAt progId dexKey db) keys = dexMarketCredit (dexOf (db.acctOrEmpty dexKey))
def TypedChainFullInvAt (progId vaultKey : Pubkey) (db : AccountDb) (dexKey : Pubkey) : Prop :=
  TypedChainGlobalInvAt progId vaultKey db dexKey ∧ TypedChainBucketSumsConserved progId db dexKey
theorem PortfolioSums.of_typedChainBucketSumsConserved {p d : Pubkey} {db : AccountDb}
    (h : TypedChainBucketSumsConserved p db d) : PortfolioSums p db d := by
  obtain ⟨keys, nd, hp, _, hs, _⟩ := h
  exact ⟨keys, nd, hp, hs⟩
theorem MarketSums.of_typedChainBucketSumsConserved {p d : Pubkey} {db : AccountDb}
    (h : TypedChainBucketSumsConserved p db d) : MarketSums p db d := by
  obtain ⟨keys, nd, _, hm, _, hs⟩ := h
  exact ⟨keys, nd, hm, hs⟩
theorem PortfolioSums.portfolio_le_totalCapital {p d key : Pubkey} {db : AccountDb}
    {a : ChainAcct} (h : PortfolioSums p db d) (live : PortfolioAt p d db key a) :
    portfolioCredit a ≤ (dexOf (db.acctOrEmpty d)).totalCapital.toNat := by
  obtain ⟨keys, _, hc, hs⟩ := h
  have bound := sumListMap_mem_le (portfolioCreditAt p d db) keys (hc key a live)
  rw [hs, portfolioCreditAt, accountCreditAt, live.1] at bound
  simpa only [ite_eq_left live.2] using bound
theorem PortfolioSums.of_empty {p d : Pubkey} {db : AccountDb}
    (hp : ∀ k a, ¬ PortfolioAt p d db k a)
    (hz : (dexOf (db.acctOrEmpty d)).totalCapital = 0) : PortfolioSums p db d :=
  ⟨[], List.nodup_nil, fun k a h => (hp k a h).elim, by simp [sumListMap, hz]⟩
theorem PortfolioSums.of_accts_eq {p d : Pubkey} {db post : AccountDb}
    (h : PortfolioSums p db d) (eq : post.accts = db.accts) : PortfolioSums p post d := by
  cases db
  cases eq
  exact h
private theorem PortfolioSums.with_key {p d key : Pubkey} {db : AccountDb}
    (h : PortfolioSums p db d) :
    ∃ keys : List Pubkey, keys.Nodup ∧ key ∈ keys ∧
      (∀ k a, PortfolioAt p d db k a → k ∈ keys) ∧
      sumListMap (portfolioCreditAt p d db) keys = (dexOf (db.acctOrEmpty d)).totalCapital.toNat := by
  classical
  obtain ⟨keys, nd, cover, hs⟩ := h
  by_cases mem : key ∈ keys
  · exact ⟨keys, nd, mem, cover, hs⟩
  · have zero : portfolioCreditAt p d db key = 0 := by
      unfold portfolioCreditAt accountCreditAt
      cases ha : db.accts key with
      | none => rfl
      | some a =>
        have no : ¬ (IsPflAcct p a ∧ (pflOf a).dex = d) := fun live => mem (cover key a ⟨ha, live⟩)
        simp [no]
    exact ⟨key :: keys, List.nodup_cons.mpr ⟨mem, nd⟩, by simp,
      fun k a live => List.mem_cons_of_mem _ (cover k a live), by simp [sumListMap, zero, hs]⟩
/-- One changed credit, with exact natural-number balance on the capital bucket. -/
theorem PortfolioSums.of_single_update {p d key : Pubkey} {db post : AccountDb}
    (h : PortfolioSums p db d)
    (cover : ∀ k a, PortfolioAt p d post k a → k = key ∨ ∃ old, PortfolioAt p d db k old)
    (other : ∀ k, k ≠ key → portfolioCreditAt p d post k = portfolioCreditAt p d db k)
    (delta : (dexOf (post.acctOrEmpty d)).totalCapital.toNat + portfolioCreditAt p d db key =
      (dexOf (db.acctOrEmpty d)).totalCapital.toNat + portfolioCreditAt p d post key) :
    PortfolioSums p post d := by
  classical
  obtain ⟨keys, nd, mem, hc, hs⟩ := h.with_key (key := key)
  have update := sumListMap_update_nodup (portfolioCreditAt p d db) keys key
    (portfolioCreditAt p d post key) nd mem
  have eq := sumListMap_congr (portfolioCreditAt p d post)
    (fun k => if k = key then portfolioCreditAt p d post key else portfolioCreditAt p d db k)
    keys fun k _ => by
      by_cases he : k = key
      · simp [he]
      · simp [he, other k he]
  refine ⟨keys, nd, fun k a live => ?_, ?_⟩
  · rcases cover k a live with he | ⟨old, hl⟩
    · exact he ▸ mem
    · exact hc k old hl
  · omega
/-- Adding a fresh zero-credit portfolio does not change the finite sum. -/
theorem PortfolioSums.of_zero_credit_init {p d key : Pubkey} {db post : AccountDb} {a : ChainAcct}
    (h : PortfolioSums p db d) (fresh : ∀ old, ¬ PortfolioAt p d db key old)
    (live : PortfolioAt p d post key a) (zero : portfolioCredit a = 0)
    (other : ∀ k, k ≠ key → post.accts k = db.accts k)
    (capital : (dexOf (post.acctOrEmpty d)).totalCapital = (dexOf (db.acctOrEmpty d)).totalCapital) :
    PortfolioSums p post d := by
  apply h.of_single_update (key := key)
  · intro k old hl
    by_cases eq : k = key
    · exact Or.inl eq
    · exact Or.inr ⟨old, (other k eq).symm.trans hl.1, hl.2⟩
  · intro k ne
    simp only [portfolioCreditAt, accountCreditAt, other k ne]
  · have pre : portfolioCreditAt p d db key = 0 := by
      unfold portfolioCreditAt accountCreditAt
      cases ha : db.accts key with
      | none => rfl
      | some old =>
        exact ite_eq_right (fun hl => fresh old ⟨ha, hl⟩)
    rw [pre, capital]
    simp only [portfolioCreditAt, accountCreditAt, live.1, ite_eq_left live.2, zero, Nat.add_zero]
/-- Retiring a zero-credit portfolio leaves its old key available as a zero summand. -/
theorem PortfolioSums.of_zero_credit_close {p d key : Pubkey} {db post : AccountDb} {a : ChainAcct}
    (h : PortfolioSums p db d) (live : PortfolioAt p d db key a) (zero : portfolioCredit a = 0)
    (retired : ∀ old, ¬ PortfolioAt p d post key old)
    (other : ∀ k, k ≠ key → post.accts k = db.accts k)
    (capital : (dexOf (post.acctOrEmpty d)).totalCapital = (dexOf (db.acctOrEmpty d)).totalCapital) :
    PortfolioSums p post d := by
  apply h.of_single_update (key := key)
  · intro k old hl
    by_cases eq : k = key
    · exact Or.inl eq
    · exact Or.inr ⟨old, (other k eq).symm.trans hl.1, hl.2⟩
  · intro k ne
    simp only [portfolioCreditAt, accountCreditAt, other k ne]
  · have gone : portfolioCreditAt p d post key = 0 := by
      unfold portfolioCreditAt accountCreditAt
      cases ha : post.accts key with
      | none => rfl
      | some old =>
        exact ite_eq_right (fun hl => retired old ⟨ha, hl⟩)
    rw [gone, capital]
    simp only [portfolioCreditAt, accountCreditAt, live.1, ite_eq_left live.2, zero, Nat.add_zero]
theorem TypedChainBucketSumsConserved.portfolio_le_totalCapital {p d key : Pubkey} {db : AccountDb}
    {a : ChainAcct} (h : TypedChainBucketSumsConserved p db d) (live : PortfolioAt p d db key a) :
    portfolioCredit a ≤ (dexOf (db.acctOrEmpty d)).totalCapital.toNat := by
  obtain ⟨keys, _, hC, _, hSum, _⟩ := h
  have bound := sumListMap_mem_le (portfolioCreditAt p d db) keys (hC key a live)
  rw [hSum, portfolioCreditAt, accountCreditAt, live.1] at bound
  simpa only [ite_eq_left live.2] using bound
theorem TypedChainBucketSumsConserved.portfolio_credit_zero {p d key : Pubkey} {db : AccountDb}
    {a : ChainAcct} (h : TypedChainBucketSumsConserved p db d) (live : PortfolioAt p d db key a)
    (hZero : (dexOf (db.acctOrEmpty d)).totalCapital = 0) : portfolioCredit a = 0 :=
  Nat.eq_zero_of_le_zero (by simpa [hZero] using h.portfolio_le_totalCapital live)
theorem TypedChainFullInvAt.portfolio_le_vault {p v d key : Pubkey} {db : AccountDb} {a : ChainAcct}
    (h : TypedChainFullInvAt p v db d) (live : PortfolioAt p d db key a) :
    portfolioCredit a ≤ (db.acctOrEmpty v).splAmount.toNat := by
  have hB := h.2.portfolio_le_totalCapital live
  obtain ⟨dex, vault, hD, _, _, hBk, hV, _, _, _, _, hBacked, _, _⟩ := h.1
  simp only [DexBucketsConserved, Chain.acctOrEmpty, hD, hV] at hBk hB ⊢
  omega
theorem TypedChainBucketSumsConserved.of_empty {p d : Pubkey} {db : AccountDb}
    (hP : ∀ k a, ¬ PortfolioAt p d db k a) (hM : ∀ k a, ¬ MarketAt p d db k a)
    (hCapital : (dexOf (db.acctOrEmpty d)).totalCapital = 0)
    (hMarket : dexMarketCredit (dexOf (db.acctOrEmpty d)) = 0) : TypedChainBucketSumsConserved p db d :=
  ⟨[], List.nodup_nil, fun k a l => (hP k a l).elim, fun k a l => (hM k a l).elim,
    by simp [sumListMap, hCapital], hMarket.symm⟩
theorem TypedChainFullInvAt.of_accts_eq {p v d : Pubkey} {db post : AccountDb}
    (h : TypedChainFullInvAt p v db d) (hAccts : post.accts = db.accts) : TypedChainFullInvAt p v post d := by
  cases db
  cases hAccts
  exact h
private theorem accountCreditAt_external {w : TypedWorld} {ext key : Pubkey} {db post : AccountDb}
    (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post)
    {live : ChainAcct → Prop} {credit : ChainAcct → Nat}
    (hOwned : ∀ a, live a → a.owner = w.progId ∧ byteArrayReadU32 a.data 0 ≠ 0)
    (hLive : ∀ a lam, live {a with lamports := lam} ↔ live a)
    (hCredit : ∀ a lam, credit {a with lamports := lam} = credit a) :
    accountCreditAt live credit post key = accountCreditAt live credit db key := by
  by_cases hPre : ∃ a, db.accts key = some a ∧ live a
  · obtain ⟨a, ha, hl⟩ := hPre
    obtain ⟨lam, _, ha'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt ha (hOwned a hl).1
    simp only [accountCreditAt, ha, ha', ite_eq_left hl, ite_eq_left ((hLive a lam).mpr hl), hCredit]
  · have eq0 (s : AccountDb) (h0 : ∀ a, s.accts key = some a → ¬ live a) : accountCreditAt live credit s key = 0 := by
      cases ha : s.accts key
      · simp [accountCreditAt, ha]
      · simp [accountCreditAt, ha, ite_eq_right (h0 _ ha)]
    rw [eq0 post fun a ha hl =>
        let ⟨a0, lam, ha0, _, eq⟩ := ext_backtrack hNe hExt ha (hOwned a hl).1 (hOwned a hl).2
        hPre ⟨a0, ha0, (hLive a0 lam).mp (eq ▸ hl)⟩,
      eq0 db fun a ha hl => hPre ⟨a, ha, hl⟩]
theorem PortfolioSums.of_external {w : TypedWorld} {ext : Pubkey} {db post : AccountDb}
    (h : PortfolioSums w.progId db w.dexKey) (inv : w.Inv db) (ne : ext ≠ w.progId)
    (step : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post) :
    PortfolioSums w.progId post w.dexKey := by
  obtain ⟨keys, nd, cover, hs⟩ := h
  obtain ⟨dex, _, hd, owned, _⟩ := inv
  obtain ⟨_, _, hd'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned ne step hd owned.1
  have own (a : ChainAcct) (ha : IsPflAcct w.progId a ∧ (pflOf a).dex = w.dexKey) :
      a.owner = w.progId ∧ byteArrayReadU32 a.data 0 ≠ 0 :=
    ⟨ha.1.1, fun e => absurd (ha.1.2.2.symm.trans e) (by decide)⟩
  have dexEq : dexOf (post.acctOrEmpty w.dexKey) = dexOf (db.acctOrEmpty w.dexKey) := by
    simp only [Chain.acctOrEmpty, hd', hd]
    rfl
  refine ⟨keys, nd, ?_, dexEq ▸ hs ▸ sumListMap_congr _ _ keys fun _ _ =>
    accountCreditAt_external ne step own (fun _ _ => Iff.rfl) (fun _ _ => rfl)⟩
  intro k a ha
  obtain ⟨old, _, ho, _, rfl⟩ := ext_backtrack ne step ha.1 (own a ha.2).1 (own a ha.2).2
  exact cover k old ⟨ho, ha.2⟩
theorem TypedChainFullInvAt.of_external {w : TypedWorld} {ext : Pubkey} {db post : AccountDb}
    (h : TypedChainFullInvAt w.progId w.vaultKey db w.dexKey) (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post) :
    TypedChainFullInvAt w.progId w.vaultKey post w.dexKey := by
  obtain ⟨keys, hKeys, hP, hM, hPSum, hMSum⟩ := h.2
  obtain ⟨dex, _, hDex, hOwned, _⟩ := h.1
  obtain ⟨_, _, hDex'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt hDex hOwned.1
  have own {a : ChainAcct} (hl : a.owner = w.progId) (hm : byteArrayReadU32 a.data 0 ≠ 0) := And.intro hl hm
  have pOwn (a : ChainAcct) (ha : IsPflAcct w.progId a ∧ (pflOf a).dex = w.dexKey) :=
    own ha.1.1 fun e => absurd (ha.1.2.2.symm.trans e) (by decide)
  have mOwn (a : ChainAcct) (ha : IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey) :=
    own ha.1.1 fun e => absurd (ha.1.2.2.symm.trans e) (by decide)
  have hDexEq : dexOf (post.acctOrEmpty w.dexKey) = dexOf (db.acctOrEmpty w.dexKey) := by
    simp only [Chain.acctOrEmpty, hDex', hDex]
    rfl
  refine ⟨(stepFacts_of_external hNe hExt h.1).1, keys, hKeys, ?_, ?_,
    hDexEq ▸ hPSum ▸ sumListMap_congr _ _ keys fun _ _ =>
      accountCreditAt_external hNe hExt pOwn (fun _ _ => Iff.rfl) (fun _ _ => rfl),
    hDexEq ▸ hMSum ▸ sumListMap_congr _ _ keys fun _ _ =>
      accountCreditAt_external hNe hExt mOwn (fun _ _ => Iff.rfl) (fun _ _ => rfl)⟩
  · intro k a ha
    obtain ⟨a0, _, ha0, _, rfl⟩ := ext_backtrack hNe hExt ha.1 (pOwn a ha.2).1 (pOwn a ha.2).2
    exact hP k a0 ⟨ha0, ha.2⟩
  · intro k a ha
    obtain ⟨a0, _, ha0, _, rfl⟩ := ext_backtrack hNe hExt ha.1 (mOwn a ha.2).1 (mOwn a ha.2).2
    exact hM k a0 ⟨ha0, ha.2⟩
end Percolator.Verify.TypedChainSums

/- Shared account and finite-sum transport for typed lifecycle and vault commits. -/
namespace Percolator.Verify.TypedChainSums.Transport
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open Classical
open TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
variable {w : TypedWorld} {c post : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

def KeyPres (p d : Pubkey) (c post : AccountDb) (k : Pubkey) : Prop :=
  portfolioCreditAt p d post k = portfolioCreditAt p d c k ∧
    ∀ a, PortfolioAt p d post k a → ∃ old, PortfolioAt p d c k old

theorem credit_lookup {p d k : Pubkey} {db : AccountDb} {a : ChainAcct}
    (ha : db.accts k = some a) : portfolioCreditAt p d db k =
      if IsPflAcct p a ∧ (pflOf a).dex = d then portfolioCredit a else 0 := by
  unfold portfolioCreditAt
  unfold TypedChainSums.accountCreditAt
  rw [ha]
  by_cases hl : IsPflAcct p a ∧ (pflOf a).dex = d
  · simp [hl]
  · simp [hl]

theorem pair {p d k : Pubkey} {a b : ChainAcct}
    (ha : c.accts k = some a) (hb : post.accts k = some b)
    (live : (IsPflAcct p b ∧ (pflOf b).dex = d) ↔ (IsPflAcct p a ∧ (pflOf a).dex = d))
    (credit : portfolioCredit b = portfolioCredit a) : KeyPres p d c post k := by
  constructor
  · rw [credit_lookup ha, credit_lookup hb, credit]
    simp only [live]
  · intro b' hl
    cases Option.some.inj (hb.symm.trans hl.1)
    exact ⟨a, ha, live.mp hl.2⟩

theorem sized {p d k : Pubkey} {a b : ChainAcct} {sz : Nat}
    (ha : c.accts k = some a) (hb : post.accts k = some b)
    (sa : a.data.size = sz) (sb : b.data.size = sz)
    (ne : sz ≠ portfolioLayout.totalSize.toNat) : KeyPres p d c post k := by
  have na : ¬ IsPflAcct p a := fun h => ne (sa.symm.trans h.2.1)
  have nb : ¬ IsPflAcct p b := fun h => ne (sb.symm.trans h.2.1)
  refine ⟨?_, fun _ hl => ?_⟩
  · simp only [credit_lookup ha, credit_lookup hb, na, nb, false_and, ite_false]
  · cases Option.some.inj (hb.symm.trans hl.1)
    exact (nb hl.2.1).elim

structure CreditFrame (c post : AccountDb) (dirty : Pubkey → Prop) : Prop where
  present : ∀ k a, ¬ dirty k → c.accts k = some a →
    ∃ b, post.accts k = some b ∧ b.owner = a.owner ∧ b.data = a.data
  absent : ∀ k, ¬ dirty k → c.accts k = none → ∀ b, post.accts k = some b →
    b.owner = Pubkey.zero ∧ b.data.size = 0

theorem framed {p d k : Pubkey} {D : Pubkey → Prop}
    (fr : CreditFrame c post D) (clean : ¬ D k) : KeyPres p d c post k := by
  cases ha : c.accts k with
  | none =>
    have no : ∀ a, post.accts k = some a → ¬ IsPflAcct p a := fun a hp live => by
      have sz := (fr.absent k clean ha a hp).2
      exact (by decide : (0 : Nat) ≠ 976) (sz.symm.trans live.2.1)
    refine ⟨?_, fun a hl => (no a hl.1 hl.2.1).elim⟩
    unfold portfolioCreditAt TypedChainSums.accountCreditAt
    rw [ha]
    cases hb : post.accts k with
    | none => rfl
    | some b => simp [no b hb]
  | some a =>
    obtain ⟨b, hb, ho, hd⟩ := fr.present k a clean ha
    apply pair ha hb
    · simp only [IsPflAcct, pflOf, ho, hd]
    · simp only [portfolioCredit, pflOf, hd]

theorem preserve (h : PortfolioSums w.progId c w.dexKey)
    (keys : ∀ k, KeyPres w.progId w.dexKey c post k)
    (capital : (dexOf (post.acctOrEmpty w.dexKey)).totalCapital =
      (dexOf (c.acctOrEmpty w.dexKey)).totalCapital) : PortfolioSums w.progId post w.dexKey := by
  obtain ⟨ks, nd, cover, hs⟩ := h
  refine ⟨ks, nd, ?_, ?_⟩
  · intro k a hl
    obtain ⟨old, ho⟩ := (keys k).2 a hl
    exact cover k old ho
  · rw [sumListMap_congr _ _ ks (fun k _ => (keys k).1), hs, capital]

theorem nonlive_key {p d k : Pubkey}
    (noPre : ∀ a, c.accts k = some a → ¬ IsPflAcct p a)
    (noPost : ∀ a, post.accts k = some a → ¬ IsPflAcct p a) : KeyPres p d c post k := by
  refine ⟨?_, fun a hl => (noPost a hl.1 hl.2.1).elim⟩
  unfold portfolioCreditAt accountCreditAt
  cases ha : c.accts k with
  | none =>
    cases hb : post.accts k with
    | none => rfl
    | some b => simp [noPost b hb]
  | some a =>
    cases hb : post.accts k with
    | none => simp [noPre a ha]
    | some b => simp [noPre a ha, noPost b hb]

theorem vault_frame {α : Type} {codec : TypedStructCodec α}
    {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint amount du su sz magic}
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (pre : PreGen codec b sz magic) (out : PostGen codec b src dst mint amount du su hCpi sPost) :
    ∀ k, k ≠ b.key 1 → KeyPres w.progId w.dexKey c (commitTx c metas signers sPost) k := by
  intro k ne
  by_cases h0 : k = b.key 0
  · subst k
    obtain ⟨a, ha, _, hs, _⟩ := out.dexCommit
    exact sized pre.dexPresent ha pre.dexSize (hs.trans pre.dexSize) (by decide)
  have tokSlotPres (i : Fin 7) (hi : i = src ∨ i = dst) :
      KeyPres w.progId w.dexKey c (commitTx c metas signers sPost) (b.key i) := by
    rcases out.tokProg with hTok1 | hTok22
    · let spl := out.spl hTok1
      rcases hi with rfl | rfl
      · obtain ⟨a, ha, _, sz, _⟩ := spl.srcCommit
        exact sized (token_slot_present spl.srcSize) ha spl.srcSize sz (by decide)
      · obtain ⟨a, ha, _, sz, _⟩ := spl.dstCommit
        exact sized (token_slot_present spl.dstSize) ha spl.dstSize sz (by decide)
    · by_cases hOwn : (b.acct i).owner = splToken2022ProgId
      · refine nonlive_key (fun a ha hm => ?_) (fun a' ha' hm => ?_)
        · have e : a.owner = splToken2022ProgId := (congrArg (·.owner) (acctOrEmpty_eq_of_lookup ha)).symm.trans hOwn
          exact w.hProgNe2022 (hm.1.symm.trans e)
        · exact out.tok22NoEsc hTok22 h22 i hi hOwn a' ha' hm.1
      · obtain ⟨hKeep, hKeepN⟩ := out.tok22Keep hTok22 i hi hOwn
        exact framed (D := fun x => x ≠ b.key i) ⟨fun _ a hn ha => by
          simp only [ne_eq, Decidable.not_not] at hn
          subst hn
          exact hKeep a ha,
          fun _ hn hNone a' ha' => by
            simp only [ne_eq, Decidable.not_not] at hn
            subst hn
            exact hKeepN hNone a' ha'⟩ (by simp)
  by_cases hs : k = b.key src
  · subst k
    exact tokSlotPres src (.inl rfl)
  by_cases hd : k = b.key dst
  · subst k
    exact tokSlotPres dst (.inr rfl)
  apply framed (D := fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key src ∨ k = b.key dst)
  · exact ⟨fun k a hn hp => by
      obtain ⟨a', ha, ho, hd⟩ := out.others k a (fun h => hn (.inl h))
        (fun h => hn (.inr (.inl h))) (fun h => hn (.inr (.inr (.inl h))))
        (fun h => hn (.inr (.inr (.inr h)))) hp
      exact ⟨a', ha, ho, hd⟩,
      fun k hn => out.othersNone k (fun h => hn (.inl h)) (fun h => hn (.inr (.inl h)))
        (fun h => hn (.inr (.inr (.inl h)))) (fun h => hn (.inr (.inr (.inr h))))⟩
  · simp only [h0, ne, hs, hd, or_self, not_false_eq_true]

theorem vault_capital {α : Type} {codec : TypedStructCodec α}
    {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint amount du su sz magic}
    (inv : w.Inv c) (pre : PreGen codec b sz magic)
    (out : PostGen codec b src dst mint amount du su hCpi sPost)
    (different : sz.toNat ≠ Dex.size.toNat)
    (same : ∀ d, (du d).totalCapital = d.totalCapital) :
    (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).totalCapital =
      (dexOf (c.acctOrEmpty w.dexKey)).totalCapital := by
  obtain ⟨d, _, hd, live, _⟩ := inv
  have ne {i : Fin 7} {sz : Nat} (hs : (b.acct i).data.size = sz)
      (hne : sz ≠ Dex.size.toNat) : w.dexKey ≠ b.key i := by
    intro eq
    have read : b.acct i = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, hd]
    exact hne (hs.symm.trans (read ▸ live.2.1))
  by_cases eq : w.dexKey = b.key 0
  · obtain ⟨a, ha, _, _, hr⟩ := out.dexCommit
    simp only [Chain.acctOrEmpty, eq, ha, pre.dexPresent, dexOf, hr, same]
  · rcases out.tokProg with hTok1 | hTok22
    · let spl := out.spl hTok1
      obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize different)
        (ne spl.srcSize (by decide)) (ne spl.dstSize (by decide)) hd
      simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]
    · by_cases hs : w.dexKey = b.key src
      · have not22 : (b.acct src).owner ≠ splToken2022ProgId := by
          have rd : b.acct src = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hs, hd]
          rw [rd, live.1]
          exact w.hProgNe2022
        obtain ⟨a, ha, _, bytes⟩ := (out.tok22Keep hTok22 src (.inl rfl) not22).1 d (hs ▸ hd)
        have hPre : c.acctOrEmpty w.dexKey = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
        have hPost : (commitTx c metas signers sPost).acctOrEmpty w.dexKey = a :=
          AgaveAuto.acctOrEmpty_eq_of_lookup (hs ▸ ha)
        simp only [hPost, hPre, dexOf, bytes]
      · by_cases hdst : w.dexKey = b.key dst
        · have not22 : (b.acct dst).owner ≠ splToken2022ProgId := by
            have rd : b.acct dst = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hdst, hd]
            rw [rd, live.1]
            exact w.hProgNe2022
          obtain ⟨a, ha, _, bytes⟩ := (out.tok22Keep hTok22 dst (.inr rfl) not22).1 d (hdst ▸ hd)
          have hPre : c.acctOrEmpty w.dexKey = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
          have hPost : (commitTx c metas signers sPost).acctOrEmpty w.dexKey = a :=
            AgaveAuto.acctOrEmpty_eq_of_lookup (hdst ▸ ha)
          simp only [hPost, hPre, dexOf, bytes]
        · obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize different) hs hdst hd
          simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]

theorem vault_market {b : TxSlotBundle c metas signers ix w.progId 7}
    {src dst mint amount du su}
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (inv : w.Inv c) (h : PortfolioSums w.progId c w.dexKey)
    (pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (out : PostGen (svm_codec Market) b src dst mint amount du su hCpi sPost)
    (same : ∀ d, (du d).totalCapital = d.totalCapital) :
    PortfolioSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  apply preserve h
  · intro k
    by_cases eq : k = b.key 1
    · subst k
      obtain ⟨a, ha, _, hs, _⟩ := out.stateCommit
      exact sized pre.stPresent ha pre.stSize (hs.trans pre.stSize) (by decide)
    · exact vault_frame h22 pre out k eq
  · exact vault_capital inv pre out (by decide) same

theorem vault_collateral {b : TxSlotBundle c metas signers ix w.progId 7}
    {src dst mint amount du su}
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (inv : w.Inv c) (h : PortfolioSums w.progId c w.dexKey)
    (pre : PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO)
    (out : PostGen (svm_codec PortfolioHeader) b src dst mint amount du su hCpi sPost)
    (link : (pflOf (b.acct 1)).dex = b.key 0)
    (fields : ∀ f, (su f).magic = f.magic ∧ (su f).dex = f.dex)
    (balance : w.dexKey = b.key 0 →
      (du (dexOf (b.acct 0))).totalCapital.toNat + portfolioCredit (b.acct 1) =
        (dexOf (b.acct 0)).totalCapital.toNat +
          ((su (pflOf (b.acct 1))).capital.toNat + (su (pflOf (b.acct 1))).totalLockedMm.toNat)) :
    PortfolioSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  obtain ⟨a, ha, ho, hs, hr⟩ := out.stateCommit
  change pflOf a = su (pflOf (b.acct 1)) at hr
  have oldLive : IsPflAcct w.progId (b.acct 1) := ⟨pre.stOwner, pre.stSize, pre.stMagic⟩
  have newLive : IsPflAcct w.progId a :=
    ⟨ho.trans pre.stOwner, hs.trans pre.stSize, (congrArg PortfolioHeader.magic hr).trans
      ((fields _).1.trans pre.stMagic)⟩
  have dexEq : (pflOf a).dex = (pflOf (b.acct 1)).dex :=
    (congrArg PortfolioHeader.dex hr).trans (fields _).2
  apply h.of_single_update (key := b.key 1)
  · intro k a hl
    by_cases eq : k = b.key 1
    · exact Or.inl eq
    · exact Or.inr ((vault_frame h22 pre out k eq).2 a hl)
  · exact fun k ne => (vault_frame h22 pre out k ne).1
  · rw [credit_lookup pre.stPresent, credit_lookup ha]
    simp only [oldLive, newLive, true_and, dexEq, link]
    by_cases eq : w.dexKey = b.key 0
    · obtain ⟨d, hd, _, _, read⟩ := out.dexCommit
      have cap := balance eq
      simp only [Chain.acctOrEmpty, eq, hd, pre.dexPresent, dexOf, read]
      simp only [ite_true, portfolioCredit, hr] at cap ⊢
      exact cap
    · have unchanged : (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).totalCapital =
          (dexOf (c.acctOrEmpty w.dexKey)).totalCapital := by
        obtain ⟨d, _, hd, live, _⟩ := inv
        have ne {i : Fin 7} {sz : Nat} (hs : (b.acct i).data.size = sz)
            (hne : sz ≠ Dex.size.toNat) : w.dexKey ≠ b.key i := by
          intro he
          have rd : b.acct i = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← he, hd]
          exact hne (hs.symm.trans (rd ▸ live.2.1))
        rcases out.tokProg with hTok1 | hTok22
        · let spl := out.spl hTok1
          obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize (by decide))
            (ne spl.srcSize (by decide)) (ne spl.dstSize (by decide)) hd
          simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]
        · by_cases hs : w.dexKey = b.key src
          · have not22 : (b.acct src).owner ≠ splToken2022ProgId := by
              have rd : b.acct src = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hs, hd]
              rw [rd, live.1]
              exact w.hProgNe2022
            obtain ⟨a, ha, _, bytes⟩ := (out.tok22Keep hTok22 src (.inl rfl) not22).1 d (hs ▸ hd)
            have hPre : c.acctOrEmpty w.dexKey = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
            have hPost : (commitTx c metas signers sPost).acctOrEmpty w.dexKey = a :=
              AgaveAuto.acctOrEmpty_eq_of_lookup (hs ▸ ha)
            simp only [hPost, hPre, dexOf, bytes]
          · by_cases hdst : w.dexKey = b.key dst
            · have not22 : (b.acct dst).owner ≠ splToken2022ProgId := by
                have rd : b.acct dst = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hdst, hd]
                rw [rd, live.1]
                exact w.hProgNe2022
              obtain ⟨a, ha, _, bytes⟩ := (out.tok22Keep hTok22 dst (.inr rfl) not22).1 d (hdst ▸ hd)
              have hPre : c.acctOrEmpty w.dexKey = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
              have hPost : (commitTx c metas signers sPost).acctOrEmpty w.dexKey = a :=
                AgaveAuto.acctOrEmpty_eq_of_lookup (hdst ▸ ha)
              simp only [hPost, hPre, dexOf, bytes]
            · obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize (by decide)) hs hdst hd
              simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]
      simp only [Ne.symm eq, ite_false, Nat.add_zero, unchanged]

theorem data_pres {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (dirty : List Nat) (inv : w.Inv c) (h : PortfolioSums w.progId c w.dexKey)
    (mem : MemStackOr b.sPre sPost (b.inDirtyDataSlots dirty))
    (slots : ∀ i : Fin n, i.val ∈ dirty → b.nonDup i = true ∧
      metaIsWritable metas (b.key i) = true ∧ c.accts (b.key i) = some (b.acct i) ∧
      (b.acct i).data.size ≠ portfolioLayout.totalSize.toNat)
    (cap : ∀ i : Fin n, i.val ∈ dirty → b.key i = w.dexKey →
      (Dex.read sPost (b.dataPtr i.val)).totalCapital = (dexOf (b.acct i)).totalCapital) :
    PortfolioSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  let D k := ∃ i : Fin n, i.val ∈ dirty ∧ k = b.key i
  have fr := accountFrame_of_avoid b.hB rfl mem
    (SlotsAvoid.of_dirtyDataSlots (b := b) (dirty := D) (slots := dirty) fun i hi => ⟨i, hi, rfl⟩)
  have read (i : Fin n) (hi : i.val ∈ dirty) :=
    readback_of_header (b := b) ⟨(slots i hi).1, (slots i hi).2.1⟩
      (b.hdr_unchanged_of_inDirtyDataSlots mem (slots i hi).1)
  apply preserve h
  · intro k
    by_cases hit : D k
    · obtain ⟨i, hi, rfl⟩ := hit
      have rd := (read i hi).1
      exact sized (slots i hi).2.2.1 rd.lookup rfl rd.data_size_eq (slots i hi).2.2.2
    · exact framed ⟨fun k a hn ha => by
        obtain ⟨a', ha', ho, hd, _⟩ := fr.present k a hn ha
        exact ⟨a', ha', ho, hd⟩, fr.absent⟩ hit
  · obtain ⟨d, _, hd, live, _⟩ := inv
    by_cases hit : D w.dexKey
    · obtain ⟨i, hi, eq⟩ := hit
      have rd := (read i hi).1
      have old : b.acct i = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, hd]
      have fit : Dex.size.toNat ≤ (b.acct i).data.size := old ▸ Nat.le_of_eq live.2.1.symm
      have hr : dexOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) =
          Dex.read sPost (b.dataPtr i.val) := rd.readStruct (svm_codec Dex) fit
      simpa only [eq, hr, TxSlotBundle.acct] using cap i hi eq.symm
    · obtain ⟨d', hd', _, bytes, _⟩ := fr.present _ _ hit hd
      simp only [Chain.acctOrEmpty, hd', hd, dexOf, bytes]

theorem span_dirty {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i : Fin n) (nd : b.nonDup i = true) {a : ChainAcct} {sz : UInt64}
    (ha : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat) :
    ∀ x, inSpan (b.dataPtr i.val) sz x → b.inDirtyDataSlots [i.val] x :=
  fun _ hx => in_slot_dirty nd (by simp) ha hs hx

theorem market_pres {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i : Fin n) {a : ChainAcct} (nd : b.nonDup i = true) (wr : metaIsWritable metas (b.key i) = true)
    (ha : c.accts (b.key i) = some a) (sz : a.data.size = Market.size.toNat)
    (inv : w.Inv c) (h : PortfolioSums w.progId c w.dexKey)
    (mem : MemStackOr b.sPre sPost (inSpan (b.dataPtr i.val) Market.size)) :
    PortfolioSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  have rd : b.acct i = a := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
  apply data_pres b [i.val] inv h (mem.weaken (span_dirty b i nd ha sz))
  · intro j hj
    have eq : j = i := Fin.ext (List.mem_singleton.mp hj)
    subst j
    exact ⟨nd, wr, rd ▸ ha, rd ▸ sz ▸ by decide⟩
  · intro j hj eq
    have same : j = i := Fin.ext (List.mem_singleton.mp hj)
    subst j
    obtain ⟨d, _, hd, live, _⟩ := inv
    have same : a = d := Option.some.inj (ha.symm.trans (eq ▸ hd))
    exact (by decide : Market.size.toNat ≠ Dex.size.toNat) (sz.symm.trans (same ▸ live.2.1)) |>.elim

theorem one_pres {key : Pubkey} (inv : w.Inv c) (h : PortfolioSums w.progId c w.dexKey)
    (fr : CreditFrame c post (· = key)) (ne : w.dexKey ≠ key)
    (credit : portfolioCreditAt w.progId w.dexKey post key = portfolioCreditAt w.progId w.dexKey c key) :
    PortfolioSums w.progId post w.dexKey := by
  apply h.of_single_update (key := key)
  · intro k a hl
    by_cases eq : k = key
    · exact Or.inl eq
    · exact Or.inr ((framed fr eq).2 a hl)
  · exact fun k hn => (framed fr hn).1
  · obtain ⟨d, _, hd, _⟩ := inv
    obtain ⟨d', hd', _, bytes⟩ := fr.present _ _ ne hd
    simp only [Chain.acctOrEmpty, hd', hd, dexOf, bytes, credit]

theorem avoid_frame {W : Ptr → Prop} {D : Pubkey → Prop}
    (bounds : AgaveTxBounds c metas signers ix)
    (mem : MemStackOr (serializeTx c metas signers ix w.progId) sPost W)
    (avoid : SlotsAvoid c metas signers D W) : CreditFrame c (commitTx c metas signers sPost) D := by
  have fr := accountFrame_of_avoid bounds rfl mem avoid
  exact ⟨fun k a hn ha => by
    obtain ⟨a', ha', ho, hd, _⟩ := fr.present k a hn ha
    exact ⟨a', ha', ho, hd⟩, fr.absent⟩

open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
theorem sweep_capital {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (h : sweepResolvedDust d m s = .ok () t) :
    (Dex.read t d).totalCapital = (Dex.read s d).totalCapital := by
  let f := pf.leg (i := 0) (by decide)
  have c : Ctx s s d m p (legPtrAt p 0) (Dex.read s d) (Market.read s m)
      (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)) := ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
  unfold sweepResolvedDust at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize tailEq : (Market.get_status m >>= _) = tail at h
    have finish {st : SvmState} {DX : Dex} {MX : Market}
        (c : Ctx s st d m p (legPtrAt p 0) DX MX (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)))
        (eq : DX.totalCapital = (Dex.read s d).totalCapital) (h : tail st = .ok () t) :
        (Dex.read t d).totalCapital = (Dex.read s d).totalCapital := by
      rw [← tailEq] at h
      repeat' (first | ctx_peel_step h | split at h)
      all_goals
        fin
        rw [c.rd]
        exact eq
    repeat' (first | ctx_peel_step h | split at h)
    all_goals exact finish c rfl h
  · fin
    rw [c.rd]

theorem dex_market_pres {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i j : Fin n) {d m : ChainAcct} (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    (wi : metaIsWritable metas (b.key i) = true) (wj : metaIsWritable metas (b.key j) = true)
    (hd : c.accts (b.key i) = some d) (hm : c.accts (b.key j) = some m)
    (dl : IsDexAcct w.progId d) (sm : m.data.size = Market.size.toNat)
    (inv : w.Inv c) (h : PortfolioSums w.progId c w.dexKey)
    (mem : MemStackOr b.sPre sPost (fun x =>
      inSpan (b.dataPtr i.val) Dex.size x ∨ inSpan (b.dataPtr j.val) Market.size x))
    (cap : (Dex.read sPost (b.dataPtr i.val)).totalCapital = (dexOf d).totalCapital) :
    PortfolioSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  have rd : b.acct i = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, hd]
  have rm : b.acct j = m := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, hm]
  apply data_pres b [i.val, j.val] inv h (mem.weaken fun _ hx =>
    hx.elim (in_slot_dirty ni (by simp) hd dl.2.1) (in_slot_dirty nj (by simp) hm sm))
  · intro k hk
    rcases List.mem_cons.mp hk with eq | eq
    · have eq : k = i := Fin.ext eq
      subst k
      exact ⟨ni, wi, rd ▸ hd, rd ▸ dl.2.1 ▸ by decide⟩
    · have eq : k = j := Fin.ext (List.mem_singleton.mp eq)
      subst k
      exact ⟨nj, wj, rm ▸ hm, rm ▸ sm ▸ by decide⟩
  · intro k hk eq
    rcases List.mem_cons.mp hk with same | same
    · have same : k = i := Fin.ext same
      subst k
      exact rd ▸ cap
    · have same : k = j := Fin.ext (List.mem_singleton.mp same)
      subst k
      obtain ⟨d', _, hd', live, _⟩ := inv
      have same : m = d' := Option.some.inj (hm.symm.trans (eq ▸ hd'))
      exact (by decide : Market.size.toNat ≠ Dex.size.toNat) (sm.symm.trans (same ▸ live.2.1)) |>.elim

theorem key_ne_dex {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i : Fin n) {a : ChainAcct} (inv : w.Inv c) (ha : c.accts (b.key i) = some a)
    (sz : a.data.size ≠ Dex.size.toNat) : w.dexKey ≠ b.key i := by
  obtain ⟨d, _, hd, live, _⟩ := inv
  intro eq
  cases Option.some.inj (ha.symm.trans (eq ▸ hd))
  exact sz live.2.1

theorem close_zero
    (b : Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix w.progId)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () sPost)
    {a : ChainAcct} (ha : c.accts b.accKey = some a) (live : IsPflAcct w.progId a) :
    portfolioCredit a = 0 := by
  obtain ⟨⟨_, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, bx, rfl, rfl, rfl, rfl, rfl⟩ := Core.SimpleOps.CloseAccountAccs.unpack_sound bounds unpack
  have lookup : c.accts (bx.tx.key 0) = some a := by
    change c.accts (b.tx.key 0) = some a at ha
    exact ha
  clear b ha unpack
  dsimp only at run
  iterate 3 svm_peel_step run
  obtain ⟨⟨⟩, _, hk, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := (requireKeyNe_ok_iff ..).mp hk
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  svm_peel_all run
  have rd : bx.tx.acct 0 = a := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, lookup]
  have hp := PortfolioHeader.readBytes_eq_read_pre bx.tx bx.acc_nonDup
    (show PortfolioHeader.size.toNat ≤ (bx.tx.acct 0).data.size by
      rw [rd, live.2.1]
      decide)
  have magic := (congrArg PortfolioHeader.magic hp).symm.trans (rd ▸ live.2.2)
  simp only [PortfolioHeader.read, PortfolioHeader.magicOff, u64_add_0] at magic
  simp only [PortfolioHeader.magicOff, u64_add_0] at run
  simp only [TxSlotBundle.sPre, TxSlotBundle.dataPtr] at magic
  rw [magic] at run
  simp only [beq_self_eq_true, ↓reduceIte] at run
  svm_peel_step run
  obtain ⟨⟨⟩, _, owner, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := (PortfolioHeader.require_owner_ok_iff ..).mp owner
  svm_peel_all run
  have guards : (((bx.tx.sPre.readU64 (bx.tx.dataPtr 0 + PortfolioHeader.capitalOff) = 0 ∧
    bx.tx.sPre.readU64 (bx.tx.dataPtr 0 + PortfolioHeader.totalLockedMmOff) = 0) ∧
    bx.tx.sPre.readU64 (bx.tx.dataPtr 0 + PortfolioHeader.totalMmOff) = 0) ∧
    bx.tx.sPre.readU64 (bx.tx.dataPtr 0 + PortfolioHeader.totalImOff) = 0) := by assumption
  have capital : (pflOf a).capital = 0 := by
    rw [← rd]
    exact (congrArg PortfolioHeader.capital hp).trans guards.1.1.1
  have locked : (pflOf a).totalLockedMm = 0 := by
    rw [← rd]
    exact (congrArg PortfolioHeader.totalLockedMm hp).trans guards.1.1.2
  simp only [portfolioCredit, capital, locked, UInt64.toNat_zero, Nat.zero_add]

theorem initDex_sums (inv : w.Inv c) (h : PortfolioSums w.progId c w.dexKey)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : LiveOp.initDex.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    PortfolioSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  obtain ⟨b, _, _, _, old, mid, hd, sd, mg, wd, wv, vsz, len, mem, header, tail⟩ :=
    initDex_effect bounds policy (Or.inr ⟨w.hProgNe2022, h22⟩) (fun h => initDex_unpack_default h) run
  have nd := b.allNonDup
  have tailHead : AccMemUnchanged mid sPost (b.tx.slotPtr 0) 88 := by
    apply tail.accMemUnchanged ((WireAuto.CpiBufAuto.inAccMem_slot (nd 0)).spanValid (by
      change 88 ≤ 88 + _ + _
      omega))
    intro x hx hit
    exact (Nat.not_le_of_lt hx.2)
      (dataPtr_toNat_of_lt (FrameAuto.header_end_lt (b := b.tx) (nd 0)) ▸ hit.1)
  have read : SlotReadback b.tx sPost 0 := (readback_of_header ⟨nd 0, wd⟩ (header.trans tailHead)).1
  have full := (tail.weaken (span_dirty b.tx 0 (nd 0) hd sd)).weaken
    fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots
  have same := (b.tx.slot_unchanged_of_memStackOr full (nd 3) (by decide)).1.readU64
    (off := ABI.accDataLenOffset) (b.tx.slot_spanValid (nd 3)).2 (vsz ▸ by decide)
  have len' : (sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat ≤ 165 := by
    change mid.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) =
      sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) at same
    have h165 : (165 : UInt64).toNat = 165 := rfl
    have hLe := UInt64.le_iff_toNat_le.mp len
    rw [← same]
    omega
  have vp : (commitTx c metas signers sPost).accts b.vaultPdaKey = some
      (readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3) (b.tx.acct 3).executable) :=
    commitTx_writable_at_slot c metas signers sPost wv
      (Nat.lt_of_lt_of_le (3 : Fin 6).isLt b.tx.hLen) rfl (b.tx.hNonDup 3 (nd 3))
  have vpost : (readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3)
      (b.tx.acct 3).executable).data.size ≤ 165 := by
    rw [readChainAcctFromSlot_size]
    exact len'
  let D k := k = b.dexKey ∨ k = b.vaultPdaKey
  have inside : FrameAuto.WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    FrameAuto.slot_subspan (nd 3)
      (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  have avoidD : SlotsAvoid c metas signers D (inSpan b.dexData Dex.size) :=
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0]) fun i hi =>
      Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))).mono
        (span_dirty b.tx 0 (nd 0) hd sd)
  have avoidV : SlotsAvoid c metas signers D (inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213) :=
    (SlotsAvoid.of_dirtySlots (b := b.tx) (slots := [3]) fun i hi =>
      Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))).mono fun _ hit =>
        ⟨3, by decide, nd 3, slot_contains_span inside hit⟩
  have fr := avoid_frame bounds (mem.trans tail)
    (((lamports_avoid b.tx (nd 1)).union avoidV).union avoidD)
  have neD : w.dexKey ≠ b.dexKey := by
    obtain ⟨d, _, hd', live, _⟩ := inv
    intro eq
    cases Option.some.inj (hd.symm.trans (eq ▸ hd'))
    exact (by decide : MAGIC_DEX ≠ 0) (live.2.2.symm.trans mg)
  have neV : w.dexKey ≠ b.vaultPdaKey := by
    obtain ⟨d, _, hd', live, _⟩ := inv
    intro eq
    have hv : c.accts b.vaultPdaKey = some d := eq ▸ hd'
    have rd : b.tx.acct 3 = d := AgaveAuto.acctOrEmpty_eq_of_lookup hv
    exact (by decide : (0 : Nat) ≠ Dex.size.toNat) (vsz.symm.trans (rd ▸ live.2.1))
  apply preserve h
  · intro k
    by_cases eqD : k = b.dexKey
    · subst k
      have rd : b.tx.acct 0 = old := AgaveAuto.acctOrEmpty_eq_of_lookup hd
      exact sized hd read.lookup sd (read.data_size_eq.trans (rd ▸ sd)) (by decide)
    by_cases eqV : k = b.vaultPdaKey
    · subst k
      apply nonlive_key
      · intro a ha hl
        have rd : b.tx.acct 3 = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
        exact (by decide : (0 : Nat) ≠ 976) (vsz.symm.trans (rd ▸ hl.2.1))
      · intro a ha hl
        cases Option.some.inj (vp.symm.trans ha)
        have hSz : portfolioLayout.totalSize.toNat = 976 := by decide
        have := hl.2.1
        omega
    · exact framed fr (not_or.mpr ⟨eqD, eqV⟩)
  · obtain ⟨d, _, hd', _⟩ := inv
    obtain ⟨d', hp, _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨neD, neV⟩) hd'
    simp only [Chain.acctOrEmpty, hp, hd', dexOf, bytes]
end Percolator.Verify.TypedChainSums.Transport
#eval show Lean.Elab.Command.CommandElabM Unit from Lean.Elab.Command.liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedChainSums.Transport."
