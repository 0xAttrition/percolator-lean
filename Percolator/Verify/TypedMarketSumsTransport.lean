import Percolator.Verify.TypedChainSums
/-! Finite market-credit sums, commit frames, and local lifecycle field effects. -/
namespace Percolator.Verify.TypedChainSums
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedChainSums.Transport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open Core.SimpleOps Percolator.TypedAccounts PeelFrameAuto WireAuto.CpiBufAuto SymExec SvmPeel FrameAuto
variable {w : TypedWorld} {c post : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
theorem MarketSums.market_le_dexMarketCredit {p d key : Pubkey} {db : AccountDb} {a : ChainAcct}
    (h : MarketSums p db d) (live : MarketAt p d db key a) :
    marketCredit a ≤ dexMarketCredit (dexOf (db.acctOrEmpty d)) := by
  obtain ⟨keys, _, cover, hs⟩ := h
  have le := sumListMap_mem_le (marketCreditAt p d db) keys (cover key a live)
  rw [hs, marketCreditAt, accountCreditAt, live.1] at le
  simpa only [ite_eq_left live.2] using le

theorem MarketSums.of_accts_eq {p d : Pubkey} {db post : AccountDb}
    (h : MarketSums p db d) (eq : post.accts = db.accts) : MarketSums p post d := by
  cases db
  cases eq
  exact h
private theorem MarketSums.with_key {p d key : Pubkey} {db : AccountDb}
    (h : MarketSums p db d) :
    ∃ keys : List Pubkey, keys.Nodup ∧ key ∈ keys ∧
      (∀ k a, MarketAt p d db k a → k ∈ keys) ∧
      sumListMap (marketCreditAt p d db) keys = dexMarketCredit (dexOf (db.acctOrEmpty d)) := by
  classical
  obtain ⟨keys, nd, cover, hs⟩ := h
  by_cases mem : key ∈ keys
  · exact ⟨keys, nd, mem, cover, hs⟩
  · have zero : marketCreditAt p d db key = 0 := by
      unfold marketCreditAt accountCreditAt
      cases ha : db.accts key with
      | none => rfl
      | some a =>
        have no : ¬ (IsMktAcct p a ∧ (mktOf a).dex = d) := fun live => mem (cover key a ⟨ha, live⟩)
        simp [no]
    exact ⟨key :: keys, List.nodup_cons.mpr ⟨mem, nd⟩, by simp,
      fun k a live => List.mem_cons_of_mem _ (cover k a live), by simp [sumListMap, zero, hs]⟩
/-- One changed market credit, with an exact natural-number DEX bucket delta. -/
theorem MarketSums.of_single_update {p d key : Pubkey} {db post : AccountDb}
    (h : MarketSums p db d)
    (cover : ∀ k a, MarketAt p d post k a → k = key ∨ ∃ old, MarketAt p d db k old)
    (other : ∀ k, k ≠ key → marketCreditAt p d post k = marketCreditAt p d db k)
    (delta : dexMarketCredit (dexOf (post.acctOrEmpty d)) + marketCreditAt p d db key =
      dexMarketCredit (dexOf (db.acctOrEmpty d)) + marketCreditAt p d post key) :
    MarketSums p post d := by
  classical
  obtain ⟨keys, nd, mem, hc, hs⟩ := h.with_key (key := key)
  have update := sumListMap_update_nodup (marketCreditAt p d db) keys key
    (marketCreditAt p d post key) nd mem
  have eq := sumListMap_congr (marketCreditAt p d post)
    (fun k => if k = key then marketCreditAt p d post key else marketCreditAt p d db k)
    keys fun k _ => by
      by_cases he : k = key
      · simp [he]
      · simp [he, other k he]
  refine ⟨keys, nd, fun k a live => ?_, ?_⟩
  · rcases cover k a live with he | ⟨old, hl⟩
    · exact he ▸ mem
    · exact hc k old hl
  · omega
/-- Adding a fresh zero-credit market does not change the finite sum. -/
theorem MarketSums.of_zero_credit_init {p d key : Pubkey} {db post : AccountDb} {a : ChainAcct}
    (h : MarketSums p db d) (fresh : ∀ old, ¬ MarketAt p d db key old)
    (live : MarketAt p d post key a) (zero : marketCredit a = 0)
    (other : ∀ k, k ≠ key → post.accts k = db.accts k)
    (credit : dexMarketCredit (dexOf (post.acctOrEmpty d)) = dexMarketCredit (dexOf (db.acctOrEmpty d))) :
    MarketSums p post d := by
  apply h.of_single_update (key := key)
  · intro k old hl
    by_cases eq : k = key
    · exact Or.inl eq
    · exact Or.inr ⟨old, (other k eq).symm.trans hl.1, hl.2⟩
  · intro k ne
    simp only [marketCreditAt, accountCreditAt, other k ne]
  · have pre : marketCreditAt p d db key = 0 := by
      unfold marketCreditAt accountCreditAt
      cases ha : db.accts key with
      | none => rfl
      | some old =>
        exact ite_eq_right (fun hl => fresh old ⟨ha, hl⟩)
    rw [pre, credit]
    simp only [marketCreditAt, accountCreditAt, live.1, ite_eq_left live.2, zero, Nat.add_zero]
/-- Retiring a zero-credit market leaves its old key available as a zero summand. -/
theorem MarketSums.of_zero_credit_close {p d key : Pubkey} {db post : AccountDb} {a : ChainAcct}
    (h : MarketSums p db d) (live : MarketAt p d db key a) (zero : marketCredit a = 0)
    (retired : ∀ old, ¬ MarketAt p d post key old)
    (other : ∀ k, k ≠ key → post.accts k = db.accts k)
    (credit : dexMarketCredit (dexOf (post.acctOrEmpty d)) = dexMarketCredit (dexOf (db.acctOrEmpty d))) :
    MarketSums p post d := by
  apply h.of_single_update (key := key)
  · intro k old hl
    by_cases eq : k = key
    · exact Or.inl eq
    · exact Or.inr ⟨old, (other k eq).symm.trans hl.1, hl.2⟩
  · intro k ne
    simp only [marketCreditAt, accountCreditAt, other k ne]
  · have gone : marketCreditAt p d post key = 0 := by
      unfold marketCreditAt accountCreditAt
      cases ha : post.accts key with
      | none => rfl
      | some old =>
        exact ite_eq_right (fun hl => retired old ⟨ha, hl⟩)
    rw [gone, credit]
    simp only [marketCreditAt, accountCreditAt, live.1, ite_eq_left live.2, zero, Nat.add_zero]
private theorem MarketSums.accountCreditAt_external {w : TypedWorld} {ext key : Pubkey} {db post : AccountDb}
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
theorem MarketSums.of_external {w : TypedWorld} {ext : Pubkey} {db post : AccountDb}
    (h : MarketSums w.progId db w.dexKey) (inv : w.Inv db) (ne : ext ≠ w.progId)
    (step : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post) :
    MarketSums w.progId post w.dexKey := by
  obtain ⟨keys, nd, cover, hs⟩ := h
  obtain ⟨dex, _, hd, owned, _⟩ := inv
  obtain ⟨_, _, hd'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned ne step hd owned.1
  have own (a : ChainAcct) (ha : IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey) :
      a.owner = w.progId ∧ byteArrayReadU32 a.data 0 ≠ 0 :=
    ⟨ha.1.1, fun e => absurd (ha.1.2.2.symm.trans e) (by decide)⟩
  have dexEq : dexOf (post.acctOrEmpty w.dexKey) = dexOf (db.acctOrEmpty w.dexKey) := by
    simp only [Chain.acctOrEmpty, hd', hd]
    rfl
  refine ⟨keys, nd, ?_, dexEq ▸ hs ▸ sumListMap_congr _ _ keys fun _ _ =>
    MarketSums.accountCreditAt_external ne step own (fun _ _ => Iff.rfl) (fun _ _ => rfl)⟩
  intro k a ha
  obtain ⟨old, _, ho, _, rfl⟩ := ext_backtrack ne step ha.1 (own a ha.2).1 (own a ha.2).2
  exact cover k old ⟨ho, ha.2⟩
end Percolator.Verify.TypedChainSums
namespace Percolator.Verify.TypedMarketSumsTransport
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedChainSums.Transport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open Core.SimpleOps Percolator.TypedAccounts PeelFrameAuto WireAuto.CpiBufAuto SymExec SvmPeel FrameAuto
variable {w : TypedWorld} {c post : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
def KeyPres (p d : Pubkey) (c post : AccountDb) (k : Pubkey) : Prop :=
  marketCreditAt p d post k = marketCreditAt p d c k ∧
    ∀ a, MarketAt p d post k a → ∃ old, MarketAt p d c k old

theorem credit_lookup {p d k : Pubkey} {db : AccountDb} {a : ChainAcct}
    (ha : db.accts k = some a) : marketCreditAt p d db k =
      if IsMktAcct p a ∧ (mktOf a).dex = d then marketCredit a else 0 := by
  unfold marketCreditAt
  unfold TypedChainSums.accountCreditAt
  rw [ha]
  by_cases hl : IsMktAcct p a ∧ (mktOf a).dex = d
  · simp [hl]
  · simp [hl]

theorem pair {p d k : Pubkey} {a b : ChainAcct}
    (ha : c.accts k = some a) (hb : post.accts k = some b)
    (live : (IsMktAcct p b ∧ (mktOf b).dex = d) ↔ (IsMktAcct p a ∧ (mktOf a).dex = d))
    (credit : marketCredit b = marketCredit a) : KeyPres p d c post k := by
  constructor
  · rw [credit_lookup ha, credit_lookup hb, credit]
    simp only [live]
  · intro b' hl
    cases Option.some.inj (hb.symm.trans hl.1)
    exact ⟨a, ha, live.mp hl.2⟩

theorem sized {p d k : Pubkey} {a b : ChainAcct} {sz : Nat}
    (ha : c.accts k = some a) (hb : post.accts k = some b)
    (sa : a.data.size = sz) (sb : b.data.size = sz)
    (ne : sz ≠ Market.size.toNat) : KeyPres p d c post k := by
  have na : ¬ IsMktAcct p a := fun h => ne (sa.symm.trans h.2.1)
  have nb : ¬ IsMktAcct p b := fun h => ne (sb.symm.trans h.2.1)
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
    have no : ∀ a, post.accts k = some a → ¬ IsMktAcct p a := fun a hp live => by
      have sz := (fr.absent k clean ha a hp).2
      exact (by decide : (0 : Nat) ≠ Market.size.toNat) (sz.symm.trans live.2.1)
    refine ⟨?_, fun a hl => (no a hl.1 hl.2.1).elim⟩
    unfold marketCreditAt TypedChainSums.accountCreditAt
    rw [ha]
    cases hb : post.accts k with
    | none => rfl
    | some b => simp [no b hb]
  | some a =>
    obtain ⟨b, hb, ho, hd⟩ := fr.present k a clean ha
    apply pair ha hb
    · simp only [IsMktAcct, mktOf, ho, hd]
    · simp only [marketCredit, mktOf, hd]

theorem preserve (h : MarketSums w.progId c w.dexKey)
    (keys : ∀ k, KeyPres w.progId w.dexKey c post k)
    (credit : dexMarketCredit (dexOf (post.acctOrEmpty w.dexKey)) =
      dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey))) : MarketSums w.progId post w.dexKey := by
  obtain ⟨ks, nd, cover, hs⟩ := h
  refine ⟨ks, nd, ?_, ?_⟩
  · intro k a hl
    obtain ⟨old, ho⟩ := (keys k).2 a hl
    exact cover k old ho
  · rw [sumListMap_congr _ _ ks (fun k _ => (keys k).1), hs, credit]

theorem nonlive_key {p d k : Pubkey}
    (noPre : ∀ a, c.accts k = some a → ¬ IsMktAcct p a)
    (noPost : ∀ a, post.accts k = some a → ¬ IsMktAcct p a) : KeyPres p d c post k := by
  refine ⟨?_, fun a hl => (noPost a hl.1 hl.2.1).elim⟩
  unfold marketCreditAt accountCreditAt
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
    (same : ∀ d, dexMarketCredit (du d) = dexMarketCredit d) :
    dexMarketCredit (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)) =
      dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey)) := by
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
    (inv : w.Inv c) (h : MarketSums w.progId c w.dexKey)
    (pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (out : PostGen (svm_codec Market) b src dst mint amount du su hCpi sPost)
    (link : (mktOf (b.acct 1)).dex = b.key 0)
    (fields : ∀ f, (su f).magic = f.magic ∧ (su f).dex = f.dex)
    (balance : w.dexKey = b.key 0 →
      dexMarketCredit (du (dexOf (b.acct 0))) + marketCredit (b.acct 1) =
        dexMarketCredit (dexOf (b.acct 0)) +
          ((su (mktOf (b.acct 1))).insurance.toNat + (su (mktOf (b.acct 1))).buffer.toNat +
            (su (mktOf (b.acct 1))).rewardAccrued.toNat)) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  obtain ⟨a, ha, ho, hs, hr⟩ := out.stateCommit
  change mktOf a = su (mktOf (b.acct 1)) at hr
  have oldLive : IsMktAcct w.progId (b.acct 1) := ⟨pre.stOwner, pre.stSize, pre.stMagic⟩
  have newLive : IsMktAcct w.progId a :=
    ⟨ho.trans pre.stOwner, hs.trans pre.stSize, (congrArg Market.magic hr).trans
      ((fields _).1.trans pre.stMagic)⟩
  have dexEq : (mktOf a).dex = (mktOf (b.acct 1)).dex :=
    (congrArg Market.dex hr).trans (fields _).2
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
      simp only [ite_true, marketCredit, hr] at cap ⊢
      exact cap
    · have unchanged : dexMarketCredit (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)) =
          dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey)) := by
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

def mc (m : Market) : Nat := m.insurance.toNat + m.buffer.toNat + m.rewardAccrued.toNat
open Core.Kernels Core.Kernels.Specs in
theorem sweep_delta {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (h : sweepResolvedDust d m s = .ok () t) :
    dexMarketCredit (Dex.read t d) + mc (Market.read s m) =
      dexMarketCredit (Dex.read s d) + mc (Market.read t m) := by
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
        (eq : dexMarketCredit DX + mc (Market.read s m) = dexMarketCredit (Dex.read s d) + mc MX)
        (h : tail st = .ok () t) :
        dexMarketCredit (Dex.read t d) + mc (Market.read s m) =
          dexMarketCredit (Dex.read s d) + mc (Market.read t m) := by
      rw [← tailEq] at h
      repeat' (first | ctx_peel_step h | split at h)
      all_goals
        fin
        rw [c.rd, c.rm]
        simp only [dexMarketCredit, mc] at eq ⊢
        dsimp only at *
        try simp (discharger := omega) only [MathAuto.toNat_add_eq, MathAuto.toNat_sub_eq, UInt64.toNat_zero]
        all_goals omega
    repeat' (first | ctx_peel_step h | split at h)
    all_goals
      apply finish c _ h
      simp only [dexMarketCredit, mc]
      try simp (discharger := omega) only [MathAuto.toNat_add_eq]
      all_goals omega
  · fin
    rw [c.rd, c.rm]
theorem span_dirty {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i : Fin n) (nd : b.nonDup i = true) {a : ChainAcct} {sz : UInt64}
    (ha : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat) :
    ∀ x, inSpan (b.dataPtr i.val) sz x → b.inDirtyDataSlots [i.val] x :=
  fun _ hx => in_slot_dirty nd (by simp) ha hs hx

theorem one_pres {key : Pubkey} (inv : w.Inv c) (h : MarketSums w.progId c w.dexKey)
    (fr : CreditFrame c post (· = key)) (ne : w.dexKey ≠ key)
    (credit : marketCreditAt w.progId w.dexKey post key = marketCreditAt w.progId w.dexKey c key) :
    MarketSums w.progId post w.dexKey := by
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

theorem initDex_sums (inv : w.Inv c) (h : MarketSums w.progId c w.dexKey)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : LiveOp.initDex.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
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
        exact (by decide : (0 : Nat) ≠ Market.size.toNat) (vsz.symm.trans (rd ▸ hl.2.1))
      · intro a ha hl
        have hSz : 165 < Market.size.toNat := by decide
        cases Option.some.inj (vp.symm.trans ha)
        have := hl.2.1
        omega
    · exact framed fr (not_or.mpr ⟨eqD, eqV⟩)
  · obtain ⟨d, _, hd', _⟩ := inv
    obtain ⟨d', hp, _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨neD, neV⟩) hd'
    simp only [Chain.acctOrEmpty, hp, hd', dexOf, bytes]
theorem mc_congr {a b : Market} (hi : a.insurance = b.insurance) (hb : a.buffer = b.buffer)
    (hr : a.rewardAccrued = b.rewardAccrued) : mc a = mc b := by simp only [mc, hi, hb, hr]
def mk (m : Market) := (m.magic, m.dex, mc m)
private theorem specVia {α β : Type} {act : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {r : β}
    {P : α → SvmState → Prop} (run : (act >>= f) s = .ok r t) (spec : ∀ {v u}, act s = .ok v u → P v u) :
    ∃ v u, P v u ∧ f v u = .ok r t :=
  let ⟨v, u, ok, next⟩ := (bind_ok_iff ..).mp run
  ⟨v, u, spec ok, next⟩
private theorem specAccountEq {c : Chain} {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p : Pubkey} {k : Nat} (b : TxSlotBundle c m sg ix p k) {i : Fin k} {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
private theorem specAcctFit {c : Chain} {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p : Pubkey} {k : Nat} (b : TxSlotBundle c m sg ix p k) {i : Fin k} {a : ChainAcct} {sz : UInt64}
    (ha : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat) : sz.toNat ≤ (b.acct i).data.size :=
  (specAccountEq b ha).symm ▸ hs ▸ Nat.le_refl _
private theorem specDoIfSame {α β : Type} {c : Prop} [Decidable c] {act : SolanaM α} {v0 : α}
    {k : α → SolanaM β} {s t : SvmState} {r : β} (hm : PureM act)
    (h : (if c then (act >>= k) else (pure v0 >>= k)) s = .ok r t) : ∃ v, k v s = .ok r t := by
  obtain ⟨v, _, hs, hk⟩ := KernelSpecs.do_if_val_jp_ok h
  by_cases hc : c
  · exact ⟨v, (hm _ _ _ (by simpa only [hc, ↓reduceIte] using hs)) ▸ hk⟩
  · exact ⟨v, ((pure_ok_iff ..).mp (by simpa only [hc, ↓reduceIte] using hs)).2 ▸ hk⟩
private theorem specPeelFeeGuard {α : Type} {c : Prop} [Decidable c] {g1 : Bool} {e1 p e2 : UInt64}
    {k : SolanaM α} {s t : SvmState} {r : α} (h : (if c then (SolanaM.require g1 e1 >>= fun _ =>
      Core.Kernels.pubkeyIsZero p >>= fun b => SolanaM.require (!b) e2 >>= fun _ => k) else k) s = .ok r t) :
    k s = .ok r t := by
  by_cases hc : c
  · obtain ⟨_, _, hs, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok (by simpa only [hc, ↓reduceIte] using h)).2
    exact (SvmPeel.bind_require_ok (PeelFrameAuto.pureM_pubkeyIsZero p _ _ _ hs ▸ h)).2
  · simpa only [hc, ↓reduceIte] using h
private theorem specSidePayWrites {m delta : UInt64} {side : Bool} {s t : SvmState}
    (_room : MathSpecs.StackRoom s 24) (run : applySidePay m side delta s = .ok () t) :
    SymFrame (fun x => WSpan (m + Market.kLongOff) 8 x ∨ WSpan (m + Market.kShortOff) 8 x) s t := by
  by_cases hz : delta = 0
  · simp only [applySidePay, hz, beq_self_eq_true, ↓reduceIte] at run
    cases run
    exact SymFrame.refl _ _
  unfold applySidePay at run
  cases side
  · svm_symexec +split run using [winnerGainK]
    all_goals exact hframe.weaken fun _ => Or.symm
  · svm_symexec +split run using [winnerGainK]
    all_goals exact hframe
def oracleWrites (m : Ptr) (x : Ptr) : Prop :=
  (((WSpan (m + Market.kLongOff) 8 x ∨ WSpan (m + Market.kShortOff) 8 x) ∨
    WSpan (m + Market.premiumEwmaOff) 8 x) ∨ WSpan (m + Market.markPriceOff) 8 x) ∨
    WSpan (m + Market.lastOracleSlotOff) 8 x
theorem oracle_frame_fields {m : Ptr} {s t : SvmState} (vm : SpanValid m Market.size)
    (_above : ACC_MEM_LO.toNat ≤ m.toNat) (frame : MemStackOr s t (oracleWrites m)) :
    mk (Market.read t m) = mk (Market.read s m) := by
  unfold mk
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals dsimp only
  all_goals try apply mc_congr
  all_goals simp only [Market.read]
  all_goals unfold oracleWrites at frame
  all_goals svm_pres_close
theorem oracle_small_sub {m x : Ptr}
    (h : (WSpan (m + Market.premiumEwmaOff) 8 x ∨ WSpan (m + Market.markPriceOff) 8 x) ∨
      WSpan (m + Market.lastOracleSlotOff) 8 x) : oracleWrites m x := by
  rcases h with (hc | hd) | he
  · exact Or.inl (Or.inl (Or.inr hc))
  · exact Or.inl (Or.inr hd)
  · exact Or.inr he
theorem oracle_fields {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p,
      mk (Market.read t b.mktData) = mk (Market.read b.tx.sPre b.mktData) := by
  obtain ⟨⟨_, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.UpdateOracleAccs.unpack_sound bounds unpack
  obtain ⟨_, run⟩ := Verify.bind_require_ok run
  obtain ⟨signed, run⟩ := bind_checkSigner_ok run
  obtain ⟨⟨⟩, _, ⟨wrt, rfl⟩, run⟩ := specVia run (b.tx.lift_checkWritable (b.allNonDup 0))
  obtain ⟨⟨⟩, _, owned, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, old, hOld, own, size, magic, hv⟩ := b.tx.lift_checkOwnedMagic (b.allNonDup 0) (by decide) owned
  obtain ⟨hAct, run⟩ := Verify.bind_require_ok run
  have pre : Market.readBytes old.data = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    specAccountEq b.tx hOld ▸ Market.readBytes_eq_read_pre b.tx (b.allNonDup 0) (specAcctFit b.tx hOld size)
  obtain ⟨⟨⟩, _, ⟨auth, rfl⟩, run⟩ := specVia run (Market.require_oracleAuth_ok_iff _ _ _ _ _).mp
  obtain ⟨_, s, ⟨rfl, fr, hSpClk⟩, run⟩ := specVia run (clock (by decide : 41 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _))
  svm_peel_all run
  have same : Market.read s (b.tx.dataPtr 0) = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    Market.read_eq_of_memStackOr hv fr (fun _ _ h => h.elim)
  refine ⟨b, ?_⟩
  change mk (Market.read t (b.tx.dataPtr 0)) = mk (Market.read b.tx.sPre (b.tx.dataPtr 0))
  rw [← same]
  change mk (Market.read t (AccountView.dataPtr (b.tx.slotPtr 0))) =
    mk (Market.read s (AccountView.dataPtr (b.tx.slotPtr 0)))
  have vm : SpanValid (AccountView.dataPtr (b.tx.slotPtr 0)) Market.size := hv
  have hSpS : s.stackSp.toNat = (STACK_MEM_HI - 40).toNat := congrArg UInt64.toNat hSpClk
  have above : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (b.tx.slotPtr 0)).toNat :=
    Nat.le_trans (b.tx.slot_info (b.allNonDup 0)).1
      (FrameAuto.slot_data_span (w := 0) (b.allNonDup 0) (Nat.zero_le _)).1
  svm_symexec +split run using [specSidePayWrites]
  all_goals
    apply oracle_frame_fields vm above
    first
    | exact hframe.to_memStackOr (hSpS ▸ by decide)
    | exact (hframe.to_memStackOr (hSpS ▸ by decide)).weaken (fun _ => oracle_small_sub)
theorem two_update {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i j : Fin n) {d m : ChainAcct} (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    (wi : metaIsWritable metas (b.key i) = true) (wj : metaIsWritable metas (b.key j) = true)
    (hd : c.accts (b.key i) = some d) (hm : c.accts (b.key j) = some m)
    (dl : IsDexAcct w.progId d) (sm : m.data.size = Market.size.toNat)
    (inv : w.Inv c) (h : MarketSums w.progId c w.dexKey)
    (mem : MemStackOr b.sPre sPost (fun x =>
      inSpan (b.dataPtr i.val) Dex.size x ∨ inSpan (b.dataPtr j.val) Market.size x))
    (balance : ∀ a, (commitTx c metas signers sPost).accts (b.key j) = some a →
      a.owner = m.owner → a.data.size = m.data.size → mktOf a = Market.read sPost (b.dataPtr j.val) →
      (if w.dexKey = b.key i then dexMarketCredit (Dex.read sPost (b.dataPtr i.val))
        else dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey))) + marketCreditAt w.progId w.dexKey c (b.key j) =
      dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey)) +
        (if IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey then marketCredit a else 0)) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  have fr := avoid_frame b.hB (mem.weaken fun x hx => hx.elim
    (in_slot_dirty ni (by simp : i.val ∈ [i.val, j.val]) hd dl.2.1)
    (in_slot_dirty nj (by simp : j.val ∈ [i.val, j.val]) hm sm))
    (SlotsAvoid.of_dirtyDataSlots (b := b) (slots := [i.val, j.val])
      (dirty := fun k => k = b.key i ∨ k = b.key j) fun k hk => by
        rcases List.mem_cons.mp hk with hk | hk
        · exact Or.inl (congrArg b.key (Fin.ext hk))
        · exact Or.inr (congrArg b.key (Fin.ext (List.mem_singleton.mp hk))))
  have frame := mem.weaken fun x hx => hx.elim
    (in_slot_dirty ni (by simp : i.val ∈ [i.val, j.val]) hd dl.2.1)
    (in_slot_dirty nj (by simp : j.val ∈ [i.val, j.val]) hm sm)
  have rd := (readback_of_header (b := b) ⟨ni, wi⟩ (b.hdr_unchanged_of_inDirtyDataSlots frame ni)).1
  have rm := (readback_of_header (b := b) ⟨nj, wj⟩ (b.hdr_unchanged_of_inDirtyDataSlots frame nj)).1
  have oldD : b.acct i = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
  have oldM : b.acct j = m := AgaveAuto.acctOrEmpty_eq_of_lookup hm
  apply h.of_single_update (key := b.key j)
  · intro k a live
    by_cases eq : k = b.key j
    · exact .inl eq
    · by_cases eqD : k = b.key i
      · subst k
        exact .inr ((sized hd rd.lookup dl.2.1 (rd.data_size_eq.trans (oldD ▸ dl.2.1)) (by decide)).2 a live)
      · exact .inr ((framed fr (not_or.mpr ⟨eqD, eq⟩)).2 a live)
  · intro k ne
    by_cases eqD : k = b.key i
    · subst k
      exact (sized hd rd.lookup dl.2.1 (rd.data_size_eq.trans (oldD ▸ dl.2.1)) (by decide)).1
    · exact (framed fr (not_or.mpr ⟨eqD, ne⟩)).1
  · have localBalance := balance _ rm.lookup (rm.owner_eq.trans (congrArg ChainAcct.owner oldM))
      (rm.data_size_eq.trans (congrArg (fun a : ChainAcct => a.data.size) oldM))
      (rm.readStruct (svm_codec Market) (by simpa only [oldM, sm] using Nat.le_refl Market.size.toNat))
    rw [credit_lookup rm.lookup]
    have readD : dexOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) =
        Dex.read sPost (b.dataPtr i.val) := rd.readStruct (svm_codec Dex)
          (by simpa only [oldD, dl.2.1] using Nat.le_refl Dex.size.toNat)
    by_cases eq : w.dexKey = b.key i
    · simpa only [eq, ite_true, readD]
        using localBalance
    · have ne := key_ne_dex b j inv hm (sm ▸ by decide)
      obtain ⟨da, _, hda, live, _⟩ := inv
      obtain ⟨da', hp, _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨eq, ne⟩) hda
      simp only [eq, ite_false] at localBalance
      simpa only [Chain.acctOrEmpty, hp, hda, dexOf, bytes] using localBalance
theorem copy_mc {mData off src : Ptr} {c : Prop} [Decidable c] {s t : SvmState}
    (vm : SpanValid mData Market.size) (fit : off.toNat + 32 ≤ Market.size.toNat)
    (hb : off = Market.rewardRecipientOff ∨ off = Market.insuranceAuthOff ∨ off = Market.bufferAuthOff)
    (h : (if c then pubkeyCopy (mData + off) src else pure ()) s = .ok () t) :
    mc (Market.read t mData) = mc (Market.read s mData) := by
  split at h
  · have fr := PeelFrameAuto.pubkeyCopy_memStackOr (vm.field_noWrap fit).2.1 h
    rcases hb with rfl | rfl | rfl
    all_goals
      apply mc_congr
      all_goals svm_pres_close
  · exact ((pure_ok_iff ..).mp h).2 ▸ rfl
theorem create_zero {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p, mc (Market.read t b.mktData) = 0 := by
  obtain ⟨⟨_, _, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound bounds unpack
  dsimp only at run
  svm_peel_step run
  obtain ⟨⟨⟩, _, ⟨wd, rfl⟩, run⟩ := specVia run (b.tx.lift_checkWritable (b.allNonDup 0))
  have nd := b.allNonDup
  obtain ⟨⟨⟩, _, ⟨rfl, oldD, hD, owner, szD, magic, vd⟩, run⟩ :=
    specVia run (b.tx.lift_checkOwnedMagic (nd 0) (by decide))
  obtain ⟨⟨⟩, _, checkM, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, wm, aM, hM, _, szM, uninit, vm⟩ :=
    freshChecked (hCpi := defaultCpiHandler) b.tx (nd 1) (by decide) checkM
  obtain ⟨⟨⟩, _, ⟨_, rfl⟩, run⟩ := specVia run (Dex.require_quoteMint_ok_iff _ _ _ _ _).mp
  obtain ⟨fCfg, run⟩ := specDoIfSame (PureM.loadU64 _ _) run
  obtain ⟨frontBps, run⟩ := specDoIfSame (PureM.loadU16 _ _) run
  svm_peel_all run
  replace run := specPeelFeeGuard run
  svm_peel_all run
  obtain ⟨_, mid, mul, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, run⟩ := Verify.bind_require_ok run
  obtain ⟨_, sId, ⟨rfl, hMid⟩, run⟩ := specVia run (Dex.get_nextMarketId_ok_iff _ _ _ _).mp
  rw [hMid] at run
  obtain ⟨⟨_, inc⟩, run⟩ := Verify.bind_checkedAdd64_ok run
  obtain ⟨⟨⟩, u, setId, run⟩ := (bind_ok_iff ..).mp run
  have hMul := Core.Kernels.Specs.mulDiv64Ceil_step ⟨(by decide : 8 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩ mul
  have dFit := specAcctFit b.tx hD szD
  have readStable : Dex.read mid b.dexData = Dex.readBytes oldD.data := (Dex.read_eq_of_memStackOr vd
    hMul.2.2.2.1 (fun _ _ h => h.elim)).trans (specAccountEq b.tx (i := ⟨0, by decide⟩) hD ▸
      Dex.readBytes_eq_read_pre b.tx (nd 0) dFit).symm
  rw [show (Dex.read mid (AccountView.dataPtr (b.tx.slotPtr 0))).nextMarketId = (Dex.read mid b.dexData).nextMarketId
    from rfl, show UInt64.toNat 1 = 1 from rfl, readStable] at inc
  have updated : Dex.read u b.dexData = {Dex.readBytes oldD.data with nextMarketId :=
      (Dex.readBytes oldD.data).nextMarketId + 1} := (Dex.set_nextMarketId_read _ _ vd setId).trans
    (congrArg (fun d => {d with nextMarketId := d.nextMarketId + 1}) readStable)
  have hSp := Dex.set_nextMarketId_stackSp _ _ _ _ setId
  have hSpLo : 41 ≤ u.stackSp.toNat := hSp ▸ Nat.le_trans (by decide : 41 ≤ STACK_MEM_HI.toNat - 8) hMul.2.2.1.1
  have vm1 : SpanValid (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size := vm
  obtain ⟨⟨⟩, s0, ⟨w0, hSp0, _, _, _, _, _, z64, _⟩, run⟩ :=
    specVia run (zeroInit_all_zero_fields _ _ vm1 (by decide))
  svm_symexec run 7
  have hSp7 : s0₇.stackSp = u.stackSp := (by svm_frame_close : s0₇.stackSp = s0.stackSp).trans hSp0
  obtain ⟨clk, sC, ⟨_, fClk, hSpClk⟩, run⟩ :=
    specVia run (clock (hSp7.symm ▸ hSpLo) (hSp7.symm ▸ (hSp ▸ hMul.2.2.1.2)))
  svm_symexec run 13
  have z : mc (Market.read sC₁₃ (AccountView.dataPtr (b.tx.slotPtr 1))) = 0 := by
    have zero : mc (Market.read s0 (AccountView.dataPtr (b.tx.slotPtr 1))) = 0 := by
      simp only [mc, Market.read, z64 Market.insuranceOff (by decide), z64 Market.bufferOff (by decide),
        z64 Market.rewardAccruedOff (by decide)]
      rfl
    have same : mc (Market.read sC₁₃ (AccountView.dataPtr (b.tx.slotPtr 1))) =
        mc (Market.read s0 (AccountView.dataPtr (b.tx.slotPtr 1))) := by
      apply mc_congr
      all_goals svm_pres_close
    exact same.trans zero
  obtain ⟨u1, h1, run⟩ := KernelSpecs.do_if_jp_ok run
  have p1 := copy_mc vm1 (by decide) (Or.inl rfl) h1
  obtain ⟨⟨⟩, u2, ⟨rf, wf⟩, run⟩ := specVia run (Market.read_after_set_fundingCfg _ _ _ _ vm1)
  obtain ⟨⟨⟩, uPrem, ⟨rp, wp⟩, run⟩ := specVia run (Market.read_after_set_premiumEwma _ _ _ _ vm1)
  obtain ⟨u3, h3, run⟩ := KernelSpecs.do_if_jp_ok run
  have p3 := copy_mc vm1 (by decide) (Or.inr (Or.inl rfl)) h3
  have p4 := copy_mc vm1 (by decide) (Or.inr (Or.inr rfl)) run
  refine ⟨b, ?_⟩
  change mc (Market.read t (AccountView.dataPtr (b.tx.slotPtr 1))) = 0
  rw [p4, p3, rp, rf]
  exact p1.trans z
theorem slot_credit_zero {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i : Fin n) {a : ChainAcct} (nd : b.nonDup i = true) (ha : c.accts (b.key i) = some a)
    (live : IsMktAcct w.progId a)
    (hi : b.sPre.readU64 (b.dataPtr i.val + Market.insuranceOff) = 0)
    (hb : b.sPre.readU64 (b.dataPtr i.val + Market.bufferOff) = 0)
    (hr : b.sPre.readU64 (b.dataPtr i.val + Market.rewardAccruedOff) = 0) : marketCredit a = 0 := by
  have old : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
  have hp := Market.readBytes_eq_read_pre b nd
    (show Market.size.toNat ≤ (b.acct i).data.size by simpa only [old, live.2.1] using Nat.le_refl _)
  have ins := (congrArg Market.insurance hp).trans hi
  have buf := (congrArg Market.buffer hp).trans hb
  have rew := (congrArg Market.rewardAccrued hp).trans hr
  change (mktOf (b.acct i)).insurance = 0 at ins
  change (mktOf (b.acct i)).buffer = 0 at buf
  change (mktOf (b.acct i)).rewardAccrued = 0 at rew
  rw [old] at ins buf rew
  simp only [marketCredit, ins, buf, rew, UInt64.toNat_zero, Nat.zero_add]
def closeMarketChecks (data : Ptr) (dlen : UInt64) : SolanaM UInt64 := do
  SolanaM.require (dlen == Market.size) Err.invalidAccountData
  SolanaM.require ((← Market.get_status data) == STATUS_RESOLVED) PErr.invalidStatus
  SolanaM.require ((← Market.get_oiLong data) == 0 && (← Market.get_oiShort data) == 0 &&
                   (← Market.get_rawBasisLong data) == 0 && (← Market.get_rawBasisShort data) == 0 &&
                   (← Market.get_insurance data) == 0 && (← Market.get_insFronted data) == 0 &&
                   (← Market.get_buffer data) == 0 &&
                   (← Market.get_realizedPool data) == 0 && (← Market.get_rewardAccrued data) == 0 &&
                   (← Market.get_activeLegs data) == 0 && (← Market.get_totalPosPnl data) == 0) PErr.nonzeroState
  pure (Market.size >>> 3)
theorem closeMarketChecks_zero {data dlen v : UInt64} {s t : SvmState}
    (run : closeMarketChecks data dlen s = .ok v t) :
    s.readU64 (data + Market.insuranceOff) = 0 ∧ s.readU64 (data + Market.bufferOff) = 0 ∧
      s.readU64 (data + Market.rewardAccruedOff) = 0 := by
  unfold closeMarketChecks at run
  svm_peel_all run
  have guards : ((((((((((s.readU64 (data + Market.oiLongOff) = 0 ∧
    s.readU64 (data + Market.oiShortOff) = 0) ∧
    s.readU64 (data + Market.rawBasisLongOff) = 0) ∧
    s.readU64 (data + Market.rawBasisShortOff) = 0) ∧
    s.readU64 (data + Market.insuranceOff) = 0) ∧
    s.readU64 (data + Market.insFrontedOff) = 0) ∧
    s.readU64 (data + Market.bufferOff) = 0) ∧
    s.readU64 (data + Market.realizedPoolOff) = 0) ∧
    s.readU64 (data + Market.rewardAccruedOff) = 0) ∧
    s.readU64 (data + Market.activeLegsOff) = 0) ∧
    s.readU64 (data + Market.totalPosPnlOff) = 0) := by
    assumption
  exact ⟨guards.1.1.1.1.1.1.2, guards.1.1.1.1.2, guards.1.1.2⟩
theorem close_market_guards
    (b : Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix w.progId)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () sPost)
    (magic : (serializeTx c metas signers ix w.progId).readU32
      (AccountView.dataPtr (b.tx.slotPtr 0)) = MAGIC_MARKET) :
    b.tx.sPre.readU64 (b.tx.dataPtr 0 + Market.insuranceOff) = 0 ∧
    b.tx.sPre.readU64 (b.tx.dataPtr 0 + Market.bufferOff) = 0 ∧
    b.tx.sPre.readU64 (b.tx.dataPtr 0 + Market.rewardAccruedOff) = 0 := by
  obtain ⟨⟨_, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, bx, rfl, rfl, rfl, rfl, rfl⟩ := Core.SimpleOps.CloseAccountAccs.unpack_sound bounds unpack
  change (serializeTx c metas signers ix w.progId).readU32
    (AccountView.dataPtr (bx.tx.slotPtr 0)) = MAGIC_MARKET at magic
  clear unpack
  dsimp only at run
  iterate 3 svm_peel_step run
  obtain ⟨⟨⟩, _, hk, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := (requireKeyNe_ok_iff ..).mp hk
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  svm_peel_all run
  simp only [PortfolioHeader.magicOff, u64_add_0] at run
  rw [magic] at run
  simp only [show (MAGIC_MARKET == MAGIC_PORTFOLIO) = false from rfl, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte] at run
  have factored : (closeMarketChecks (AccountView.dataPtr (bx.tx.slotPtr 0))
    (bx.tx.sPre.readU64 (bx.tx.slotPtr 0 + ABI.accDataLenOffset)) >>= fun words => do
      zeroWordsRun (AccountView.dataPtr (bx.tx.slotPtr 0)) words
      PortfolioHeader.set_magic (AccountView.dataPtr (bx.tx.slotPtr 0)) MAGIC_CLOSED
      let al ← AccountView.lamports (bx.tx.slotPtr 0)
      let dl ← AccountView.lamports bx.destPtr
      AccountView.setLamports bx.destPtr (← checkedAdd64 dl al)
      AccountView.setLamports (bx.tx.slotPtr 0) 0) bx.tx.sPre = .ok () sPost := by
    simpa only [closeMarketChecks, bind_assoc, TxSlotBundle.sPre] using run
  obtain ⟨_, _, checked, _⟩ := (bind_ok_iff ..).mp factored
  exact closeMarketChecks_zero checked
theorem close_zero_market
    (b : Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix w.progId) (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () sPost)
    {a : ChainAcct} (ha : c.accts b.accKey = some a) (live : IsMktAcct w.progId a) : marketCredit a = 0 := by
  have old : b.tx.acct 0 = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
  have slot := ConstructiveChainAuto.slotFacts b.tx (k := 0) (by decide) b.acc_nonDup
  have size : (b.tx.acct 0).data.size = Market.size.toNat := old ▸ live.2.1
  have magic := (slot.readU32 0
    (show (0 : UInt64).toNat + 4 ≤ (b.tx.acct 0).data.size from size ▸ by decide)).trans
      (show byteArrayReadU32 (b.tx.acct 0).data 0 = MAGIC_MARKET from old ▸ live.2.2)
  simp only [u64_add_0] at magic
  obtain ⟨hi, hb, hr⟩ := close_market_guards b bounds run magic
  exact slot_credit_zero b.tx 0 b.acc_nonDup ha live hi hb hr
theorem one_market {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i : Fin n) {a : ChainAcct} (nd : b.nonDup i = true) (wr : metaIsWritable metas (b.key i) = true)
    (ha : c.accts (b.key i) = some a) (sz : a.data.size = Market.size.toNat)
    (inv : w.Inv c) (h : MarketSums w.progId c w.dexKey)
    (mem : MemStackOr b.sPre sPost (inSpan (b.dataPtr i.val) Market.size))
    (fields : mk (Market.read sPost (b.dataPtr i.val)) = mk (mktOf a)) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  have frame := mem.weaken (span_dirty b i nd ha sz)
  have rd := (readback_of_header (b := b) ⟨nd, wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots frame nd)).1
  have old : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
  have read : mktOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) =
      Market.read sPost (b.dataPtr i.val) := rd.readStruct (svm_codec Market)
        (by simpa only [old, sz] using Nat.le_refl Market.size.toNat)
  have fld := (congrArg mk read).trans fields
  simp only [mk, Prod.mk.injEq] at fld
  apply one_pres inv h (avoid_frame b.hB frame
    (SlotsAvoid.of_dirtyDataSlots (b := b) (slots := [i.val]) fun j hj =>
      congrArg b.key (Fin.ext (List.mem_singleton.mp hj)))) (key_ne_dex b i inv ha (sz ▸ by decide))
  apply (pair ha rd.lookup ?_ ?_).1
  · simp only [IsMktAcct, rd.owner_eq, rd.data_size_eq, old, fld.1, fld.2.1]
  · exact fld.2.2
end Percolator.Verify.TypedMarketSumsTransport
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedChainSums.MarketSums."
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketSumsTransport."
