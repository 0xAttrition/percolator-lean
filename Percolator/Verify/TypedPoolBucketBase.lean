import Percolator.Verify.TypedGenesisNonFlatBacking

/-!
# Per-Bucket Market-Sum Transport and `BucketDelta` Base (Issue #136)

Generic transport and update combinators for `PoolBucketSum kind` (`kind = 0`: `Σ_m m.insurance = d.totalInsurance`,
`kind ≠ 0`: `Σ_m m.buffer = d.totalBuffer`), plus `BucketDelta` and `sweep_bucketDelta`.
-/

namespace Percolator.Verify.TypedPoolBucketBase

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open TypedGenesisNonFlatBacking Core.Kernels Core.Kernels.Specs PeelFrameAuto SymExec SvmPeel FrameAuto

variable {w : TypedWorld} {c post : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

/-- Per-bucket market field (`kind = 0` insurance, `kind ≠ 0` buffer). -/
def mktPool (kind : UInt8) (m : Market) : Nat :=
  if kind == 0 then m.insurance.toNat else m.buffer.toNat

theorem poolCredit_eq_mktPool (kind : UInt8) (a : ChainAcct) : poolCredit kind a = mktPool kind (mktOf a) := rfl

theorem PoolBucketSum.of_accts_eq {kind : UInt8} {p d : Pubkey} {db post : AccountDb}
    (h : PoolBucketSum kind p db d) (eq : post.accts = db.accts) : PoolBucketSum kind p post d := by
  cases db
  cases eq
  exact h

private theorem PoolBucketSum.with_key {kind : UInt8} {p d key : Pubkey} {db : AccountDb}
    (h : PoolBucketSum kind p db d) :
    ∃ keys : List Pubkey, keys.Nodup ∧ key ∈ keys ∧
      (∀ k a, MarketAt p d db k a → k ∈ keys) ∧
      sumListMap (poolCreditAt kind p d db) keys = dexPoolTotal kind (dexOf (db.acctOrEmpty d)) := by
  obtain ⟨keys, nd, cover, hs⟩ := h
  by_cases mem : key ∈ keys
  · exact ⟨keys, nd, mem, cover, hs⟩
  · have zero : poolCreditAt kind p d db key = 0 := by
      unfold poolCreditAt accountCreditAt
      cases ha : db.accts key with
      | none => rfl
      | some a =>
        have no : ¬ (IsMktAcct p a ∧ (mktOf a).dex = d) := fun live => mem (cover key a ⟨ha, live⟩)
        simp [no]
    exact ⟨key :: keys, List.nodup_cons.mpr ⟨mem, nd⟩, by simp,
      fun k a live => List.mem_cons_of_mem _ (cover k a live), by simp [sumListMap, zero, hs]⟩

theorem PoolBucketSum.of_single_update {kind : UInt8} {p d key : Pubkey} {db post : AccountDb}
    (h : PoolBucketSum kind p db d)
    (cover : ∀ k a, MarketAt p d post k a → k = key ∨ ∃ old, MarketAt p d db k old)
    (other : ∀ k, k ≠ key → poolCreditAt kind p d post k = poolCreditAt kind p d db k)
    (delta : dexPoolTotal kind (dexOf (post.acctOrEmpty d)) + poolCreditAt kind p d db key =
      dexPoolTotal kind (dexOf (db.acctOrEmpty d)) + poolCreditAt kind p d post key) :
    PoolBucketSum kind p post d := by
  obtain ⟨keys, nd, mem, hc, hs⟩ := PoolBucketSum.with_key (key := key) h
  have update := sumListMap_update_nodup (poolCreditAt kind p d db) keys key
    (poolCreditAt kind p d post key) nd mem
  have eq := sumListMap_congr (poolCreditAt kind p d post)
    (fun k => if k = key then poolCreditAt kind p d post key else poolCreditAt kind p d db k)
    keys fun k _ => by
      by_cases he : k = key
      · simp [he]
      · simp [he, other k he]
  refine ⟨keys, nd, fun k a live => ?_, ?_⟩
  · rcases cover k a live with he | ⟨old, hl⟩
    · exact he ▸ mem
    · exact hc k old hl
  · omega

private theorem accountCreditAt_ext {w : TypedWorld} {ext key : Pubkey} {db post : AccountDb}
    (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post)
    {live : ChainAcct → Prop} {credit : ChainAcct → Nat}
    (hOwned : ∀ a, live a → a.owner = w.progId ∧ byteArrayReadU32 a.data 0 ≠ 0)
    (hLive : ∀ a lam, live { a with lamports := lam } ↔ live a)
    (hCredit : ∀ a lam, credit { a with lamports := lam } = credit a) :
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

theorem PoolBucketSum.of_external {kind : UInt8} {w : TypedWorld} {ext : Pubkey} {db post : AccountDb}
    (h : PoolBucketSum kind w.progId db w.dexKey) (inv : w.Inv db) (ne : ext ≠ w.progId)
    (step : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post) :
    PoolBucketSum kind w.progId post w.dexKey := by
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
    accountCreditAt_ext ne step own (fun _ _ => Iff.rfl) (fun _ _ => rfl)⟩
  intro k a ha
  obtain ⟨old, _, ho, _, rfl⟩ := ext_backtrack ne step ha.1 (own a ha.2).1 (own a ha.2).2
  exact cover k old ⟨ho, ha.2⟩

def PBKeyPres (kind : UInt8) (p d : Pubkey) (c post : AccountDb) (k : Pubkey) : Prop :=
  poolCreditAt kind p d post k = poolCreditAt kind p d c k ∧
    ∀ a, MarketAt p d post k a → ∃ old, MarketAt p d c k old

theorem pbCredit_lookup {kind : UInt8} {p d k : Pubkey} {db : AccountDb} {a : ChainAcct}
    (ha : db.accts k = some a) : poolCreditAt kind p d db k =
      if IsMktAcct p a ∧ (mktOf a).dex = d then poolCredit kind a else 0 := by
  unfold poolCreditAt accountCreditAt
  rw [ha]
  by_cases hl : IsMktAcct p a ∧ (mktOf a).dex = d
  · simp [hl]
  · simp [hl]

theorem pbPair {kind : UInt8} {p d k : Pubkey} {a b : ChainAcct}
    (ha : c.accts k = some a) (hb : post.accts k = some b)
    (live : (IsMktAcct p b ∧ (mktOf b).dex = d) ↔ (IsMktAcct p a ∧ (mktOf a).dex = d))
    (credit : poolCredit kind b = poolCredit kind a) : PBKeyPres kind p d c post k := by
  constructor
  · rw [pbCredit_lookup ha, pbCredit_lookup hb, credit]
    simp only [live]
  · intro b' hl
    cases Option.some.inj (hb.symm.trans hl.1)
    exact ⟨a, ha, live.mp hl.2⟩

theorem pbSized {kind : UInt8} {p d k : Pubkey} {a b : ChainAcct} {sz : Nat}
    (ha : c.accts k = some a) (hb : post.accts k = some b)
    (sa : a.data.size = sz) (sb : b.data.size = sz) (ne : sz ≠ Market.size.toNat) :
    PBKeyPres kind p d c post k := by
  have na : ¬ IsMktAcct p a := fun h => ne (sa.symm.trans h.2.1)
  have nb : ¬ IsMktAcct p b := fun h => ne (sb.symm.trans h.2.1)
  refine ⟨?_, fun _ hl => ?_⟩
  · simp only [pbCredit_lookup ha, pbCredit_lookup hb, na, nb, false_and, ite_false]
  · cases Option.some.inj (hb.symm.trans hl.1)
    exact (nb hl.2.1).elim

theorem pbFramed {kind : UInt8} {p d k : Pubkey} {D : Pubkey → Prop}
    (fr : CreditFrame c post D) (clean : ¬ D k) : PBKeyPres kind p d c post k := by
  cases ha : c.accts k with
  | none =>
    have no : ∀ a, post.accts k = some a → ¬ IsMktAcct p a := fun a hp live => by
      have sz := (fr.absent k clean ha a hp).2
      exact (by decide : (0 : Nat) ≠ 464) (sz.symm.trans live.2.1)
    refine ⟨?_, fun a hl => (no a hl.1 hl.2.1).elim⟩
    unfold poolCreditAt accountCreditAt
    rw [ha]
    cases hb : post.accts k with
    | none => rfl
    | some b => simp [no b hb]
  | some a =>
    obtain ⟨b, hb, ho, hd⟩ := fr.present k a clean ha
    apply pbPair ha hb
    · simp only [IsMktAcct, mktOf, ho, hd]
    · simp only [poolCredit, mktOf, hd]

theorem pbPreserve {kind : UInt8} (h : PoolBucketSum kind w.progId c w.dexKey)
    (keys : ∀ k, PBKeyPres kind w.progId w.dexKey c post k)
    (credit : dexPoolTotal kind (dexOf (post.acctOrEmpty w.dexKey)) =
      dexPoolTotal kind (dexOf (c.acctOrEmpty w.dexKey))) :
    PoolBucketSum kind w.progId post w.dexKey := by
  obtain ⟨ks, nd, cover, hs⟩ := h
  refine ⟨ks, nd, ?_, ?_⟩
  · intro k a hl
    obtain ⟨old, ho⟩ := (keys k).2 a hl
    exact cover k old ho
  · rw [sumListMap_congr _ _ ks (fun k _ => (keys k).1), hs, credit]

theorem pbNonlive_key {kind : UInt8} {p d k : Pubkey}
    (noPre : ∀ a, c.accts k = some a → ¬ IsMktAcct p a)
    (noPost : ∀ a, post.accts k = some a → ¬ IsMktAcct p a) :
    PBKeyPres kind p d c post k := by
  refine ⟨?_, fun a hl => (noPost a hl.1 hl.2.1).elim⟩
  unfold poolCreditAt accountCreditAt
  cases ha : c.accts k with
  | none =>
    cases hb : post.accts k with
    | none => rfl
    | some b => simp [noPost b hb]
  | some a =>
    cases hb : post.accts k with
    | none => simp [noPre a ha]
    | some b => simp [noPre a ha, noPost b hb]

theorem pbOne_pres {kind : UInt8} {key : Pubkey} (inv : w.Inv c)
    (h : PoolBucketSum kind w.progId c w.dexKey)
    (fr : CreditFrame c post (· = key)) (ne : w.dexKey ≠ key)
    (credit : poolCreditAt kind w.progId w.dexKey post key = poolCreditAt kind w.progId w.dexKey c key) :
    PoolBucketSum kind w.progId post w.dexKey := by
  apply PoolBucketSum.of_single_update (key := key) h
  · intro k a hl
    by_cases eq : k = key
    · exact Or.inl eq
    · exact Or.inr ((pbFramed (kind := kind) fr eq).2 a hl)
  · exact fun k hn => (pbFramed fr hn).1
  · obtain ⟨d, _, hd, _⟩ := inv
    obtain ⟨d', hd', _, bytes⟩ := fr.present _ _ ne hd
    simp only [Chain.acctOrEmpty, hd', hd, dexOf, bytes, credit]

/-- Per-bucket DEX-vs-market conservation delta between states `s` and `t`. -/
def BucketDelta (kind : UInt8) (s t : SvmState) (d m : Ptr) : Prop :=
  dexPoolTotal kind (Dex.read t d) + mktPool kind (Market.read s m) =
    dexPoolTotal kind (Dex.read s d) + mktPool kind (Market.read t m)

theorem BucketDelta.trans {kind : UInt8} {s u t : SvmState} {d m : Ptr}
    (a : BucketDelta kind s u d m) (b : BucketDelta kind u t d m) : BucketDelta kind s t d m := by
  unfold BucketDelta at *
  omega

theorem BucketDelta.of_reads {kind : UInt8} {s t : SvmState} {d m : Ptr}
    (hd : Dex.read t d = Dex.read s d) (hm : Market.read t m = Market.read s m) :
    BucketDelta kind s t d m := by
  simp only [BucketDelta, hd, hm]

theorem stack_bucketDelta {kind : UInt8} {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (mem : MemStackOr s t (fun _ => False)) : BucketDelta kind s t d m :=
  .of_reads (Dex.read_eq_of_memStackOr pf.vd mem (fun _ _ => id))
    (Market.read_eq_of_memStackOr pf.vm mem (fun _ _ => id))

theorem sweep_bucketDelta {kind : UInt8} {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (h : sweepResolvedDust d m s = .ok () t) : BucketDelta kind s t d m := by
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
        (eq : dexPoolTotal kind DX + mktPool kind (Market.read s m) =
          dexPoolTotal kind (Dex.read s d) + mktPool kind MX)
        (h : tail st = .ok () t) : BucketDelta kind s t d m := by
      rw [← tailEq] at h
      repeat' (first | ctx_peel_step h | split at h)
      all_goals
        fin
        unfold BucketDelta
        rw [c.rd, c.rm]
        simp only [dexPoolTotal, mktPool] at eq ⊢
        dsimp only at *
        cases h0 : (kind == 0)
        all_goals
          simp only [h0, Bool.false_eq_true, ↓reduceIte] at eq
          simp only [Bool.false_eq_true, ↓reduceIte]
          try simp (discharger := omega) only [MathAuto.toNat_add_eq, MathAuto.toNat_sub_eq, UInt64.toNat_zero]
          try omega
    repeat' (first | ctx_peel_step h | split at h)
    all_goals
      apply finish c _ h
      simp only [dexPoolTotal, mktPool]
      try
        cases h0 : (kind == 0)
        all_goals
          simp only [Bool.false_eq_true, ↓reduceIte]
          try simp (discharger := omega) only [MathAuto.toNat_add_eq]
          try omega
  · fin
    unfold BucketDelta
    rw [c.rd, c.rm]

#print axioms PoolBucketSum.of_single_update
#print axioms PoolBucketSum.of_external
#print axioms sweep_bucketDelta

end Percolator.Verify.TypedPoolBucketBase

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedPoolBucketBase."
