import Percolator.Verify.TypedWindDownPlan
import Percolator.Verify.TypedPortfolioSumsTrace
import Percolator.Verify.TypedPoolBucketTrace

/-! Genesis-derived preconditions and `ClearFitsAny` for wind-down plan synthesis (Issue #135). -/

namespace Percolator.Verify.TypedWindDownReachableAux

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums TypedGenesisNonFlatBacking TypedPoolBucketBase
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownZeroOiDrain TypedWindDownPlan

private theorem minU_le_right_nat (a b : UInt64) : (minU a b).toNat ≤ b.toNat := by
  unfold minU
  split
  · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
  · exact Nat.le_refl _

/-- Genesis-derived invariant package preserved at every state of a `VaultScopedTrace`. -/
structure GenesisInv (w : TypedWorld) (c : AccountDb) : Prop where
  inv : w.Inv c
  psums : PortfolioSums w.progId c w.dexKey
  bufSum : PoolBucketSum 1 w.progId c w.dexKey
  oiAll : AllMarketsOiLeRaw w.progId w.dexKey c

theorem genesisInv_from_genesis (w : TypedWorld) {c0 c1 cN : AccountDb} {signers : List Pubkey}
    {mintKey payer : Pubkey} (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (initStep : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace) : GenesisInv w cN :=
  have ps := TypedPortfolioSumsTrace.programAgaveTrace_portfolioSums_from_genesis w genesis initStep scope
  ⟨ps.1, ps.2, TypedPoolBucketTrace.programAgaveTrace_poolBucketSum_from_genesis w 1 genesis initStep scope,
    TypedOiLeRawTrace.programAgaveTrace_oiLeRaw_from_genesis w genesis initStep scope⟩
theorem genesisInv_step {w : TypedWorld} {mk : Pubkey} {s : FullDrainStep} {c1 c2 : AccountDb}
    {d1 m1 d2 m2 : ChainAcct} (gi : GenesisInv w c1)
    (step : FullStep (worldPr w) w.dexKey mk c1 d1 m1 s c2 d2 m2) : GenesisInv w c2 := by
  obtain ⟨tr, sc⟩ := fullStep_extend_vaultScopedTrace w (VaultScopedTrace.refl c1) step
  exact ⟨(TypedComposition.programAgaveTrace_preserves_globalInv w sc gi.inv).1,
    TypedPortfolioSumsTrace.programAgaveTrace_preserves_portfolioSums sc gi.inv gi.psums,
    TypedPoolBucketTrace.programAgaveTrace_preserves_poolBucketSum sc gi.inv gi.bufSum,
    TypedOiLeRawTrace.programAgaveTrace_preserves_oiLeRaw sc gi.inv gi.oiAll⟩
theorem wdEnv_of_genesisInv {w : TypedWorld} {c : AccountDb} {mk : Pubkey} {m : ChainAcct}
    (gi : GenesisInv w c) (hcdb : ChainDataBounded c) (hm : MarketAt w.progId w.dexKey c mk m)
    (hwd : (mktOf m).status = STATUS_WINDDOWN) :
    ∃ d, c.accts w.dexKey = some d ∧ WdEnv w.progId w.dexKey mk c d m := by
  obtain ⟨d, _, hd, ⟨od, sd, dm⟩, -⟩ := gi.inv
  exact ⟨d, hd, ⟨hcdb, hd, hm.1, od, hm.2.1.1, sd, hm.2.1.2.1, dm, hm.2.1.2.2, hm.2.2, hwd⟩⟩
theorem oiLeRaw_of_genesisInv {w : TypedWorld} {c : AccountDb} {mk : Pubkey} {m : ChainAcct}
    (gi : GenesisInv w c) (hm : MarketAt w.progId w.dexKey c mk m) : OiLeRawMkt (mktOf m) := gi.oiAll mk m hm
theorem rawOi_of_genesisInv {w : TypedWorld} {c : AccountDb} {mk : Pubkey} {m : ChainAcct}
    (gi : GenesisInv w c) (hm : MarketAt w.progId w.dexKey c mk m) : RawOi (mktOf m) := (gi.oiAll mk m hm).toRawOi
private theorem mem_le_sum {a : Nat} {xs : List Nat} (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih h') (Nat.le_add_left ..)
theorem lockFits_of_genesisInv {w : TypedWorld} {c : AccountDb} {pk : Pubkey} {p : ChainAcct} {idx : Nat}
    (gi : GenesisInv w c) (hp : PortfolioAt w.progId w.dexKey c pk p) (hi : idx < 8)
    (hact : (legOf p idx).active ≠ 0) : (legOf p idx).lockedMm.toNat ≤ (pflOf p).totalLockedMm.toNat := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hpfl⟩ := gi.inv
  have hex := hpfl.2 pk p hp.1 hp.2.1 hp.2.2
  rw [PflMmExact] at hex
  rw [hex]
  unfold TypedChainComposition.legSum
  have hmem : (if (legOf p idx).active = 0 then 0 else (legOf p idx).lockedMm.toNat) ∈
      (List.range MAX_LEGS.toNat).map (fun j => if (legOf p j).active = 0 then 0 else (legOf p j).lockedMm.toNat) :=
    List.mem_map.mpr ⟨idx, List.mem_range.mpr hi, rfl⟩
  simpa only [hact, ↓reduceIte] using mem_le_sum hmem
theorem credit_le_totalCapital_of_genesisInv {w : TypedWorld} {c : AccountDb} {d p : ChainAcct} {pk : Pubkey}
    (gi : GenesisInv w c) (hd : c.accts w.dexKey = some d) (hp : PortfolioAt w.progId w.dexKey c pk p) :
    (pflOf p).capital.toNat + (pflOf p).totalLockedMm.toNat ≤ (dexOf d).totalCapital.toNat := by
  have hle := gi.psums.portfolio_le_totalCapital hp
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup hd] at hle
  exact hle
theorem capFits_of_genesisInv {w : TypedWorld} {c : AccountDb} {d p : ChainAcct} {pk : Pubkey}
    (gi : GenesisInv w c) (hd : c.accts w.dexKey = some d) (hp : PortfolioAt w.progId w.dexKey c pk p) :
    (pflOf p).capital.toNat + (pflOf p).totalLockedMm.toNat < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (credit_le_totalCapital_of_genesisInv gi hd hp) (dexOf d).totalCapital.toNat_lt

/-- `capDebOf L M H ≤ H.capital + L.lockedMm ≤ dex.totalCapital`. -/
theorem capDeb_le_totalCapital_of_genesisInv {w : TypedWorld} {c : AccountDb} {d p : ChainAcct}
    {pk : Pubkey} {M : Market} {idx : Nat} (gi : GenesisInv w c) (hd : c.accts w.dexKey = some d)
    (hp : PortfolioAt w.progId w.dexKey c pk p) (hi : idx < 8) (hact : (legOf p idx).active ≠ 0) :
    (capDebOf (legOf p idx) M (pflOf p)).toNat ≤ (dexOf d).totalCapital.toNat := by
  have hlock := lockFits_of_genesisInv gi hp hi hact
  have hcred := credit_le_totalCapital_of_genesisInv gi hd hp
  unfold capDebOf
  have hfd := minU_le_right_nat
    (lossOf (legOf p idx) M - minU (lossOf (legOf p idx) M) (legOf p idx).posPnl) (pflOf p).capital
  have hld := minU_le_right_nat
    ((lossOf (legOf p idx) M - minU (lossOf (legOf p idx) M) (legOf p idx).posPnl) -
      minU (lossOf (legOf p idx) M - minU (lossOf (legOf p idx) M) (legOf p idx).posPnl) (pflOf p).capital)
    (legOf p idx).lockedMm
  have hfit : (minU (lossOf (legOf p idx) M - minU (lossOf (legOf p idx) M) (legOf p idx).posPnl)
      (pflOf p).capital).toNat + (minU ((lossOf (legOf p idx) M -
      minU (lossOf (legOf p idx) M) (legOf p idx).posPnl) -
      minU (lossOf (legOf p idx) M - minU (lossOf (legOf p idx) M) (legOf p idx).posPnl) (pflOf p).capital)
      (legOf p idx).lockedMm).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add hfd (Nat.le_trans hld hlock)) (capFits_of_genesisInv gi hd hp)
  rw [u64_add_toNat hfit]
  omega

/-- Market `buffer` never exceeds `dex.totalBuffer` (from `PoolBucketSum 1`). -/
theorem buffer_le_totalBuffer_of_genesisInv {w : TypedWorld} {c : AccountDb} {d m : ChainAcct}
    {mk : Pubkey} (gi : GenesisInv w c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m) :
    (mktOf m).buffer.toNat ≤ (dexOf d).totalBuffer.toNat := by
  obtain ⟨keys, _, hc, hs⟩ := gi.bufSum
  have bound := sumListMap_mem_le (poolCreditAt 1 w.progId w.dexKey c) keys (hc mk m hm)
  rw [hs, AgaveAuto.acctOrEmpty_eq_of_lookup hd, pbCredit_lookup hm.1] at bound
  have hlive : IsMktAcct w.progId m ∧ (mktOf m).dex = w.dexKey := hm.2
  simp only [hlive, poolCredit_eq_mktPool, mktPool, dexPoolTotal] at bound
  exact bound

theorem bufCharge_le_totalBuffer_of_genesisInv {w : TypedWorld} {c : AccountDb} {d m : ChainAcct}
    {mk : Pubkey} {L : Leg} {H : PortfolioHeader} (gi : GenesisInv w c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m) :
    (bufChargeOf L (mktOf m) H).toNat ≤ (dexOf d).totalBuffer.toNat :=
  Nat.le_trans (minU_le_right_nat _ (mktOf m).buffer) (buffer_le_totalBuffer_of_genesisInv gi hd hm)

/-- `lockRebal` preserves `locked ≤ totalLockedMm` and `capital + totalLockedMm`. -/
theorem lockRebal_bounds {oldLock newMm cap tlm : UInt64}
    (hLock : oldLock.toNat ≤ tlm.toNat) (hCap : cap.toNat + tlm.toNat < 2 ^ 64) :
    let r := lockRebal oldLock newMm cap tlm
    r.1.toNat ≤ r.2.2.toNat ∧ r.2.1.toNat + r.2.2.toNat = cap.toNat + tlm.toNat := by
  unfold lockRebal
  by_cases h1 : oldLock > newMm
  · simp only [h1, ↓reduceIte]
    have hgt : newMm.toNat < oldLock.toNat := UInt64.lt_iff_toNat_lt.mp h1
    have hd := u64_sub_toNat (Nat.le_of_lt hgt)
    rw [u64_add_toNat (by omega), u64_sub_toNat (by omega), hd]
    omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : newMm > oldLock
    · simp only [h2, ↓reduceIte]
      by_cases h3 : minU (newMm - oldLock) cap > 0
      · simp only [h3, ↓reduceIte]
        have hmc := minU_le_right_nat (newMm - oldLock) cap
        rw [u64_add_toNat (by omega), u64_sub_toNat hmc, u64_add_toNat (by omega)]
        omega
      · simp only [h3, ↓reduceIte]
        exact ⟨hLock, trivial⟩
    · simp only [h2, ↓reduceIte]
      exact ⟨hLock, trivial⟩

private abbrev subH (H : PortfolioHeader) (fd ld : UInt64) : PortfolioHeader :=
  { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }

private abbrev subL (L : Leg) (ek pb ld : UInt64) : Leg :=
  { { { L with entryK := ek } with posPnl := L.posPnl - pb } with lockedMm := L.lockedMm - ld }

private theorem syncL_fields (L : Leg) (ek pb ld los : UInt64) (H : PortfolioHeader) (cur nM nI : UInt64) :
    let S := syncL (subL L ek pb ld) los H cur nM nI
    S.active = L.active ∧ S.marketId = L.marketId ∧ S.market = L.market ∧ S.side = L.side ∧
    S.rawBasis = L.rawBasis ∧ S.entryK = ek ∧ S.cachedMm = nM ∧ S.cachedIm = nI :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem syncH_fields (H : PortfolioHeader) (fd ld : UInt64) (L : Leg) (nM nI : UInt64) :
    let SH := syncH (subH H fd ld) L nM nI
    SH.totalMm = (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM ∧
    SH.totalIm = (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI ∧
    SH.capital = (lockRebal L.lockedMm nM (H.capital - fd) (H.totalLockedMm - ld)).2.1 ∧
    SH.totalLockedMm = (lockRebal L.lockedMm nM (H.capital - fd) (H.totalLockedMm - ld)).2.2 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem add_sub_self_ite (b x : UInt64) (h : b.toNat + x.toNat < 2 ^ 64) :
    (if b + x ≥ x then b + x - x else 0) = b := by
  have hge : b + x ≥ x := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [u64_add_toNat h]
    omega
  simp only [hge, ↓reduceIte]
  apply UInt64.toNat_inj.mp
  rw [u64_sub_toNat (UInt64.le_iff_toNat_le.mp hge), u64_add_toNat h]
  omega

private theorem clearFits_core {E : Pr} {dk mk : Pubkey} {c c₁ : Chain} {d m d₁ m₁ f₁ : ChainAcct}
    {j : Jb} {pb fd ld deb nM nI : UInt64} (pre : SPre E dk mk c d m j)
    (hOi : OiLeRawMkt (Market.readBytes m.data))
    (hRaw : j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then (Market.readBytes m.data).rawBasisLong
      else (Market.readBytes m.data).rawBasisShort).toNat)
    (hLegs : 0 < (Market.readBytes m.data).activeLegs.toNat)
    (hRMF : RawMarginFits j.leg (Market.readBytes m.data) j.hdr)
    (hfd : fd.toNat ≤ j.hdr.capital.toNat) (hld : ld.toNat ≤ j.leg.lockedMm.toNat)
    (hlk : ld.toNat ≤ j.hdr.totalLockedMm.toNat)
    (hf₁ : c₁.accts j.key = some f₁) (own₁ : f₁.owner = E.pid) (size₁ : f₁.data.size = j.acct.data.size)
    (hnM : nM.toNat = newMarginNat j.leg (Market.readBytes m.data) (Market.readBytes m.data).mmBps)
    (hnI : nI.toNat = newMarginNat j.leg (Market.readBytes m.data) (Market.readBytes m.data).imBps)
    (en₁ : WdEnv E.pid dk mk c₁ d₁ m₁)
    (rm₁ : Market.readBytes m₁.data = waterfallM (Market.readBytes m.data) pb 0 deb)
    (rh₁ : PortfolioHeader.readBytes f₁.data =
      syncH (subH j.hdr fd ld) (subL j.leg (kSideOf j.leg (Market.readBytes m.data)) pb ld) nM nI)
    (rs₁ : portfolioLayout.readSlotBytes f₁.data j.idx.toNat =
      syncL (subL j.leg (kSideOf j.leg (Market.readBytes m.data)) pb ld)
        (Market.readBytes m.data).lastOracleSlot (subH j.hdr fd ld) c.slot nM nI)
    (sib₁ : ∀ i, i < 8 → i ≠ j.idx.toNat →
      portfolioLayout.readSlotBytes f₁.data i = portfolioLayout.readSlotBytes j.acct.data i) :
    NPreAny E dk mk c₁ d₁ m₁ { j with acct := f₁ } := by
  obtain ⟨_, _, hmid, _, hmp, _, himb, hmmb, hmin, _, _, hrl, hrs, hkl, hks, hal, _, _⟩ :=
    waterfallM_unchanged_fields (Market.readBytes m.data) pb 0 deb
  have hOi₁ : OiLeRawMkt (Market.readBytes m₁.data) := rm₁ ▸ oiLeRaw_waterfallM _ _ _ hOi
  have hmid₁ : (Market.readBytes m₁.data).marketId = (Market.readBytes m.data).marketId := rm₁ ▸ hmid
  have sf := syncL_fields j.leg (kSideOf j.leg (Market.readBytes m.data)) pb ld
    (Market.readBytes m.data).lastOracleSlot (subH j.hdr fd ld) c.slot nM nI
  have sh := syncH_fields j.hdr fd ld (subL j.leg (kSideOf j.leg (Market.readBytes m.data)) pb ld) nM nI
  have hmmSub : (if (PortfolioHeader.readBytes f₁.data).totalMm ≥
      (portfolioLayout.readSlotBytes f₁.data j.idx.toNat).cachedMm then
      (PortfolioHeader.readBytes f₁.data).totalMm - (portfolioLayout.readSlotBytes f₁.data j.idx.toNat).cachedMm
      else 0) = (if j.hdr.totalMm ≥ j.leg.cachedMm then j.hdr.totalMm - j.leg.cachedMm else 0) := by
    rw [rh₁, rs₁, sf.2.2.2.2.2.2.1, sh.1]
    exact add_sub_self_ite _ nM (hnM ▸ pre.fits.2.2.2.2.2.1)
  have himSub : (if (PortfolioHeader.readBytes f₁.data).totalIm ≥
      (portfolioLayout.readSlotBytes f₁.data j.idx.toNat).cachedIm then
      (PortfolioHeader.readBytes f₁.data).totalIm - (portfolioLayout.readSlotBytes f₁.data j.idx.toNat).cachedIm
      else 0) = (if j.hdr.totalIm ≥ j.leg.cachedIm then j.hdr.totalIm - j.leg.cachedIm else 0) := by
    rw [rh₁, rs₁, sf.2.2.2.2.2.2.2, sh.2.1]
    exact add_sub_self_ite _ nI (hnI ▸ pre.fits.2.2.2.2.2.2.1)
  have hrmf₁ : RawMarginFits ({ j with acct := f₁ } : Jb).leg (Market.readBytes m₁.data)
      ({ j with acct := f₁ } : Jb).hdr := by
    unfold RawMarginFits rawMarginCap at hRMF ⊢
    dsimp only [Jb.leg, Jb.hdr] at hRMF ⊢
    rw [hmmSub, himSub, rs₁, sf.2.2.2.2.1, rm₁, hmp, hmin, hmmb, himb]
    exact hRMF
  have hll := pre.fits.2.2.2.2.2.2.2.1
  have hcf := pre.fits.2.2.2.2.2.2.2.2
  have hL1Lock : (j.leg.lockedMm - ld).toNat ≤ (j.hdr.totalLockedMm - ld).toNat := by
    rw [u64_sub_toNat hld, u64_sub_toNat hlk]
    omega
  have hH1Cap : (j.hdr.capital - fd).toNat + (j.hdr.totalLockedMm - ld).toNat < 2 ^ 64 := by
    rw [u64_sub_toNat hfd, u64_sub_toNat hlk]
    omega
  have hrb := lockRebal_bounds (newMm := nM) hL1Lock hH1Cap
  refine ⟨en₁, pre.distinct, hf₁, own₁, size₁.trans pre.size,
    (congrArg PortfolioHeader.magic rh₁).trans pre.magic,
    (congrArg PortfolioHeader.dex rh₁).trans pre.linked, pre.idxLt, ?_, ?_, ?_, ?_, ?_,
    hrmf₁.toMarginFits hOi₁, ?_, ?_⟩
  · intro i hi
    change (portfolioLayout.readSlotBytes f₁.data i).active = 0 ∨
      (portfolioLayout.readSlotBytes f₁.data i).marketId ≠ (Market.readBytes m₁.data).marketId
    rw [sib₁ i (Nat.lt_trans hi pre.idxLt) (Nat.ne_of_lt hi), hmid₁]
    exact pre.first i hi
  · change let l := portfolioLayout.readSlotBytes f₁.data j.idx.toNat
           l.active ≠ 0 ∧ l.marketId = (Market.readBytes m₁.data).marketId ∧ l.market = mk ∧
             l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat
    dsimp only
    rw [rs₁, sf.1, sf.2.1, sf.2.2.1, sf.2.2.2.1, sf.2.2.2.2.1, hmid₁]
    exact pre.target
  · change (portfolioLayout.readSlotBytes f₁.data j.idx.toNat).entryK ≤
      kSideOf (portfolioLayout.readSlotBytes f₁.data j.idx.toNat) (Market.readBytes m₁.data)
    unfold TypedGeneralLiveness.kSideOf
    rw [rs₁, sf.2.2.2.2.2.1, sf.2.2.2.1, rm₁, hkl, hks]
    exact UInt64.le_refl _
  · change (portfolioLayout.readSlotBytes f₁.data j.idx.toNat).rawBasis.toNat ≤
      (if (portfolioLayout.readSlotBytes f₁.data j.idx.toNat).side = SIDE_LONG then
        (Market.readBytes m₁.data).rawBasisLong else (Market.readBytes m₁.data).rawBasisShort).toNat
    rw [rs₁, sf.2.2.2.2.1, sf.2.2.2.1, rm₁, hrl, hrs]
    exact hRaw
  · rw [rm₁, hal]
    exact hLegs
  · change (portfolioLayout.readSlotBytes f₁.data j.idx.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f₁.data).totalLockedMm.toNat
    rw [rs₁, rh₁, sh.2.2.2]
    exact hrb.1
  · change (PortfolioHeader.readBytes f₁.data).capital.toNat +
      (PortfolioHeader.readBytes f₁.data).totalLockedMm.toNat < 2 ^ 64
    rw [rh₁, sh.2.2.1, sh.2.2.2]
    exact hrb.2 ▸ hH1Cap

/-- `RawMarginFits` + `OiLeRawMkt` automatically discharges `ClearFitsAny` for ANY `solventLoss` leg. -/
theorem clearFitsAny_of_rawMarginFits {E : Pr} {dk mk : Pubkey} {c : Chain} {d m : ChainAcct}
    {j : Jb} (pre : SPre E dk mk c d m j) (hOi : OiLeRawMkt (Market.readBytes m.data))
    (hRaw : j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then (Market.readBytes m.data).rawBasisLong
      else (Market.readBytes m.data).rawBasisShort).toNat)
    (hLegs : 0 < (Market.readBytes m.data).activeLegs.toNat)
    (hRMF : RawMarginFits j.leg (Market.readBytes m.data) j.hdr) :
    ClearFitsAny E dk mk c d m j := fun _ _ _ _ _ _ hf₁ own₁ size₁ _ hnM hnI en₁ read =>
  clearFits_core pre hOi hRaw hLegs hRMF (minU_le_right_nat _ _) (minU_le_right_nat _ _) pre.locked
    hf₁ own₁ size₁ hnM hnI en₁ read.2.1 read.2.2.1 read.2.2.2.1 read.2.2.2.2

#print axioms genesisInv_from_genesis
#print axioms genesisInv_step
#print axioms clearFitsAny_of_rawMarginFits

end Percolator.Verify.TypedWindDownReachableAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownReachableAux."
