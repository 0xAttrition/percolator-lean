import Percolator.Verify.TypedLiqMode1Exists
import Percolator.Verify.TypedLiqChainCommit
import Percolator.Verify.TypedGovernanceSpecs
import Percolator.Verify.TypedLiqId
namespace Percolator.Verify.TypedLiqMode1Chain
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedLiqForwardHelpers Percolator.Verify.TypedLiqMode1Exists
open Percolator.Verify.TypedLiqChainCommit LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.TxCommitFrame Percolator.Verify.TypedGovernanceSpecs
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto Percolator.Verify.TypedLiqMode1Helpers
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedLiquidationExists
/-- The nine accounts of a keeper-signed Mode 1 liquidation transaction. -/
structure Mode1Keys where
  dex : Pubkey
  mkt : Pubkey
  tgt : Pubkey
  liqTok : Pubkey
  mint : Pubkey
  vault : Pubkey
  tokProg : Pubkey
  kp : Pubkey
  ko : Pubkey
/-- Canonical account table: target portfolio, then the keeper portfolio and its signing owner. -/
def Mode1Keys.metas (K : Mode1Keys) : List TxAccMeta :=
  [⟨K.dex, true⟩, ⟨K.mkt, true⟩, ⟨K.tgt, true⟩, ⟨K.liqTok, true⟩, ⟨K.mint, false⟩, ⟨K.vault, true⟩,
    ⟨K.tokProg, false⟩, ⟨K.kp, true⟩, ⟨K.ko, false⟩]
/-- Instruction data: opcode 12, mode 1, requested quantity 0. -/
def liqMode1Ix : ByteArray := ⟨#[12, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩
/-- Pure arithmetic and state premises of the Mode 1 liquidation. -/
structure Mode1Data (M : Market) (H : PortfolioHeader) (L : Leg) (HK : PortfolioHeader) (LK : Leg)
    (slot : UInt64) : Prop where
  activeMarket : M.status = STATUS_ACTIVE
  fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  activeLeg : L.active ≠ 0
  openLeg : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT
  risk : 0 < L.rawBasis.toNat
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  entry : L.entryK = kSideOf L M
  noPnl : L.posPnl = 0
  noCapital : H.capital = 0
  noLock : L.lockedMm = 0
  noFee : M.liqFeeBps = 0
  fits : SyncFits L M H
  unhealthy : 0 < newMarginNat L M M.mmBps
  count : 1 ≤ M.activeLegs.toNat
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  dropMm : 0 < L.cachedMm.toNat ∧ L.cachedMm.toNat ≤ H.totalMm.toNat
  dropIm : 0 < L.cachedIm.toNat ∧ L.cachedIm.toNat ≤ H.totalIm.toNat
  kfree : LK.active = 0
  kmm : HK.totalMm.toNat + M.minMm.toNat < 2 ^ 64
  kim : HK.totalIm.toNat + M.minMm.toNat < 2 ^ 64
  kcap : HK.capital.toNat + HK.totalLockedMm.toNat < 2 ^ 64
  kcnt : M.activeLegs.toNat + 1 < 2 ^ 64
  kfits : SyncFits (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis) (bumped M) HK
  kback : newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
    (bumped M) M.mmBps ≤ HK.capital.toNat
  kcover : HK.totalIm.toNat + newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
    (bumped M) M.imBps ≤ HK.capital.toNat + HK.totalLockedMm.toNat
/-- Nine pairwise-distinct transaction keys, six present writable accounts (`dex`, `mkt`, `tgt`, `liqTok`,
`vault`, `kp`), and chain-level state preconditions for the Mode 1 transaction (zero `SvmState` premises). -/
structure Mode1ChainConditions (c : Chain) (pid : Pubkey) (K : Mode1Keys) where
  bounds : AgaveTxBounds c K.metas [K.ko] liqMode1Ix
  d : ChainAcct
  m : ChainAcct
  f : ChainAcct
  q : ChainAcct
  v : ChainAcct
  kpA : ChainAcct
  hd : c.accts K.dex = some d
  hm : c.accts K.mkt = some m
  hf : c.accts K.tgt = some f
  hq : c.accts K.liqTok = some q
  hv : c.accts K.vault = some v
  hk : c.accts K.kp = some kpA
  keys : [K.dex, K.mkt, K.tgt, K.liqTok, K.mint, K.vault, K.tokProg, K.kp, K.ko].Nodup
  owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid ∧ kpA.owner = pid
  size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
    f.data.size = portfolioLayout.totalSize.toNat ∧ kpA.data.size = portfolioLayout.totalSize.toNat
  magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
    (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes kpA.data).magic = MAGIC_PORTFOLIO
  linked : (Market.readBytes m.data).dex = K.dex ∧ (PortfolioHeader.readBytes f.data).dex = K.dex ∧
    (PortfolioHeader.readBytes kpA.data).dex = K.dex ∧ (PortfolioHeader.readBytes kpA.data).owner = K.ko
  vault : (Dex.readBytes d.data).quoteMint = K.mint ∧ (Dex.readBytes d.data).vaultPda = K.vault ∧
    K.tokProg = ⟨SPL_TOK_W0, SPL_TOK_W1, SPL_TOK_W2, SPL_TOK_W3⟩
  mintOwner : (c.acctOrEmpty K.mint).owner = K.tokProg
  vaultOwner : v.owner = K.tokProg
  i : UInt64
  k : UInt64
  idx : i.toNat < 8
  kidx : k.toNat < 8
  first : ∀ j < i.toNat, let l := portfolioLayout.readSlotBytes f.data j
    l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId
  target : let l := portfolioLayout.readSlotBytes f.data i.toNat
    l.marketId = (Market.readBytes m.data).marketId ∧ l.market = K.mkt
  other : ∀ j < 8, j ≠ i.toNat → let l := portfolioLayout.readSlotBytes f.data j
    l.active = 0 ∨ l.side = SIDE_FLAT
  kocc : ∀ j < k.toNat, (portfolioLayout.readSlotBytes kpA.data j).active ≠ 0
  kmiss : ∀ j < 8, let l := portfolioLayout.readSlotBytes kpA.data j
    l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId
  kother : ∀ j < 8, j ≠ k.toNat → let l := portfolioLayout.readSlotBytes kpA.data j
    l.active = 0 ∨ l.side = SIDE_FLAT
  data : Mode1Data (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
    (portfolioLayout.readSlotBytes f.data i.toNat) (PortfolioHeader.readBytes kpA.data)
    (portfolioLayout.readSlotBytes kpA.data k.toNat) c.slot
/-- Handler swap on a successful state-preserving program. -/
theorem cpi_ok {α : Type} {m : SolanaM α} (hf : CpiHandlerFree m) {s : SvmState} {a : α}
    (h : m s = .ok a s) (hc : VerifyCpiHandler) :
    m { s with cpiHandler := hc } = .ok a { s with cpiHandler := hc } := hf hc s s a h
attribute [local irreducible] serializeTx
/-- The 88-byte header of a canonical slot avoids every data-slot dirty footprint. -/
theorem hdr_disj_dirty {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    (hnd : b.nonDup i = true) (dirty : List Nat) :
    ∀ x, inSpan (b.slotPtr i.val) 88 x → ¬ b.inDirtyDataSlots dirty x := by
  have hI := b.slot_info hnd
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : (88 : UInt64).toNat = 88 := rfl
  rintro x hx ⟨j, _, hjNd, hjIn⟩
  have hJ := b.slot_info hjNd
  have hPD := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  unfold inSpan at hx
  unfold TxSlotBundle.dataPtr inSpanNat at hjIn
  rw [hPD] at hjIn
  by_cases hEq : j = i
  · subst hEq
    omega
  · have hd := (b.disj_hdr (fun h => hEq h.symm) hnd hjNd).2
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold spansDisjoint TxSlotBundle.dataPtr at hd
    rw [hPD] at hd
    have hNoWJ : (UInt64.ofNat (b.acct j).data.size + ABI.maxPermittedDataIncrease).toNat =
        (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat := by
      have hSz := b.hB.2.1 (b.accMeta j) (List.getElem_mem (Nat.lt_of_lt_of_le j.isLt b.hLen))
      have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      rw [u64_add_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hNoWJ] at hd
    rcases hd with h1 | h2
    · omega
    · omega
theorem Mode1Keys.metas_length (K : Mode1Keys) : K.metas.length = 9 := rfl
/-- Committed-chain postcondition: the target leg is closed, the keeper holds the taken-over leg, the DEX
account is byte-for-byte unchanged (`d' = d`), the decoded `Market` record is preserved (`Market.readBytes
m'.data = M`, covering every live protocol field), and every account outside `{mkt, tgt, kp}` is
byte-for-byte unchanged. -/
def Mode1ChainPost (c : Chain) (K : Mode1Keys) (d m f kp : ChainAcct) (i k : Nat) (cOut : Chain) : Prop :=
  let H := PortfolioHeader.readBytes f.data
  let L := portfolioLayout.readSlotBytes f.data i
  let M := Market.readBytes m.data
  let kl := creditedLeg (keeperSettled (portfolioLayout.readSlotBytes kp.data k) M L.market c.slot) M
    L.side L.rawBasis
  (∃ d' m' f' kp', cOut.accts K.dex = some d' ∧ cOut.accts K.mkt = some m' ∧ cOut.accts K.tgt = some f' ∧
    cOut.accts K.kp = some kp' ∧ d' = d ∧ Market.readBytes m'.data = M ∧
    PortfolioHeader.readBytes f'.data =
      { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0,
               totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0 } ∧
    (PortfolioHeader.readBytes f'.data).totalMm.toNat < H.totalMm.toNat ∧
    (PortfolioHeader.readBytes f'.data).totalIm.toNat < H.totalIm.toNat ∧
    portfolioLayout.readSlotBytes f'.data i = zeroLeg ∧
    (∀ j, j < 8 → j ≠ i → portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
    (∃ nM nI : UInt64, nM.toNat = newMarginNat kl (bumped M) (bumped M).mmBps ∧
      nI.toNat = newMarginNat kl (bumped M) (bumped M).imBps ∧
      portfolioLayout.readSlotBytes kp'.data k =
        { kl with cachedMm := nM, cachedIm := nI, lastRefreshSlot := c.slot, bankruptMark := 0,
                  postOracle := if M.lastOracleSlot == c.slot then 1 else 0, lockedMm := nM }) ∧
    (∀ j, j < 8 → j ≠ k →
      portfolioLayout.readSlotBytes kp'.data j = portfolioLayout.readSlotBytes kp.data j)) ∧
  ∀ key, key ≠ K.mkt → key ≠ K.tgt → key ≠ K.kp → cOut.accts key = c.accts key
theorem handleLiquidate_mode1_chain_exists (c : Chain) (pid : Pubkey) (K : Mode1Keys) (hCpi : VerifyCpiHandler)
    (h : Mode1ChainConditions c pid K) :
    ∃ sPost, Core.dispatch ACC_MEM_LO (serializeTxWithCpi c K.metas [K.ko] liqMode1Ix pid hCpi) = .ok () sPost ∧
      Mode1ChainPost c K h.d h.m h.f h.kpA h.i.toNat h.k.toNat (commitTx c K.metas [K.ko] sPost) := by
  have keysN : (K.metas.map TxAccMeta.key).Nodup := h.keys
  have len9 : 9 ≤ K.metas.length := Nat.le_of_eq K.metas_length.symm
  have len7 : 7 ≤ K.metas.length := Nat.le_trans (by decide) len9
  let b : TxSlotBundle c K.metas [K.ko] liqMode1Ix pid 9 := mkCanonBundle (k := 9) h.bounds len9
  let b7 : TxSlotBundle c K.metas [K.ko] liqMode1Ix pid 7 :=
    mkCanonBundle (k := 7) h.bounds len7
  have nd (j : Fin 9) : b.nonDup j = true := by
    simp only [b, mkCanonBundle, Bool.not_eq_true']
    exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup c _ _ keysN j.val (Nat.lt_of_lt_of_le j.isLt len9)
  have nd7 (j : Fin 7) : b7.nonDup j = true := by
    simp only [b7, mkCanonBundle, Bool.not_eq_true']
    exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup c _ _ keysN j.val (Nat.lt_of_lt_of_le j.isLt len7)
  have ad := slot_acct b (i := 0) h.hd
  have am := slot_acct b (i := 1) h.hm
  have af := slot_acct b (i := 2) h.hf
  have ak := slot_acct b (i := 7) h.hk
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := by simp only [ad, h.size.1, Nat.le_refl]
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := by simp only [am, h.size.2.1, Nat.le_refl]
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by simp only [af, h.size.2.2.1, Nat.le_refl]
  have ks : portfolioLayout.totalSize.toNat ≤ (b.acct 7).data.size := by simp only [ak, h.size.2.2.2, Nat.le_refl]
  have facts (j : Fin 9) := ConstructiveChainAuto.slotFacts b j.isLt (nd j)
  have pf := mode0_bundle_frame b7 nd7 ds ms fs
  have fs' : PflOff.size.toNat ≤ (b.acct 7).data.size := portfolioLayout_totalSize ▸ ks
  have fs2 : PflOff.size.toNat ≤ (b.acct 2).data.size := portfolioLayout_totalSize ▸ fs
  have pfb : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := pf
  have pf7 : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 7) :=
    ⟨pf.vd, pf.vm, (facts 7).spanValid fs',
      pf.dm, b.lift_disj_data (i := 0) (j := 7) (by decide) (nd 0) (nd 7) ds fs',
      b.lift_disj_data (i := 1) (j := 7) (by decide) (nd 1) (nd 7) ms fs'⟩
  have qf : TypedTradeWire3.QuadFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 7) :=
    ⟨pf, pf7, b.lift_disj_data (i := 2) (j := 7) (by decide) (nd 2) (nd 7) fs2 fs'⟩
  have rd := (facts 0).readStruct (svm_codec Dex) ds
  have rm := (facts 1).readStruct (svm_codec Market) ms
  have rh := (facts 2).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)
  have rk := (facts 7).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) ks)
  rw [ad] at rd
  rw [am] at rm
  rw [af] at rh
  rw [ak] at rk
  have leg (j : UInt64) (hj : j.toNat < 8) : Leg.read b.sPre (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes h.f.data j.toNat := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, af] using!
      TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout) portfolioLayout.elem b
        (nd 2) fs (by decide) hj
  have legK (j : UInt64) (hj : j.toNat < 8) : Leg.read b.sPre (legPtrAt (b.dataPtr 7) j) =
      portfolioLayout.readSlotBytes h.kpA.data j.toNat := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, ak] using!
      TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout) portfolioLayout.elem b
        (nd 7) ks (by decide) hj
  obtain ⟨clk, clock, clockFrame, spClk⟩ := clock_sample b
  have ctx := (show Ctx b.sPre b.sPre (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) h.i) _ _ _ _ from ⟨rd, rm, rh, leg h.i h.idx, MemStackOr.refl _ _⟩).stackOnly
      (pf.leg h.idx) clockFrame
  have kctx := (show Ctx b.sPre b.sPre (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 7)
      (legPtrAt (b.dataPtr 7) h.k) _ _ _ _ from ⟨rd, rm, rk, legK h.k h.kidx, MemStackOr.refl _ _⟩).stackOnly
      (pf7.leg h.kidx) clockFrame
  let sC : SvmState := { b.sPre with cpiHandler := hCpi }
  let clkC : SvmState := { clk with cpiHandler := hCpi }
  have clockC : Core.Kernels.getClockSlot sC = .ok c.slot clkC := by
    have cf : CpiHandlerFree Core.Kernels.getClockSlot := by cpi_free
    exact cf hCpi _ _ _ clock
  have legs (j : UInt64) (hj : j.toNat < 8) : Leg.read clkC (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes h.f.data j.toNat :=
    (leg_read_of_frame pf.vp hj clockFrame).trans (leg j hj)
  have legsK (j : UInt64) (hj : j.toNat < 8) : Leg.read clkC (legPtrAt (b.dataPtr 7) j) =
      portfolioLayout.readSlotBytes h.kpA.data j.toNat :=
    (leg_read_of_frame pf7.vp hj clockFrame).trans (legK j hj)
  have clean := (show Ctx clkC clkC (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) h.i) _ _ _ _
    from ⟨ctx.rd, ctx.rm, ctx.rh, ctx.rl, MemStackOr.refl _ _⟩)
  have kclean := (show Ctx clkC clkC (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 7) (legPtrAt (b.dataPtr 7) h.k) _ _ _ _
    from ⟨kctx.rd, kctx.rm, kctx.rh, kctx.rl, MemStackOr.refl _ _⟩)
  have wr (j : Fin 9) (hj : j.val ∈ [0, 1, 2, 3, 5, 7]) : metaIsWritable K.metas (b.key j) = true := by
    apply ChainLiveness.metaIsWritable_of_getElem _ (Nat.lt_of_lt_of_le j.isLt b.hLen)
    match j with
    | 0 | 1 | 2 | 3 | 5 | 7 => rfl
    | 4 | 6 | 8 => exact absurd hj (by decide)
  have key (j : Fin 9) : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr j.val)) = b.key j :=
    b.lift_read_keyPtr (i := j) (nd j)
  have mkey : readPubkey clk (AccountView.keyPtr (b.slotPtr 1)) = K.mkt := by
    have stable := clockFrame.readPubkey_outside (facts 1).keySpan (off := 0) (by decide) (by simp)
    rw [u64_add_0] at stable
    exact stable.trans (key 1)
  have wallSlots : ∀ x, TypedTradeWire3.QuadWall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 7) x →
      b.inDirtyDataSlots [0, 1, 2, 7] x := by
    intro x hx
    change dirtyData b [0, 1, 2, 7] x
    rcases hx with hx | hx | hx | hx
    · exact in_dirtyData_base (i := 0) (by decide) (nd 0) (Nat.le_trans ds (Nat.le_add_right ..)) hx
    · exact in_dirtyData_base (i := 1) (by decide) (nd 1) (Nat.le_trans ms (Nat.le_add_right ..)) hx
    · exact in_dirtyData_base (i := 2) (by decide) (nd 2) (Nat.le_trans fs2 (Nat.le_add_right ..)) hx
    · exact in_dirtyData_base (i := 7) (by decide) (nd 7) (Nat.le_trans fs' (Nat.le_add_right ..)) hx
  have lift {t : SvmState} (hW : MemStackOr clkC t
      (TypedTradeWire3.QuadWall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 7))) :
      MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2, 7]) :=
    MemStackOr.stack_then clockFrame (hW.weaken fun _ hx => wallSlots _ hx)
  have keySpan : FrameAuto.WithinSlot b 1 (AccountView.keyPtr (b.slotPtr 1)) 32 :=
    FrameAuto.slot_subspan (off := 8) (nd 1) (by
      change 40 ≤ 88 + (b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat
      svm_wire_arith)
  have takerSpan : FrameAuto.WithinSlot b 7 (b.dataPtr 7) PflOff.size :=
    FrameAuto.slot_data_span (nd 7) (Nat.le_trans fs' (Nat.le_add_right _ _))
  have wall012 : ∀ {x}, Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) h.i) x →
      b.inDirtyDataSlots [0, 1, 2] x := by
    intro x hx
    change dirtyData b [0, 1, 2] x
    rcases hx with hd | hm | hp | hl
    · exact in_dirtyData_base (i := 0) (by decide) (nd 0) (Nat.le_trans ds (Nat.le_add_right ..)) hd
    · exact in_dirtyData_base (i := 1) (by decide) (nd 1) (Nat.le_trans ms (Nat.le_add_right ..)) hm
    · exact in_dirtyData_base (i := 2) (by decide) (nd 2)
        (Nat.le_trans (by decide) (Nat.le_trans fs (Nat.le_add_right ..))) hp
    · apply in_dirtyData_base (i := 2) (by decide) (nd 2) (Nat.le_trans fs (Nat.le_add_right ..))
      change (legPtrAt (b.dataPtr 2) h.i).toNat ≤ x.toNat ∧
        x.toNat < (legPtrAt (b.dataPtr 2) h.i).toNat + 104 at hl
      rw [legPtrAt_toNat pfb h.idx] at hl
      change (b.dataPtr 2).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 2).toNat + 976
      have hidx := h.idx
      omega
  have hv7 := h.data
  let h1 : Mode1Conditions ACC_MEM_LO sC := {
    dex := b.slotPtr 0, mkt := b.slotPtr 1, victim := b.slotPtr 2, liqTok := b.slotPtr 3
    mint := b.slotPtr 4, vault := b.slotPtr 5, tokProg := b.slotPtr 6, kp := b.slotPtr 7, ko := b.slotPtr 8
    ix := ixSlice b, pid := b.progIdPtr
    sIn := clkC, D := Dex.readBytes h.d.data, M := Market.readBytes h.m.data
    H := PortfolioHeader.readBytes h.f.data, L := portfolioLayout.readSlotBytes h.f.data h.i.toNat
    HK := PortfolioHeader.readBytes h.kpA.data, LK := portfolioLayout.readSlotBytes h.kpA.data h.k.toNat
    i := h.i, k := h.k, slot := c.slot
    unpack := cpi_ok (m := Core.TradeAndLiqOps.LiquidateBaseAccs.unpack ACC_MEM_LO)
      (by
        unfold Core.TradeAndLiqOps.LiquidateBaseAccs.unpack
        cpi_free)
      (bind_step (fwd_unpack7 b PErr.aliasedAccounts (by decide) (fun j _ => nd j)).run rfl) hCpi
    num := congrArg (fun x => SvmStep.ok x sC)
      (by simpa only [TxSlotBundle.specs, txAccSpecs_length, K.metas_length, show UInt64.ofNat 9 = 9 from rfl,
          show sC.readU64 ACC_MEM_LO = b.sPre.readU64 ACC_MEM_LO from rfl]
        using b.validInput.numAccsEq)
    mode := by
      unfold loadOptU8
      exact congrArg (fun x => SvmStep.ok x sC) (readIxByte b 1 (by decide))
    qty := by
      unfold loadOptU64
      exact congrArg (fun x => SvmStep.ok x sC) (readIxWord b 2 (by decide))
    checks := cpi_ok (by
        unfold TypedLiqMode1.checkDMP TypedTradeWire1.DMPChecks
        cpi_free)
      (mode0_bundle_checks b7 nd7 (fun j hj => wr ⟨j.val, by omega⟩ (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false]
          omega))
        h.hd h.hm h.hf ⟨h.owner.1, h.owner.2.1, h.owner.2.2.1⟩ ⟨h.size.1, h.size.2.1, h.size.2.2.1⟩
        ⟨h.magic.1, h.magic.2.1, h.magic.2.2.1⟩) hCpi
    marketDex := (Market.require_dex_ok_iff ..).mpr
        ⟨(congrArg Market.dex rm).trans (h.linked.1.trans (key 0).symm), rfl⟩
    victimDex := (PortfolioHeader.require_dex_ok_iff ..).mpr
        ⟨(congrArg PortfolioHeader.dex rh).trans (h.linked.2.1.trans (key 0).symm), rfl⟩
    vaultMint := cpi_ok (by
        unfold checkDexVaultAndMint
        cpi_free)
      (mode0_bundle_vault b7 nd7 rd h.vault.1 h.vault.2.1 h.vault.2.2
        h.mintOwner ((slot_acct b7 (i := 5) h.hv) ▸ h.vaultOwner)) hCpi
    distinct := (requireKeyNe_ok_iff ..).mpr
        ⟨fun eq => b.key_ne (by decide : (3 : Fin 9) ≠ 5) (nd 3) (nd 5)
          ((key 3).symm.trans (eq.trans (key 5))), rfl⟩
    statusRead := (fieldRun Market.status rm (action := Market.get_status (b.dataPtr 1))).trans
      (congrArg (fun x => SvmStep.ok x sC) h.data.activeMarket)
    clock := clockC
    oracle := by
      unfold checkOracleFresh
      exact bind_step (fieldRun Market.lastOracleSlot clean.rm)
        (bind_step (fieldRun Market.maxStaleness clean.rm) (guard (decide_eq_true h.data.fresh)))
    scan := find_leg_from_slots h.idx legs h.first ⟨h.data.activeLeg, h.target.1⟩
    marketKey := (Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market clean.rl).trans (h.target.2.trans mkey.symm), rfl⟩
    frame := qf, idx := h.idx, kidx := h.kidx, reads := clean, kreads := kclean
    room := ⟨spClk ▸ by decide, spClk ▸ by decide⟩
    guards := fun t hW => by
      have w0 : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]) :=
        MemStackOr.stack_then clockFrame (hW.weaken fun _ hx => wall012 hx)
      have hu (j : Fin 9) := b.hdr_unchanged_of_inDirtyDataSlots w0 (nd j)
      have info (j : Fin 9) := b.slot_hdr_info_of_unchanged (nd j) (hu j)
      have hv88 (j : Fin 9) : SpanValid (b.slotPtr j.val) 88 := by
        have hI := b.slot_info (nd j)
        have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have h88 : (88 : UInt64).toNat = 88 := rfl
        exact ⟨by omega, by omega⟩
      have hdN (j : Fin 9) (hj : j.val < b.specs.length) : ∀ x, inSpan (nthCursorAt ACC_MEM_LO b.specs j.val)
          (accHeaderSize (b.specs[j.val]'hj)) x → ¬ b.inDirtyDataSlots [0, 1, 2] x := by
        have hs : accHeaderSize (b.specs[j.val]'hj) = 88 := by
          have hd : (b.specs[j.val]'hj).isDup = false := b.hNonDup j (nd j)
          simp only [accHeaderSize, hd, Bool.false_eq_true, ↓reduceIte]
        intro x hx
        rw [hs] at hx
        exact hdr_disj_dirty b (nd j) [0, 1, 2] x hx
      have sl : 9 ≤ b.specs.length := by
        rw [TxSlotBundle.specs, txAccSpecs_length, K.metas_length]
        exact Nat.le_refl _
      have c6 := MemStackOr.validInput_cursor_readback b.validInput w0 (idx := 6) (by omega) (hdN 6 (by omega))
      have c7 := MemStackOr.validInput_cursor_readback b.validInput w0 (idx := 7) (by omega) (hdN 7 (by omega))
      have c8 := MemStackOr.validInput_cursor_readback b.validInput w0 (idx := 8) (by omega) (hdN 8 (by omega))
      have disj7 : ∀ x, inSpan (b.dataPtr 7) PflOff.size x →
          ¬ Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) h.i) x := by
        intro x hx hw
        have hdp := pf7.dp
        have hmp := pf7.mp
        have hlp := qf.disjLS
        unfold spansDisjoint at hdp hmp hlp
        unfold inSpan at hx
        rcases hw with hw | hw | hw | hw
        · unfold inSpan at hw
          omega
        · unfold inSpan at hw
          omega
        · have hw' := hdr_pfl hw
          unfold inSpan at hw'
          omega
        · have hw' := TypedTradeWire3.legPtrAt_inSpan_pfl pfb h.idx hw
          unfold inSpan at hw'
          omega
      have hrT : PortfolioHeader.read t (b.dataPtr 7) = PortfolioHeader.readBytes h.kpA.data :=
        (Percolator.Verify.TypedLiqId.pfl_read_frame pf7 hW disj7).1.trans kclean.rh
      have prog7 := bundle_progId_stable b w0 (nd 7)
      have inf7 := info 7
      rw [ak] at inf7
      have un7 := (b.slot_unchanged_of_memStackOr
        (w0.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) (nd 7) (by decide)).2
      have mag7 : t.readU32 (AccountView.dataPtr (b.slotPtr 7)) = MAGIC_PORTFOLIO := by
        have e := un7.readU32 (off := 0) (b.slot_spanValid (nd 7)).1 (by
          change 0 + 4 ≤ (UInt64.ofNat (b.acct 7).data.size).toNat
          rw [ak, h.size.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by decide)]
          decide)
        have m0 := (facts 7).readU32 0 (by
          rw [ak, h.size.2.2.2]
          decide)
        have hm7 : byteArrayReadU32 h.kpA.data 0 = MAGIC_PORTFOLIO := h.magic.2.2.2
        rw [UInt64.toNat_zero, ak, hm7] at m0
        rw [u64_add_0] at e m0
        exact e.symm.trans m0
      refine ⟨c6.1, c7.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (requireNonDup_ok_iff ..).mpr ⟨c7.2.2.2.1.mpr (b.hNonDup 7 (nd 7)), rfl⟩
      · exact (requireNonDup_ok_iff ..).mpr ⟨c8.2.2.2.1.mpr (b.hNonDup 8 (nd 8)), rfl⟩
      · refine (requireSigner_ok_iff ..).mpr ⟨?_, rfl⟩
        have e := (hu 8).readU8 (off := ABI.accIsSignerOffset) (hv88 8) (by decide)
        exact fun hz => (facts 8).signer_ne (List.mem_singleton.mpr rfl) (e.trans hz)
      · refine (requireWritable_ok_iff ..).mpr ⟨?_, rfl⟩
        have e := (hu 7).readU8 (off := ABI.accIsWritableOffset) (hv88 7) (by decide)
        exact fun hz => (facts 7).writable_ne (wr 7 (by decide)) (e.trans hz)
      · exact (requireKeyNe_ok_iff ..).mpr
          ⟨fun eq => b.key_ne (by decide : (2 : Fin 9) ≠ 7) (nd 2) (nd 7)
            ((info 2).1.symm.trans (eq.trans (info 7).1)), rfl⟩
      · exact bind_step (fwd_checkOwned _ _ _ _ (inf7.2.1.trans (h.owner.2.2.2.trans prog7.symm))
          (inf7.2.2.1.trans (by rw [h.size.2.2.2, portfolioLayout_totalSize, UInt64.ofNat_toNat]))).run
          (fwd_checkMagic _ _ _ _ mag7).run
      · exact (PortfolioHeader.require_dex_ok_iff ..).mpr
          ⟨(congrArg PortfolioHeader.dex hrT).trans (h.linked.2.2.1.trans (info 0).1.symm), rfl⟩
      · exact (PortfolioHeader.require_owner_ok_iff ..).mpr
          ⟨(congrArg PortfolioHeader.owner hrT).trans (h.linked.2.2.2.trans (info 8).1.symm), rfl⟩
    pubkeys := fun t hW => by
      have writes := lift hW
      have hdr := b.slot_hdr_info_of_unchanged (nd 1) (b.hdr_unchanged_of_inDirtyDataSlots writes (nd 1))
      have prog := bundle_progId_stable b writes (nd 1)
      rw [am] at hdr
      exact ⟨hdr.2.1.trans (h.owner.2.1.trans prog.symm),
        hdr.2.2.1.trans (by rw [h.size.2.1, UInt64.ofNat_toNat]), hdr.1.trans h.target.2.symm⟩
    nonzero := fun hz => by
      have lo := (b.slot_info (nd 1)).1
      change ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat at lo
      change b.slotPtr 1 = 0 at hz
      rw [hz] at lo
      exact (by decide : ¬ ACC_MEM_LO.toNat ≤ 0) lo
    keyValid := (facts 1).keySpan
    keyDisj := FrameAuto.slots_disjoint keySpan takerSpan (by decide) (nd 1) (nd 7)
    activeMarket := hv7.activeMarket, magic := h.magic.2.1, fresh := hv7.fresh
    activeLeg := hv7.activeLeg, openLeg := hv7.openLeg, risk := hv7.risk, liveOi := hv7.liveOi
    entry := hv7.entry, noPnl := hv7.noPnl, noCapital := hv7.noCapital, noLock := hv7.noLock
    noFee := hv7.noFee, fits := hv7.fits, unhealthy := hv7.unhealthy, count := hv7.count
    mm := hv7.mm, im := hv7.im, dropMm := hv7.dropMm, dropIm := hv7.dropIm
    other := fun j hj ne => by
      change (Leg.read clkC (legPtrAt (b.dataPtr 2) j)).active = 0 ∨
        (Leg.read clkC (legPtrAt (b.dataPtr 2) j)).side = SIDE_FLAT
      rw [legs j hj]
      exact h.other j.toNat hj (fun eq => ne (UInt64.toNat_inj.mp eq))
    kfree := hv7.kfree
    kocc := fun j hj => by
      change (Leg.read clkC (legPtrAt (b.dataPtr 7) j)).active ≠ 0
      rw [legsK j (Nat.lt_trans hj h.kidx)]
      exact h.kocc j.toNat hj
    kmiss := fun j hj => by
      change (Leg.read clkC (legPtrAt (b.dataPtr 7) j)).active = 0 ∨
        (Leg.read clkC (legPtrAt (b.dataPtr 7) j)).marketId ≠ (Market.readBytes h.m.data).marketId
      rw [legsK j hj]
      exact h.kmiss j.toNat hj
    kother := fun j hj ne => by
      change (Leg.read clkC (legPtrAt (b.dataPtr 7) j)).active = 0 ∨
        (Leg.read clkC (legPtrAt (b.dataPtr 7) j)).side = SIDE_FLAT
      rw [legsK j hj]
      exact h.kother j.toNat hj (fun eq => ne (UInt64.toNat_inj.mp eq))
    kmm := hv7.kmm, kim := hv7.kim, kcap := hv7.kcap, kcnt := hv7.kcnt
    kfits := hv7.kfits, kback := hv7.kback, kcover := hv7.kcover }
  obtain ⟨sPost, hand, post⟩ := handleLiquidate_mode1_exists h1
  have parse : Input.parseIxOnly ACC_MEM_LO sC =
      .ok (UInt64.ofNat K.metas.length, b.slotPtr 0, ixSlice b, b.progIdPtr) sC :=
    (b.validInputWithCpi hCpi).parseIxOnly_valid
  have opcode : sC.readU8 (ixSlice b).ptr = 12 := by
    have e := readIxByte b 0 (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at e
    exact e
  have ixLen : 1 ≤ (ixSlice b).len.toNat := by
    change 1 ≤ (10 : Nat)
    decide
  have hdisp : Core.dispatch ACC_MEM_LO sC = .ok () sPost := by
    rw [TypedChainComposition.dispatch_eq_route parse ixLen, opcode]
    exact hand
  obtain ⟨pDex, pMkt, pHdr, pMm, pIm, pLeg, pSib, ⟨nM, nI, hnM, hnI, pKeep⟩, pKSib, pWall⟩ := post
  have dexEq : ∀ x : UInt64, (b.dataPtr 0).toNat ≤ x.toNat → x.toNat < (b.dataPtr 0).toNat + 136 →
      clkC.mem x = sPost.mem x :=
    memEq_of_dex_read pf.vd (clean.rd.trans pDex.symm)
  have wall' : MemStackOr clkC sPost (fun x => inSpan (b.dataPtr 1) Market.size x ∨
      inSpan (b.dataPtr 2) PflOff.size x ∨ inSpan (b.dataPtr 7) PflOff.size x) := by
    intro x hx
    by_cases hd : inSpan (b.dataPtr 0) Dex.size x
    · exact (dexEq x hd.1 hd.2).symm
    · refine pWall x fun hor => hx ?_
      rcases hor with e | e | e | e | e
      · exact Or.inl e
      · exact absurd e hd
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
  have writes : MemStackOr b.sPre sPost (b.inDirtyDataSlots [1, 2, 7]) :=
    MemStackOr.stack_then clockFrame (wall'.weaken fun x hx => by
      change dirtyData b [1, 2, 7] x
      rcases hx with hx | hx | hx
      · exact in_dirtyData_base (i := 1) (by decide) (nd 1) (Nat.le_trans ms (Nat.le_add_right ..)) hx
      · exact in_dirtyData_base (i := 2) (by decide) (nd 2) (Nat.le_trans fs2 (Nat.le_add_right ..)) hx
      · exact in_dirtyData_base (i := 7) (by decide) (nd 7) (Nat.le_trans fs' (Nat.le_add_right ..)) hx)
  have read (j : Fin 9) (hj : j.val ∈ [0, 1, 2, 3, 5, 7]) :=
    ConstructiveChainAuto.fwd_commitTx_readback (b := b) (written := [1, 2, 7]) writes ⟨nd j, wr j hj⟩
  have frT (j : Nat) (hj : j < 8) : portfolioLayout.readSlotBytes
      ((commitTx c K.metas [K.ko] sPost).acctOrEmpty (b.key 2)).data j =
        Leg.read sPost (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat] using!
      (TypedArrayAuto.StructArrayLens.slotReadback_codec (L := legLayout) portfolioLayout.elem
        (read 2 (by decide)) fs (by decide) hj).symm
  have frK (j : Nat) (hj : j < 8) : portfolioLayout.readSlotBytes
      ((commitTx c K.metas [K.ko] sPost).acctOrEmpty (b.key 7)).data j =
        Leg.read sPost (legPtrAt (b.dataPtr 7) (UInt64.ofNat j)) := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat] using!
      (TypedArrayAuto.StructArrayLens.slotReadback_codec (L := legLayout) portfolioLayout.elem
        (read 7 (by decide)) ks (by decide) hj).symm
  have untouched (key : Pubkey) (hm : key ≠ K.mkt) (hf : key ≠ K.tgt) (hk : key ≠ K.kp) :
      (commitTx c K.metas [K.ko] sPost).accts key = c.accts key := by
    apply b.commitTx_untouched_of_memStackOr rfl
      (writes.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
    · intro j _ eq mem
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
      rcases mem with e | e | e
      · exact hm (by simpa only [show j = 1 from Fin.ext e] using! eq.symm)
      · exact hf (by simpa only [show j = 2 from Fin.ext e] using! eq.symm)
      · exact hk (by simpa only [show j = 7 from Fin.ext e] using! eq.symm)
    · intro absent
      by_cases hd : key = K.dex
      · exact (Option.some_ne_none h.d (h.hd.symm.trans ((congrArg c.accts hd.symm).trans absent))).elim
      · have nq : K.liqTok ≠ key := fun e =>
          Option.some_ne_none h.q (h.hq.symm.trans ((congrArg c.accts e).trans absent))
        have nv : K.vault ≠ key := fun e =>
          Option.some_ne_none h.v (h.hv.symm.trans ((congrArg c.accts e).trans absent))
        simp [Mode1Keys.metas, metaIsWritable, beq_false_of_ne (Ne.symm hd), beq_false_of_ne hm.symm,
          beq_false_of_ne hf.symm, beq_false_of_ne hk.symm, beq_false_of_ne nq, beq_false_of_ne nv]
  have dexKept : (commitTx c K.metas [K.ko] sPost).accts K.dex = some h.d :=
    (untouched K.dex (b.key_ne (by decide : (0 : Fin 9) ≠ 1) (nd 0) (nd 1))
      (b.key_ne (by decide : (0 : Fin 9) ≠ 2) (nd 0) (nd 2))
      (b.key_ne (by decide : (0 : Fin 9) ≠ 7) (nd 0) (nd 7))).trans h.hd
  have hdrT := ((read 2 (by decide)).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs))
  have mktT := ((read 1 (by decide)).readStruct (svm_codec Market) ms)
  refine ⟨sPost, hdisp, ⟨h.d, _, _, _, dexKept, (read 1 (by decide)).lookup, (read 2 (by decide)).lookup,
    (read 7 (by decide)).lookup, rfl, mktT.trans pMkt, hdrT.trans pHdr, ?_, ?_, ?_, ?_, ⟨nM, nI, hnM, hnI, ?_⟩, ?_⟩,
    untouched⟩
  · have e : (PortfolioHeader.readBytes ((commitTx c K.metas [K.ko] sPost).acctOrEmpty (b.key 2)).data).totalMm =
        (PortfolioHeader.read sPost (b.dataPtr 2)).totalMm := congrArg PortfolioHeader.totalMm hdrT
    rw [e]
    exact pMm
  · have e : (PortfolioHeader.readBytes ((commitTx c K.metas [K.ko] sPost).acctOrEmpty (b.key 2)).data).totalIm =
        (PortfolioHeader.read sPost (b.dataPtr 2)).totalIm := congrArg PortfolioHeader.totalIm hdrT
    rw [e]
    exact pIm
  · have tI := frT h.i.toNat h.idx
    rw [UInt64.ofNat_toNat] at tI
    exact tI.trans pLeg
  · intro j hj ne
    have hj' : (UInt64.ofNat j).toNat < 8 := by simpa only [legLayout.ofNat_toNat_of_lt hj] using hj
    refine (frT j hj).trans ((pSib (UInt64.ofNat j) hj' (fun eq => ne
      ((legLayout.ofNat_toNat_of_lt hj).symm.trans (congrArg UInt64.toNat eq)))).trans ?_)
    simpa only [legLayout.ofNat_toNat_of_lt hj] using! legs (UInt64.ofNat j) hj'
  · have tK := frK h.k.toNat h.kidx
    rw [UInt64.ofNat_toNat] at tK
    exact tK.trans pKeep
  · intro j hj ne
    have hj' : (UInt64.ofNat j).toNat < 8 := by simpa only [legLayout.ofNat_toNat_of_lt hj] using hj
    refine (frK j hj).trans ((pKSib (UInt64.ofNat j) hj' (fun eq => ne
      ((legLayout.ofNat_toNat_of_lt hj).symm.trans (congrArg UInt64.toNat eq)))).trans ?_)
    simpa only [legLayout.ofNat_toNat_of_lt hj] using! legsK (UInt64.ofNat j) hj'
/-- Sufficient-condition liquidation existence across the three supported liquidation families: unsigned
`Op 13` dead-leg cleanup (`DeadConditions`), unsigned `Mode 0` single-leg bankrupt liquidation
(`Mode0ChainConditions`), and keeper-signed `Mode 1` settled zero-fee active-market takeover
(`Mode1ChainConditions`). -/
theorem undercollateralized_portfolio_admits_liquidation (c : Chain) (pid : Pubkey) (hCpi : VerifyCpiHandler)
    (dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey keeperPflKey keeperOwnerKey : Pubkey)
    (conditions : (Nonempty (DeadConditions c pid dexKey mktKey pflKey) ∨
      Nonempty (Mode0ChainConditions c pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey)) ∨
      Nonempty (Mode1ChainConditions c pid
        ⟨dexKey, mktKey, pflKey, liqTokKey, mintKey, vaultKey, tokProgKey, keeperPflKey, keeperOwnerKey⟩)) :
    (∃ metas ix t, Core.dispatch ACC_MEM_LO (serializeTx c metas [] ix pid) = .ok () t ∧
      ((∃ h : DeadConditions c pid dexKey mktKey pflKey,
        metas = op17Metas dexKey mktKey pflKey ∧ ix = clearDeadIx ∧ DeadPost h t) ∨
      (∃ h : Mode0ChainConditions c pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey,
        metas = liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey [] ∧ ix = liqMode0Ix ∧
        Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO (serializeTx c metas [] ix pid) = .ok () t ∧
        Mode0ChainPost c dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []
          h.d h.m h.f h.v h.i.toNat t))) ∨
    (∃ h : Mode1ChainConditions c pid
      ⟨dexKey, mktKey, pflKey, liqTokKey, mintKey, vaultKey, tokProgKey, keeperPflKey, keeperOwnerKey⟩, ∃ sPost,
      Core.dispatch ACC_MEM_LO (serializeTxWithCpi c (Mode1Keys.metas
        ⟨dexKey, mktKey, pflKey, liqTokKey, mintKey, vaultKey, tokProgKey, keeperPflKey, keeperOwnerKey⟩)
        [keeperOwnerKey] liqMode1Ix pid hCpi) = .ok () sPost ∧
      Mode1ChainPost c ⟨dexKey, mktKey, pflKey, liqTokKey, mintKey, vaultKey, tokProgKey, keeperPflKey,
        keeperOwnerKey⟩ h.d h.m h.f h.kpA h.i.toNat h.k.toNat (commitTx c (Mode1Keys.metas
        ⟨dexKey, mktKey, pflKey, liqTokKey, mintKey, vaultKey, tokProgKey, keeperPflKey, keeperOwnerKey⟩)
        [keeperOwnerKey] sPost)) := by
  rcases conditions with mode0 | mode1
  · exact Or.inl (bankrupt_single_leg_or_dead_chain_liquidation c pid dexKey mktKey pflKey liqTokKey mintKey
      vaultKey tokProgKey mode0)
  · obtain ⟨h⟩ := mode1
    obtain ⟨sPost, run, post⟩ := handleLiquidate_mode1_chain_exists c pid _ hCpi h
    exact Or.inr ⟨h, sPost, run, post⟩
end Percolator.Verify.TypedLiqMode1Chain
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMode1Chain."
