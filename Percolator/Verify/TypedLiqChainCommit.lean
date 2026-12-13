import Percolator.Verify.TypedLiquidationExists
namespace Percolator.Verify.TypedLiqChainCommit
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
/-- Canonical liquidation account table, with optional read-only sibling markets. -/
def liqMetas (dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey : Pubkey)
    (trailing : List Pubkey) : List TxAccMeta :=
  [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pflKey, true⟩, ⟨liqTokKey, true⟩, ⟨mintKey, false⟩,
    ⟨vaultKey, true⟩, ⟨tokProgKey, false⟩] ++ trailing.map fun k => ⟨k, false⟩
/-- Instruction data: opcode 12, mode 0, requested quantity 0 (full leg). -/
def liqMode0Ix : ByteArray := ⟨#[12, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
theorem liqMetas_length (dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey : Pubkey)
    (trailing : List Pubkey) :
    (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey trailing).length =
      7 + trailing.length := by
  simp only [liqMetas, List.length_append, List.length_cons, List.length_nil, List.length_map]
/-- Little-endian assembly of a 32-bit word from four bytes. -/
def u32Of (a0 a1 a2 a3 : UInt8) : UInt32 :=
  a0.toUInt32 ||| (a1.toUInt32 <<< 8) ||| (a2.toUInt32 <<< 16) ||| (a3.toUInt32 <<< 24)
theorem u32Of_inj {a0 a1 a2 a3 b0 b1 b2 b3 : UInt8} (h : u32Of a0 a1 a2 a3 = u32Of b0 b1 b2 b3) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have z0 : ∀ a : UInt8, a.toUInt32.toUInt8 = a := by decide
  have y0 : ∀ a : UInt8, (a.toUInt32 <<< 8).toUInt8 = 0 := by decide
  have y1 : ∀ a : UInt8, (a.toUInt32 <<< 16).toUInt8 = 0 := by decide
  have y2 : ∀ a : UInt8, (a.toUInt32 <<< 24).toUInt8 = 0 := by decide
  have w0 : ∀ a : UInt8, (a.toUInt32 >>> 8).toUInt8 = 0 := by decide
  have w1 : ∀ a : UInt8, ((a.toUInt32 <<< 8) >>> 8).toUInt8 = a := by decide
  have w2 : ∀ a : UInt8, ((a.toUInt32 <<< 16) >>> 8).toUInt8 = 0 := by decide
  have w3 : ∀ a : UInt8, ((a.toUInt32 <<< 24) >>> 8).toUInt8 = 0 := by decide
  have v0 : ∀ a : UInt8, (a.toUInt32 >>> 16).toUInt8 = 0 := by decide
  have v1 : ∀ a : UInt8, ((a.toUInt32 <<< 8) >>> 16).toUInt8 = 0 := by decide
  have v2 : ∀ a : UInt8, ((a.toUInt32 <<< 16) >>> 16).toUInt8 = a := by decide
  have v3 : ∀ a : UInt8, ((a.toUInt32 <<< 24) >>> 16).toUInt8 = 0 := by decide
  have u0 : ∀ a : UInt8, (a.toUInt32 >>> 24).toUInt8 = 0 := by decide
  have u1 : ∀ a : UInt8, ((a.toUInt32 <<< 8) >>> 24).toUInt8 = 0 := by decide
  have u2 : ∀ a : UInt8, ((a.toUInt32 <<< 16) >>> 24).toUInt8 = 0 := by decide
  have u3 : ∀ a : UInt8, ((a.toUInt32 <<< 24) >>> 24).toUInt8 = a := by decide
  have e0 := congrArg (fun x : UInt32 => x.toUInt8) h
  have e1 := congrArg (fun x : UInt32 => (x >>> 8).toUInt8) h
  have e2 := congrArg (fun x : UInt32 => (x >>> 16).toUInt8) h
  have e3 := congrArg (fun x : UInt32 => (x >>> 24).toUInt8) h
  unfold u32Of at e0 e1 e2 e3
  simp only [UInt32.shiftRight_or, UInt32.toUInt8_or, z0, y0, y1, y2, w0, w1, w2, w3, v0, v1, v2, v3,
    u0, u1, u2, u3, UInt8.zero_or, UInt8.or_zero] at e0 e1 e2 e3
  exact ⟨e0, e1, e2, e3⟩
theorem u64Of_inj {lo hi lo' hi' : UInt32}
    (h : lo.toUInt64 ||| (hi.toUInt64 <<< 32) = lo'.toUInt64 ||| (hi'.toUInt64 <<< 32)) :
    lo = lo' ∧ hi = hi' := by
  have lowOf (l h : UInt32) : (l.toUInt64 ||| (h.toUInt64 <<< 32)).toUInt32 = l := by
    simp only [UInt64.toUInt32_or]
    have hz : (h.toUInt64 <<< 32).toUInt32 = 0 := by
      apply UInt32.toNat_inj.mp
      simp [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, Nat.shiftLeft_eq]
    simp [hz]
  have highOf (l h : UInt32) : ((l.toUInt64 ||| (h.toUInt64 <<< 32)) >>> 32).toUInt32 = h := by
    apply UInt32.toNat_inj.mp
    have hl := l.toNat_lt
    have hh := h.toNat_lt
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_or, UInt64.toNat_shiftLeft,
      UInt32.toNat_toUInt64]
    have s : UInt64.toNat 32 % 64 = 32 := rfl
    have e : h.toNat <<< 32 % 2 ^ 64 = h.toNat <<< 32 := by
      rw [Nat.shiftLeft_eq]
      omega
    rw [s, e, Nat.shiftRight_or_distrib]
    have a : l.toNat >>> 32 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      omega
    rw [a, Nat.zero_or, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  exact ⟨(lowOf lo hi).symm.trans ((congrArg UInt64.toUInt32 h).trans (lowOf lo' hi')),
    (highOf lo hi).symm.trans ((congrArg (fun x : UInt64 => (x >>> 32).toUInt32) h).trans (highOf lo' hi'))⟩
theorem eq_add_of_toNat {a x k : UInt64} (hNW : a.toNat + k.toNat < 2 ^ 64) (h : x.toNat = a.toNat + k.toNat) :
    x = a + k := UInt64.toNat_inj.mp (h.trans (u64_add_toNat_noWrap hNW).symm)
/-- Equal 32-bit reads force equal bytes over the whole word. -/
theorem memEq_of_readU32 {s s' : SvmState} {a : UInt64} (hNW : a.toNat + 4 < 2 ^ 64)
    (h : s.readU32 a = s'.readU32 a) :
    ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 4 → s.mem x = s'.mem x := by
  obtain ⟨e0, e1, e2, e3⟩ := u32Of_inj h
  have k1 : (1 : UInt64).toNat = 1 := rfl
  have k2 : (2 : UInt64).toNat = 2 := rfl
  have k3 : (3 : UInt64).toNat = 3 := rfl
  intro x h1 h2
  rcases (by omega : x.toNat = a.toNat ∨ x.toNat = a.toNat + 1 ∨ x.toNat = a.toNat + 2 ∨
      x.toNat = a.toNat + 3) with c | c | c | c
  · rw [UInt64.toNat_inj.mp c]
    exact e0
  · rw [eq_add_of_toNat (a := a) (x := x) (k := 1) (by omega) (by omega)]
    exact e1
  · rw [eq_add_of_toNat (a := a) (x := x) (k := 2) (by omega) (by omega)]
    exact e2
  · rw [eq_add_of_toNat (a := a) (x := x) (k := 3) (by omega) (by omega)]
    exact e3
/-- Equal 64-bit reads force equal bytes over the whole word. -/
theorem memEq_of_readU64 {s s' : SvmState} {a : UInt64} (hNW : a.toNat + 8 < 2 ^ 64)
    (h : s.readU64 a = s'.readU64 a) :
    ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 → s.mem x = s'.mem x := by
  obtain ⟨lo, hi⟩ := u64Of_inj h
  have k4 : (4 : UInt64).toNat = 4 := rfl
  have a4 : (a + 4).toNat = a.toNat + 4 := u64_add_toNat_noWrap (by omega)
  intro x h1 h2
  by_cases hx : x.toNat < a.toNat + 4
  · exact memEq_of_readU32 (by omega) lo x h1 hx
  · exact memEq_of_readU32 (a := a + 4) (by omega) hi x (by omega) (by omega)
/-- Equal pubkey reads force equal bytes over the whole key. -/
theorem memEq_of_readPubkey {s s' : SvmState} {a : UInt64} (hNW : a.toNat + 32 < 2 ^ 64)
    (h : readPubkey s a = readPubkey s' a) :
    ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 32 → s.mem x = s'.mem x := by
  have k8 : (8 : UInt64).toNat = 8 := rfl
  have k16 : (16 : UInt64).toNat = 16 := rfl
  have k24 : (24 : UInt64).toNat = 24 := rfl
  have a8 : (a + 8).toNat = a.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have a16 : (a + 16).toNat = a.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have a24 : (a + 24).toNat = a.toNat + 24 := u64_add_toNat_noWrap (by omega)
  have p0 := congrArg Pubkey.w0 h
  have p1 := congrArg Pubkey.w1 h
  have p2 := congrArg Pubkey.w2 h
  have p3 := congrArg Pubkey.w3 h
  intro x h1 h2
  by_cases c1 : x.toNat < a.toNat + 8
  · exact memEq_of_readU64 (by omega) p0 x h1 c1
  · by_cases c2 : x.toNat < a.toNat + 16
    · exact memEq_of_readU64 (a := a + 8) (by omega) p1 x (by omega) (by omega)
    · by_cases c3 : x.toNat < a.toNat + 24
      · exact memEq_of_readU64 (a := a + 16) (by omega) p2 x (by omega) (by omega)
      · exact memEq_of_readU64 (a := a + 24) (by omega) p3 x (by omega) (by omega)
/-- Equal byte reads are equal bytes. -/
theorem memEq_of_readU8 {s s' : SvmState} {a : UInt64} (h : s.readU8 a = s'.readU8 a) :
    ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 1 → s.mem x = s'.mem x := by
  intro x h1 h2
  rw [UInt64.toNat_inj.mp (by omega : x.toNat = a.toNat)]
  exact h
/-- A parsed `Dex` record determines every byte of its span (the fields tile all 136 bytes). -/
theorem memEq_of_dex_read {s s' : SvmState} {d : Ptr} (hv : SpanValid d Dex.size)
    (h : Dex.read s d = Dex.read s' d) :
    ∀ x : UInt64, d.toNat ≤ x.toNat → x.toNat < d.toNat + 136 → s.mem x = s'.mem x := by
  have hs : Dex.size.toNat = 136 := rfl
  have hb := hv.2
  have no (o : UInt64) (ho : o.toNat ≤ 136) : (d + o).toNat = d.toNat + o.toNat :=
    u64_add_toNat_noWrap (by omega)
  have f0 := congrArg Dex.magic h
  have f1 := congrArg Dex.version h
  have f2 := congrArg Dex.vaultBump h
  have f3 := congrArg Dex.decimals h
  have f4 := congrArg Dex.allowFreeze h
  have f5 := congrArg Dex.quoteMint h
  have f6 := congrArg Dex.vaultPda h
  have f7 := congrArg Dex.nextMarketId h
  have f8 := congrArg Dex.nextPortfolioId h
  have f9 := congrArg Dex.vaultBalance h
  have f10 := congrArg Dex.totalCapital h
  have f11 := congrArg Dex.totalInsurance h
  have f12 := congrArg Dex.totalResidual h
  have f13 := congrArg Dex.totalRewards h
  have f14 := congrArg Dex.totalBuffer h
  simp only [Dex.read] at f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  have o (off : UInt64) (w : Nat) (hw : off.toNat + w ≤ 136) : (d + off).toNat + w < 2 ^ 64 := by
    rw [no off (by omega)]
    omega
  have mk {off : UInt64} {w k : Nat} (hk : off.toNat = k) (hw : k + w ≤ 136)
      (g : ∀ x : UInt64, (d + off).toNat ≤ x.toNat → x.toNat < (d + off).toNat + w → s.mem x = s'.mem x) :
      ∀ x : UInt64, d.toNat + k ≤ x.toNat → x.toNat < d.toNat + k + w → s.mem x = s'.mem x :=
    fun x h1 h2 => by
      have n := no off (by omega)
      exact g x (by omega) (by omega)
  have g0 := mk (off := Dex.magicOff) (w := 4) (k := 0) rfl (by decide)
      (memEq_of_readU32 (o _ 4 (by decide)) f0)
  have g1 := mk (off := Dex.versionOff) (w := 1) (k := 4) rfl (by decide) (memEq_of_readU8 f1)
  have g2 := mk (off := Dex.vaultBumpOff) (w := 1) (k := 5) rfl (by decide) (memEq_of_readU8 f2)
  have g3 := mk (off := Dex.decimalsOff) (w := 1) (k := 6) rfl (by decide) (memEq_of_readU8 f3)
  have g4 := mk (off := Dex.allowFreezeOff) (w := 1) (k := 7) rfl (by decide) (memEq_of_readU8 f4)
  have g5 := mk (off := Dex.quoteMintOff) (w := 32) (k := 8) rfl (by decide)
      (memEq_of_readPubkey (o _ 32 (by decide)) f5)
  have g6 := mk (off := Dex.vaultPdaOff) (w := 32) (k := 40) rfl (by decide)
      (memEq_of_readPubkey (o _ 32 (by decide)) f6)
  have g7 := mk (off := Dex.nextMarketIdOff) (w := 8) (k := 72) rfl (by decide)
      (memEq_of_readU64 (o _ 8 (by decide)) f7)
  have g8 := mk (off := Dex.nextPortfolioIdOff) (w := 8) (k := 80) rfl (by decide)
      (memEq_of_readU64 (o _ 8 (by decide)) f8)
  have g9 := mk (off := Dex.vaultBalanceOff) (w := 8) (k := 88) rfl (by decide)
      (memEq_of_readU64 (o _ 8 (by decide)) f9)
  have g10 := mk (off := Dex.totalCapitalOff) (w := 8) (k := 96) rfl (by decide)
      (memEq_of_readU64 (o _ 8 (by decide)) f10)
  have g11 := mk (off := Dex.totalInsuranceOff) (w := 8) (k := 104) rfl (by decide)
      (memEq_of_readU64 (o _ 8 (by decide)) f11)
  have g12 := mk (off := Dex.totalResidualOff) (w := 8) (k := 112) rfl (by decide)
      (memEq_of_readU64 (o _ 8 (by decide)) f12)
  have g13 := mk (off := Dex.totalRewardsOff) (w := 8) (k := 120) rfl (by decide)
      (memEq_of_readU64 (o _ 8 (by decide)) f13)
  have g14 := mk (off := Dex.totalBufferOff) (w := 8) (k := 128) rfl (by decide)
      (memEq_of_readU64 (o _ 8 (by decide)) f14)
  intro x h1 h2
  rcases (by omega : (d.toNat + 0 ≤ x.toNat ∧ x.toNat < d.toNat + 0 + 4) ∨
      (d.toNat + 4 ≤ x.toNat ∧ x.toNat < d.toNat + 4 + 1) ∨
      (d.toNat + 5 ≤ x.toNat ∧ x.toNat < d.toNat + 5 + 1) ∨
      (d.toNat + 6 ≤ x.toNat ∧ x.toNat < d.toNat + 6 + 1) ∨
      (d.toNat + 7 ≤ x.toNat ∧ x.toNat < d.toNat + 7 + 1) ∨
      (d.toNat + 8 ≤ x.toNat ∧ x.toNat < d.toNat + 8 + 32) ∨
      (d.toNat + 40 ≤ x.toNat ∧ x.toNat < d.toNat + 40 + 32) ∨
      (d.toNat + 72 ≤ x.toNat ∧ x.toNat < d.toNat + 72 + 8) ∨
      (d.toNat + 80 ≤ x.toNat ∧ x.toNat < d.toNat + 80 + 8) ∨
      (d.toNat + 88 ≤ x.toNat ∧ x.toNat < d.toNat + 88 + 8) ∨
      (d.toNat + 96 ≤ x.toNat ∧ x.toNat < d.toNat + 96 + 8) ∨
      (d.toNat + 104 ≤ x.toNat ∧ x.toNat < d.toNat + 104 + 8) ∨
      (d.toNat + 112 ≤ x.toNat ∧ x.toNat < d.toNat + 112 + 8) ∨
      (d.toNat + 120 ≤ x.toNat ∧ x.toNat < d.toNat + 120 + 8) ∨
      (d.toNat + 128 ≤ x.toNat ∧ x.toNat < d.toNat + 128 + 8)) with
      c | c | c | c | c | c | c | c | c | c | c | c | c | c | c
  · exact g0 x c.1 c.2
  · exact g1 x c.1 c.2
  · exact g2 x c.1 c.2
  · exact g3 x c.1 c.2
  · exact g4 x c.1 c.2
  · exact g5 x c.1 c.2
  · exact g6 x c.1 c.2
  · exact g7 x c.1 c.2
  · exact g8 x c.1 c.2
  · exact g9 x c.1 c.2
  · exact g10 x c.1 c.2
  · exact g11 x c.1 c.2
  · exact g12 x c.1 c.2
  · exact g13 x c.1 c.2
  · exact g14 x c.1 c.2
/-- Full committed-chain postcondition of the Mode 0 live branch. -/
def Mode0ChainPost (c : Chain) (dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey : Pubkey)
    (trailing : List Pubkey) (d m f v : ChainAcct) (i : Nat) (t : SvmState) : Prop :=
  let post := commitTx c (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey trailing) [] t
  let L := portfolioLayout.readSlotBytes f.data i
  let M := Market.readBytes m.data
  let H := PortfolioHeader.readBytes f.data
  (∃ d' m' f' v', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
    post.accts pflKey = some f' ∧ post.accts vaultKey = some v' ∧
    d' = d ∧
    Market.readBytes m'.data =
      { closeWdM { M with status := STATUS_WINDDOWN } L.side L.rawBasis with
        activeLegs := M.activeLegs - 1 } ∧
    (PortfolioHeader.readBytes f'.data).capital = 0 ∧
    (PortfolioHeader.readBytes f'.data).totalMm =
      (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) ∧
    (PortfolioHeader.readBytes f'.data).totalIm =
      (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) ∧
    portfolioLayout.readSlotBytes f'.data i = zeroLeg ∧
    (portfolioLayout.readSlotBytes f'.data i).rawBasis.toNat < L.rawBasis.toNat ∧
    (∀ j, j < 8 → j ≠ i → portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
    v'.data = v.data) ∧
  ∀ k, k ≠ mktKey → k ≠ pflKey → post.accts k = c.accts k
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxCommitFrame
open Percolator.Verify.TypedLiquidationExists
/-- Seven present, distinct accounts and pure chain accounting/freshness premises. -/
structure Mode0ChainConditions (c : Chain) (pid dexKey mktKey pflKey liqTokKey mintKey vaultKey
    tokProgKey : Pubkey) where
  bounds : AgaveTxBounds c (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []) [] liqMode0Ix
  d : ChainAcct
  m : ChainAcct
  f : ChainAcct
  q : ChainAcct
  mint : ChainAcct
  v : ChainAcct
  token : ChainAcct
  hd : c.accts dexKey = some d
  hm : c.accts mktKey = some m
  hf : c.accts pflKey = some f
  hq : c.accts liqTokKey = some q
  hmint : c.accts mintKey = some mint
  hv : c.accts vaultKey = some v
  htoken : c.accts tokProgKey = some token
  keys : [dexKey, mktKey, pflKey, liqTokKey, mintKey, vaultKey, tokProgKey].Nodup
  owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid
  size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
    f.data.size = portfolioLayout.totalSize.toNat
  magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
    (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO
  linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey
  vault : (Dex.readBytes d.data).quoteMint = mintKey ∧ (Dex.readBytes d.data).vaultPda = vaultKey ∧
    tokProgKey = ⟨SPL_TOK_W0, SPL_TOK_W1, SPL_TOK_W2, SPL_TOK_W3⟩
  mintOwner : mint.owner = tokProgKey
  vaultOwner : v.owner = tokProgKey
  i : UInt64
  idx : i.toNat < 8
  first : ∀ j < i.toNat, let l := portfolioLayout.readSlotBytes f.data j
    l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId
  target : let l := portfolioLayout.readSlotBytes f.data i.toNat
    l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey
  data : Mode0Data (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
    (portfolioLayout.readSlotBytes f.data i.toNat) c.slot
  other : ∀ j < 8, j ≠ i.toNat → let l := portfolioLayout.readSlotBytes f.data j
    l.active = 0 ∨ l.side = SIDE_FLAT
/-- Market, header and leg footprints lie in the two changed data slots `[1, 2]`. -/
theorem mode0_wall_slots12 {c metas sg ix pid} (b : TxSlotBundle c metas sg ix pid 7)
    (nd : ∀ j, b.nonDup j = true) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (ms : Market.size.toNat ≤ (b.acct 1).data.size)
    (fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size) {idx : UInt64} (hi : idx.toNat < 8)
    {x : Ptr} (hx : inSpan (b.dataPtr 1) Market.size x ∨ inSpan (b.dataPtr 2) PortfolioHeader.size x ∨
      inSpan (legPtrAt (b.dataPtr 2) idx) Leg.size x) :
    b.inDirtyDataSlots [1, 2] x := by
  change dirtyData b [1, 2] x
  rcases hx with hm | hp | hl
  · exact in_dirtyData_base (i := 1) (by decide) (nd 1) (Nat.le_trans ms (Nat.le_add_right ..)) hm
  · exact in_dirtyData_base (i := 2) (by decide) (nd 2)
      (Nat.le_trans (by decide) (Nat.le_trans fs (Nat.le_add_right ..))) hp
  · apply in_dirtyData_base (i := 2) (by decide) (nd 2) (Nat.le_trans fs (Nat.le_add_right ..))
    change (legPtrAt (b.dataPtr 2) idx).toNat ≤ x.toNat ∧
      x.toNat < (legPtrAt (b.dataPtr 2) idx).toNat + 104 at hl
    rw [legPtrAt_toNat pf hi] at hl
    change (b.dataPtr 2).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 2).toNat + 976
    omega
theorem liquidate_mode0_chain_constructive (c : Chain)
    (pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey : Pubkey)
    (h : Mode0ChainConditions c pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey) :
    ∃ t, Core.dispatch ACC_MEM_LO
        (serializeTx c (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey [])
          [] liqMode0Ix pid) = .ok () t ∧
      Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO
        (serializeTx c (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey [])
          [] liqMode0Ix pid) = .ok () t ∧
      Mode0ChainPost c dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey [] h.d h.m h.f h.v h.i.toNat t := by
  let b : TxSlotBundle c (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey [])
      [] liqMode0Ix pid 7 := mkCanonBundle (k := 7) h.bounds
        (by simp only [liqMetas_length, List.length_nil, Nat.add_zero, Nat.le_refl])
  have keys : ((liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []).map
      TxAccMeta.key).Nodup := h.keys
  have nd (j : Fin 7) : b.nonDup j = true := by
    simp only [b, mkCanonBundle, Bool.not_eq_true']
    exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup c _ [] keys j.val j.isLt
  have ad := slot_acct b (i := 0) h.hd
  have am := slot_acct b (i := 1) h.hm
  have af := slot_acct b (i := 2) h.hf
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := by simp only [ad, h.size.1, Nat.le_refl]
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := by simp only [am, h.size.2.1, Nat.le_refl]
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by simp only [af, h.size.2.2, Nat.le_refl]
  have facts (j : Fin 7) := ConstructiveChainAuto.slotFacts b j.isLt (nd j)
  have key (j : Fin 7) : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr j.val)) = b.key j :=
    b.lift_read_keyPtr (i := j) (nd j)
  have pf := mode0_bundle_frame b nd ds ms fs
  have rd := (facts 0).readStruct (svm_codec Dex) ds
  have rm := (facts 1).readStruct (svm_codec Market) ms
  have rh := (facts 2).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)
  rw [ad] at rd
  rw [am] at rm
  rw [af] at rh
  have leg (j : UInt64) (hj : j.toNat < 8) : Leg.read b.sPre (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes h.f.data j.toNat := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, af] using!
      TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout) portfolioLayout.elem b
        (nd 2) fs (by decide) hj
  obtain ⟨clk, clock, clockFrame, spClk⟩ := clock_sample b
  have ctx := (show Ctx b.sPre b.sPre (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) h.i) _ _ _ _ from ⟨rd, rm, rh, leg h.i h.idx, MemStackOr.refl _ _⟩).stackOnly
      (pf.leg h.idx) clockFrame
  have clean := Ctx.mk ctx.rd ctx.rm ctx.rh ctx.rl (MemStackOr.refl clk _)
  have legs (j : UInt64) (hj : j.toNat < 8) : Leg.read clk (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes h.f.data j.toNat :=
    (leg_read_of_frame pf.vp hj clockFrame).trans (leg j hj)
  have wr (j : Fin 7) (hj : j.val ∈ [0, 1, 2, 3, 5]) : metaIsWritable
      (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []) (b.key j) = true := by
    apply ChainLiveness.metaIsWritable_of_getElem _ (Nat.lt_of_lt_of_le j.isLt b.hLen)
    match j with
    | 0 | 1 | 2 | 3 | 5 => rfl
    | 4 | 6 => exact absurd hj (by decide)
  have mkey : readPubkey clk (AccountView.keyPtr (b.slotPtr 1)) = mktKey := by
    have stable := clockFrame.readPubkey_outside (facts 1).keySpan (off := 0) (by decide) (by simp)
    rw [u64_add_0] at stable
    exact stable.trans (key 1)
  let h0 : Mode0Conditions ACC_MEM_LO b.sPre := {
    dex := b.slotPtr 0, mkt := b.slotPtr 1, victim := b.slotPtr 2, liqTok := b.slotPtr 3
    mint := b.slotPtr 4, vault := b.slotPtr 5, tokProg := b.slotPtr 6, ix := ixSlice b, pid := b.progIdPtr
    sIn := clk, D := Dex.readBytes h.d.data, M := Market.readBytes h.m.data
    H := PortfolioHeader.readBytes h.f.data, L := portfolioLayout.readSlotBytes h.f.data h.i.toNat
    i := h.i, slot := c.slot, frame := pf, idx := h.idx, reads := clean
    activeMarket := h.data.activeMarket, activeLeg := h.data.activeLeg, openLeg := h.data.openLeg
    risk := h.data.risk, liveOi := h.data.liveOi, loss := h.data.loss, noPnl := h.data.noPnl
    noCapital := h.data.noCapital, noLock := h.data.noLock, noBuffer := h.data.noBuffer, noFee := h.data.noFee
    fits := h.data.fits, positiveLoss := h.data.positiveLoss, rawFits := h.data.rawFits
    count := h.data.count, mm := h.data.mm, im := h.data.im
    unpack := bind_step (fwd_unpack7 b PErr.aliasedAccounts (by decide) (fun j _ => nd j)).run rfl
    num := congrArg (fun x => SvmStep.ok x b.sPre)
      (by simpa only [TxSlotBundle.specs, txAccSpecs_length, liqMetas_length, List.length_nil,
          Nat.add_zero, show UInt64.ofNat 7 = 7 from rfl]
        using b.validInput.numAccsEq)
    mode := by
      unfold loadOptU8
      exact congrArg (fun x => SvmStep.ok x b.sPre) (readIxByte b 1 (by decide))
    qty := by
      unfold loadOptU64
      exact congrArg (fun x => SvmStep.ok x b.sPre) (readIxWord b 2 (by decide))
    checks := mode0_bundle_checks b nd (fun j hj => wr j (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        omega)) h.hd h.hm h.hf h.owner h.size h.magic
    marketDex := (Market.require_dex_ok_iff ..).mpr
        ⟨(congrArg Market.dex rm).trans (h.linked.1.trans (key 0).symm), rfl⟩
    victimDex := (PortfolioHeader.require_dex_ok_iff ..).mpr
        ⟨(congrArg PortfolioHeader.dex rh).trans (h.linked.2.trans (key 0).symm), rfl⟩
    vaultMint := mode0_bundle_vault b nd rd h.vault.1 h.vault.2.1 h.vault.2.2
      ((slot_acct b (i := 4) h.hmint) ▸ h.mintOwner)
      ((slot_acct b (i := 5) h.hv) ▸ h.vaultOwner)
    distinct := (requireKeyNe_ok_iff ..).mpr
        ⟨fun eq => b.key_ne (by decide : (3 : Fin 7) ≠ 5) (nd 3) (nd 5)
          ((key 3).symm.trans (eq.trans (key 5))), rfl⟩
    statusRead := (fieldRun Market.status rm (action := Market.get_status (b.dataPtr 1))).trans
      (congrArg (fun x => SvmStep.ok x b.sPre) h.data.activeMarket)
    clock := clock
    oracle := by
      unfold checkOracleFresh
      exact bind_step (fieldRun Market.lastOracleSlot clean.rm)
        (bind_step (fieldRun Market.maxStaleness clean.rm) (guard (decide_eq_true h.data.oracle)))
    scan := find_leg_from_slots h.idx legs h.first ⟨h.data.activeLeg, h.target.1⟩
    marketKey := (Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market clean.rl).trans (h.target.2.trans mkey.symm), rfl⟩
    room := ⟨spClk ▸ by decide, spClk ▸ by decide⟩
    other := by
      intro j hj ne
      change (Leg.read clk (legPtrAt (b.dataPtr 2) j)).active = 0 ∨
        (Leg.read clk (legPtrAt (b.dataPtr 2) j)).side = SIDE_FLAT
      rw [legs j hj]
      exact h.other j.toNat hj (fun eq => ne (UInt64.toNat_inj.mp eq))
    supplied := mode0_bundle_supplied b nd pf ds (by rw [am, h.size.2.1]) fs (by simpa only [am] using h.owner.2.1)
        clockFrame h.idx h.target.2 h.magic.2.1 h.data
    parse := parseIxOnly_ok b
    ixLen := by change 1 ≤ (10 : Nat)
                decide
    opcode := by
      simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0,
        show byteArrayRead liqMode0Ix 0 = 12 from rfl] using readIxByte b 0 (by decide) }
  obtain ⟨t, handler, dispatch, post, wall⟩ := liquidate_mode0_constructive_framed h0
  have dexEq : ∀ x : UInt64, (b.dataPtr 0).toNat ≤ x.toNat → x.toNat < (b.dataPtr 0).toNat + 136 →
      clk.mem x = t.mem x :=
    memEq_of_dex_read pf.vd (clean.rd.trans post.1.symm)
  have wall' : MemStackOr clk t (fun x => inSpan (b.dataPtr 1) Market.size x ∨
      inSpan (b.dataPtr 2) PortfolioHeader.size x ∨ inSpan (legPtrAt (b.dataPtr 2) h.i) Leg.size x) := by
    intro x hx
    by_cases hd : inSpan (b.dataPtr 0) Dex.size x
    · exact (dexEq x hd.1 hd.2).symm
    · exact wall x fun hor => hx (hor.elim Or.inl fun hw => Or.inr (hw.elim (fun e => absurd e hd) id))
  have writes : MemStackOr b.sPre t (b.inDirtyDataSlots [1, 2]) := MemStackOr.stack_then clockFrame
    (wall'.weaken fun _ => mode0_wall_slots12 b nd pf ms fs h.idx)
  have read (j : Fin 7) (hj : j.val ∈ [0, 1, 2, 3, 5]) :=
    ConstructiveChainAuto.fwd_commitTx_readback (b := b) (written := [1, 2]) writes ⟨nd j, wr j hj⟩
  have fr (j : Nat) (hj : j < 8) : portfolioLayout.readSlotBytes
      ((commitTx c (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []) [] t).acctOrEmpty
        (b.key 2)).data j = Leg.read t (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat] using!
      (TypedArrayAuto.StructArrayLens.slotReadback_codec (L := legLayout) portfolioLayout.elem
        (read 2 (by decide)) fs (by decide) hj).symm
  have targetSlot := fr h.i.toNat h.idx
  rw [UInt64.ofNat_toNat] at targetSlot
  have untouched (key : Pubkey) (hm : key ≠ mktKey) (hf : key ≠ pflKey) :
      (commitTx c (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []) [] t).accts key =
        c.accts key := by
    apply b.commitTx_untouched_of_memStackOr rfl
      (writes.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
    · intro j _ eq mem
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
      rcases mem with e | e
      · exact hm (by simpa only [show j = 1 from Fin.ext e] using! eq.symm)
      · exact hf (by simpa only [show j = 2 from Fin.ext e] using! eq.symm)
    · intro absent
      by_cases hd : key = dexKey
      · exact (Option.some_ne_none h.d (h.hd.symm.trans ((congrArg c.accts hd.symm).trans absent))).elim
      · have nq : liqTokKey ≠ key := fun e =>
          Option.some_ne_none h.q (h.hq.symm.trans ((congrArg c.accts e).trans absent))
        have nv : vaultKey ≠ key := fun e =>
          Option.some_ne_none h.v (h.hv.symm.trans ((congrArg c.accts e).trans absent))
        simp [liqMetas, metaIsWritable, beq_false_of_ne (Ne.symm hd), beq_false_of_ne hm.symm,
          beq_false_of_ne hf.symm, beq_false_of_ne nq, beq_false_of_ne nv]
  have dexKept : (commitTx c (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []) [] t).accts
      dexKey = some h.d :=
    (untouched dexKey (b.key_ne (by decide : (0 : Fin 7) ≠ 1) (nd 0) (nd 1))
      (b.key_ne (by decide : (0 : Fin 7) ≠ 2) (nd 0) (nd 2))).trans h.hd
  refine ⟨t, dispatch, handler, ?_⟩
  refine ⟨⟨h.d, _, _, h.v, dexKept, (read 1 (by decide)).lookup,
    (read 2 (by decide)).lookup, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, untouched⟩
  · exact (untouched vaultKey (b.key_ne (by decide : (5 : Fin 7) ≠ 1) (nd 5) (nd 1))
      (b.key_ne (by decide : (5 : Fin 7) ≠ 2) (nd 5) (nd 2))).trans h.hv
  · exact ((read 1 (by decide)).readStruct (svm_codec Market) ms).trans post.2.1
  · exact congrArg PortfolioHeader.capital
      (((read 2 (by decide)).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)).trans post.2.2.1)
  · exact congrArg PortfolioHeader.totalMm
      (((read 2 (by decide)).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)).trans post.2.2.1)
  · exact congrArg PortfolioHeader.totalIm
      (((read 2 (by decide)).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)).trans post.2.2.1)
  · exact targetSlot.trans post.2.2.2.1
  · rw [targetSlot]
    exact post.2.2.2.2.2.2.1
  · intro j hj ne
    refine (fr j hj).trans ((post.2.2.2.2.2.2.2.2 (UInt64.ofNat j)
      (by simpa only [legLayout.ofNat_toNat_of_lt hj] using hj)
      (fun eq => ne ((legLayout.ofNat_toNat_of_lt hj).symm.trans (congrArg UInt64.toNat eq)))).trans ?_)
    simpa only [legLayout.ofNat_toNat_of_lt hj] using! legs (UInt64.ofNat j)
      (by simpa only [legLayout.ofNat_toNat_of_lt hj] using hj)
/-- Unsigned cleanup of either a zero-OI dead leg or a bankrupt single live leg. -/
theorem bankrupt_single_leg_or_dead_chain_liquidation (c : Chain)
    (pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey : Pubkey)
    (conditions : Nonempty (DeadConditions c pid dexKey mktKey pflKey) ∨
      Nonempty (Mode0ChainConditions c pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey)) :
    ∃ metas ix t, Core.dispatch ACC_MEM_LO (serializeTx c metas [] ix pid) = .ok () t ∧
      ((∃ h : DeadConditions c pid dexKey mktKey pflKey,
        metas = op17Metas dexKey mktKey pflKey ∧ ix = clearDeadIx ∧ DeadPost h t) ∨
      (∃ h : Mode0ChainConditions c pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey,
        metas = liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey [] ∧ ix = liqMode0Ix ∧
        Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO (serializeTx c metas [] ix pid) = .ok () t ∧
        Mode0ChainPost c dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []
          h.d h.m h.f h.v h.i.toNat t)) := by
  rcases conditions with dead | live
  · obtain ⟨h⟩ := dead
    obtain ⟨t, run, post⟩ := op13_clearDeadLeg_constructive c pid dexKey mktKey pflKey h.d h.m h.f
      h.bounds h.distinct h.hd h.hm h.hf h.owner h.size h.magic h.linked h.live h.idx h.idxLt h.first
      h.target h.settled h.zeroOi h.rawFits h.legsLeft h.mmFits h.imFits h.lockFits h.capFits
    exact ⟨_, _, t, run, Or.inl ⟨h, rfl, rfl, post⟩⟩
  · obtain ⟨h⟩ := live
    obtain ⟨t, run, handler, post⟩ := liquidate_mode0_chain_constructive c pid dexKey mktKey pflKey
      liqTokKey mintKey vaultKey tokProgKey h
    exact ⟨_, _, t, run, Or.inr ⟨h, rfl, rfl, handler, post⟩⟩
end Percolator.Verify.TypedLiqChainCommit
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqChainCommit."
