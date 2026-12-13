import Percolator.Verify.TypedFrozenAndGenesis
import Percolator.Verify.TypedCoreExactRules
import Percolator.Verify.TypedCoreLiveOpsDischarge
import Percolator.Verify.TypedOracleIdK
import Percolator.Verify.TypedOracleTradeIdK
import Percolator.Verify.TypedLiqMarginTrigger

/-!
Dispatcher-level oracle-field frame for Issue #139:
only op 2 (`createMarket`) and op 3 (`updateOracle`) can modify a market's
`markPrice`, `kLong`, `kShort`, or `lastOracleSlot`, and op 3 requires `oracleAuth`
signature plus strict slot progression (`lastOracleSlot < c.slot`).
-/

namespace Percolator.Verify.TypedOracleFieldFrame

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedCoreLiveOpsDischarge Percolator.Verify.TypedLiqMode1
open Percolator.Verify.TypedOracleIdK Percolator.Verify.TypedOracleTradeIdK
open Percolator.Verify.TypedToken2022Vault Percolator.Verify.TypedVaultSpecs
open Percolator.Verify.TypedVaultWire
open Percolator.Verify.TypedTradeWire1

def Frozen (w : TypedWorld) (c c' : Chain) : Prop :=
  ∀ k a b, c.accts k = some a → IsMktAcct w.progId a →
    (mktOf a).dex = w.dexKey → c'.accts k = some b → IsMktAcct w.progId b →
    MarketOracleFieldsEq (mktOf a) (mktOf b)

def Keeps (w : TypedWorld) (o : LiveOp) : Prop :=
  ∀ c c', w.Inv c → TypedChainStep w (.live o) c c' → Frozen w c c'

structure UpdateOK (c : Chain) (sg : List Pubkey) (key : Pubkey) (a : ChainAcct) : Prop where
  old : c.accts key = some a
  auth : (mktOf a).oracleAuth ∈ sg
  later : (mktOf a).lastOracleSlot < c.slot

theorem mktEq_refl (M : Market) : MarketOracleFieldsEq M M := ⟨rfl, rfl, rfl, rfl⟩

theorem mktEq_of_data_eq {a b : ChainAcct} (h : b.data = a.data) :
    MarketOracleFieldsEq (mktOf a) (mktOf b) := by
  unfold mktOf
  rw [h]
  exact mktEq_refl _

theorem not_mkt_of_pflSize {p : Pubkey} {a : ChainAcct}
    (hsz : a.data.size = PflOff.size.toNat) (hm : IsMktAcct p a) : False := by
  have h1 := hm.2.1
  rw [hsz] at h1
  exact absurd h1 (by decide)

theorem keep_of_simple {o : LiveOp}
    (scope : o ∈ [.createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher])
    (hDef : ∀ (w : TypedWorld) (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (sPost : SvmState),
      AgaveTxBounds c metas signers ix → w.Inv c →
      o.handler ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () sPost →
      Frozen w c (commitTx c metas signers sPost)) (w : TypedWorld) : Keeps w o := by
  intro c c' hInv hStep
  cases hStep with
  | live _ _ metas signers ix hCpi sPost hB _ _ _ hRun _ =>
    obtain ⟨t, hD, hEq⟩ := TypedSimpleWire.simple_default_run scope hRun
    rw [← hEq]
    exact hDef w c metas signers ix t hB hInv hD

theorem routeOK {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {hc : VerifyCpiHandler} {t : SvmState}
    (b : AgaveTxBounds c ms sg ix)
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hc) = .ok () t) :
    ∃ o : LiveOp, byteArrayRead ix 0 = o.code ∧
      o.handler ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hc) = .ok () t := by
  obtain ⟨op, _, _, slice, _, _, hParse, hLen, hCode, hH⟩ := dispatch_ok_exists_op run
  have valid := serializeTxWithCpi_valid_input_of_bounds c ms sg ix pid hc b
  have hSlice : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, UInt64.ofNat ix.size⟩ :=
    congrArg (fun t => t.2.2.1) (SvmStep.ok.inj (hParse.symm.trans valid.parseIxOnly_valid)).1
  subst slice
  have hFit : 0 < ix.size := Nat.lt_of_lt_of_le hLen (Nat.mod_le ..)
  have hByte := ChainLiveness.serializeTx_ix_readU8 c ms sg ix pid b 0 hFit
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hByte
  exact ⟨op, hByte.symm.trans hCode, hH⟩

theorem update {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {hc : VerifyCpiHandler} {t : SvmState}
    (b : AgaveTxBounds c ms sg ix)
    (run : SimpleOps.handleUpdateOracle ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hc) = .ok () t) :
    ∃ (u : Lifecycle.UpdateOracleAccs.Bundle c ms sg ix pid) (a : ChainAcct),
      UpdateOK c sg u.mktKey a := by
  obtain ⟨t, defaultRun, -⟩ :=
    TypedSimpleWire.simple_default_run (o := .updateOracle) (by simp) run
  obtain ⟨b, a, old, auth, mem, act, later, -⟩ :=
    (TypedSimpleSpecs.oracle_effect b defaultRun).1
  have auth' : (mktOf a).oracleAuth ∈ sg := by
    have : (mktOf a).oracleAuth = b.oracleAuthKey := auth
    rw [this]
    exact mem
  exact ⟨b, a, old, auth', later⟩

theorem keep_of_postGen {α : Type} {codec : TypedStructCodec α}
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    {b : TxSlotBundle c metas signers ix w.progId 7}
    {stSz : UInt64} {stMagic : UInt32} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {au : α → α}
    (_pre : PreGen codec b stSz stMagic)
    (post : PostGen codec b src dst mint amount du au hCpi sPost)
    (h1 : ∀ a b', c.accts (b.key 1) = some a → IsMktAcct w.progId a →
      (mktOf a).dex = w.dexKey → (commitTx c metas signers sPost).accts (b.key 1) = some b' →
      IsMktAcct w.progId b' → MarketOracleFieldsEq (mktOf a) (mktOf b')) :
    Frozen w c (commitTx c metas signers sPost) := by
  intro k a b' ha hma hdex hb hmb
  by_cases h0 : k = b.key 0
  · subst h0
    obtain ⟨d', hd', -, hsz, -⟩ := post.dexCommit
    cases hb.symm.trans hd'
    have hsz1 := hmb.2.1
    rw [hsz, _pre.dexSize] at hsz1
    exact absurd hsz1 (by decide)
  by_cases h1k : k = b.key 1
  · subst h1k
    exact h1 a b' ha hma hdex hb hmb
  rcases post.tokProg with hTok1 | hTok22
  · let spl := post.spl hTok1
    have hns : k ≠ b.key src := by
      intro eq
      subst eq
      have hacc : b.acct src = a := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
      have hsz := hma.2.1
      rw [← hacc, spl.srcSize] at hsz
      exact absurd hsz (by decide)
    have hnd : k ≠ b.key dst := by
      intro eq
      subst eq
      have hacc : b.acct dst = a := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
      have hsz := hma.2.1
      rw [← hacc, spl.dstSize] at hsz
      exact absurd hsz (by decide)
    obtain ⟨a', ha', -, hdata⟩ := post.others k a h0 h1k hns hnd ha
    cases hb.symm.trans ha'
    exact mktEq_of_data_eq hdata
  · by_cases hs : k = b.key src
    · subst hs
      have hne : (b.acct src).owner ≠ splToken2022ProgId := by
        have hacc : b.acct src = a := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
        rw [hacc, hma.1]
        exact w.hProgNe2022
      obtain ⟨a', ha', -, hdata⟩ := (post.tok22Keep hTok22 src (Or.inl rfl) hne).1 a ha
      cases hb.symm.trans ha'
      exact mktEq_of_data_eq hdata
    by_cases hd' : k = b.key dst
    · subst hd'
      have hne : (b.acct dst).owner ≠ splToken2022ProgId := by
        have hacc : b.acct dst = a := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
        rw [hacc, hma.1]
        exact w.hProgNe2022
      obtain ⟨a', ha', -, hdata⟩ := (post.tok22Keep hTok22 dst (Or.inr rfl) hne).1 a ha
      cases hb.symm.trans ha'
      exact mktEq_of_data_eq hdata
    obtain ⟨a', ha', -, hdata⟩ := post.others k a h0 h1k hs hd' ha
    cases hb.symm.trans ha'
    exact mktEq_of_data_eq hdata

theorem keep_of_mktPost
    {codec : TypedStructCodec Market}
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    {b : TxSlotBundle c metas signers ix w.progId 7}
    {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {mu : Market → Market}
    (pre : PreGen codec b Market.size MAGIC_MARKET)
    (post : PostGen codec b src dst mint amount du mu hCpi sPost)
    (hmu : ∀ M, MarketOracleFieldsEq M (mu M))
    (hCodec : codec.readBytes = Market.readBytes) :
    Frozen w c (commitTx c metas signers sPost) := by
  apply keep_of_postGen pre post
  intro a b' ha _ _ hb _
  obtain ⟨a', ha', -, -, hread⟩ := post.stateCommit
  cases hb.symm.trans ha'
  have hacc : b.acct 1 = a := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
  have hread' : mktOf b' = mu (mktOf a) := by
    rw [hCodec] at hread
    simpa only [mktOf, hacc] using hread
  rw [hread']
  exact hmu (mktOf a)

theorem keep_startWindDown (w : TypedWorld) : Keeps w .startWindDown := by
  apply keep_of_simple (by decide) fun w c metas signers ix sPost hB _ hRun => by
    obtain ⟨b, -, -, ⟨aPost, haPost, _, _, hR⟩, hUnt⟩ := (TypedSimpleSpecs.startWindDown_effect hB hRun).1
    intro k a b' ha hma _ hb _
    by_cases hk : k = b.mktKey
    · subst hk
      have ha2 : a = b.mktAcct := (Option.some.injEq ..).mp (ha.symm.trans b.mkt_some)
      have hb2 : b' = aPost := (Option.some.injEq ..).mp (hb.symm.trans haPost)
      rw [ha2, hb2]
      show MarketOracleFieldsEq (Market.readBytes b.mktAcct.data) (Market.readBytes aPost.data)
      rw [hR]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · have hEq := hUnt k hk (fun hc => by
        rw [hc] at ha
        cases ha)
      have hb3 : b' = a := (Option.some.injEq ..).mp (hb.symm.trans (hEq.trans ha))
      subst hb3
      exact mktEq_refl _

theorem keep_initPortfolio (w : TypedWorld) : Keeps w .initPortfolio := by
  apply keep_of_simple (by decide) fun w c metas signers ix sPost hB _ hRun => by
    obtain ⟨b, -, ⟨aPost, haPost, _, hSz, _, _⟩, hUnt⟩ := (TypedSimpleSpecs.initPortfolio_effect hB hRun).1
    intro k a b' ha hma _ hb hmb
    by_cases hk : k = b.pflKey
    · subst hk
      have hb2 : b' = aPost := (Option.some.injEq ..).mp (hb.symm.trans haPost)
      subst hb2
      exact absurd hmb (not_mkt_of_pflSize (hSz.trans (congrArg UInt64.toNat portfolioLayout_totalSize)))
    · have hEq := hUnt k hk (fun hc => by
        rw [hc] at ha
        cases ha)
      have hb3 : b' = a := (Option.some.injEq ..).mp (hb.symm.trans (hEq.trans ha))
      subst hb3
      exact mktEq_refl _

theorem keep_setPortfolioMatcher (w : TypedWorld) : Keeps w .setPortfolioMatcher := by
  apply keep_of_simple (by decide) fun w c metas signers ix sPost hB _ hRun => by
    obtain ⟨b, _, _, _, _, aPost, haPost, _, hSz, _, _, hUnt⟩ :=
      (TypedSimpleSpecs.setPortfolioMatcher_effect hB hRun).1
    intro k a b' ha hma _ hb hmb
    by_cases hk : k = b.pflKey
    · subst hk
      have hb2 : b' = aPost := (Option.some.injEq ..).mp (hb.symm.trans haPost)
      subst hb2
      exact absurd hmb (not_mkt_of_pflSize (hSz.trans (congrArg UInt64.toNat portfolioLayout_totalSize)))
    · have hEq := hUnt k hk (fun hc => by
        rw [hc] at ha
        cases ha)
      have hb3 : b' = a := (Option.some.injEq ..).mp (hb.symm.trans (hEq.trans ha))
      subst hb3
      exact mktEq_refl _

theorem keep_depositCollateral (w : TypedWorld) : Keeps w .depositCollateral := by
  intro c c' _ hStep
  cases hStep with
  | live _ _ metas signers ix hCpi sPost hB hPol _ _ hRun _ =>
    obtain ⟨b, -, -, -, -, Pre, ⟨Post, _⟩, _, _⟩ :=
      handleDepositCollateral_complete hB hPol w.hProgNe2022 hRun
    apply keep_of_postGen Pre Post
    intro a b' _ _ _ hb hmb
    obtain ⟨a', lookup, _, size, _⟩ := Post.stateCommit
    have hEq : a' = b' := Option.some.inj (lookup.symm.trans hb)
    subst hEq
    exact absurd hmb (not_mkt (size.trans Pre.stSize))

theorem keep_withdrawCollateral (w : TypedWorld) : Keeps w .withdrawCollateral := by
  intro c c' _ hStep
  cases hStep with
  | live _ _ metas signers ix hCpi sPost hB hPol _ _ hRun _ =>
    obtain ⟨b, -, -, -, -, -, Pre, ⟨Post, _⟩, _, _⟩ :=
      handleWithdrawCollateral_complete hB hPol w.hProgNe2022 hRun
    apply keep_of_postGen Pre Post
    intro a b' _ _ _ hb hmb
    obtain ⟨a', lookup, _, size, _⟩ := Post.stateCommit
    have hEq : a' = b' := Option.some.inj (lookup.symm.trans hb)
    subst hEq
    exact absurd hmb (not_mkt (size.trans Pre.stSize))

theorem keep_depositInsurance (w : TypedWorld) : Keeps w .depositInsurance := by
  intro c c' _ hStep
  cases hStep with
  | live _ _ metas signers ix hCpi sPost hB hPol _ _ hRun _ =>
    obtain ⟨b, _, _, _, _, _, Pre, Post, _⟩ :=
      handleDepositInsurance_gen_noWrap hB hPol w.hProgNe2022 hRun
    exact keep_of_mktPost Pre Post (fun _ => ⟨rfl, rfl, rfl, rfl⟩) rfl

theorem keep_withdrawInsurance (w : TypedWorld) : Keeps w .withdrawInsurance := by
  intro c c' _ hStep
  cases hStep with
  | live _ _ metas signers ix hCpi sPost hB hPol _ _ hRun _ =>
    obtain ⟨b, -, -, -, -, -, -, -, -, Pre, Post⟩ :=
      handleWithdrawInsurance_gen hB hPol w.hProgNe2022 hRun
    exact keep_of_mktPost Pre Post (fun _ => ⟨rfl, rfl, rfl, rfl⟩) rfl

theorem keep_depositBuffer (w : TypedWorld) : Keeps w .depositBuffer := by
  intro c c' _ hStep
  cases hStep with
  | live _ _ metas signers ix hCpi sPost hB hPol _ _ hRun _ =>
    obtain ⟨b, -, -, -, -, -, Pre, Post⟩ :=
      handleDepositBuffer_gen hB hPol w.hProgNe2022 hRun
    exact keep_of_mktPost Pre Post (fun _ => ⟨rfl, rfl, rfl, rfl⟩) rfl

theorem keep_withdrawBuffer (w : TypedWorld) : Keeps w .withdrawBuffer := by
  intro c c' _ hStep
  cases hStep with
  | live _ _ metas signers ix hCpi sPost hB hPol _ _ hRun _ =>
    obtain ⟨b, _, _, _, _, _, _, _, _, Pre, Post⟩ :=
      handleWithdrawBuffer_gen hB hPol w.hProgNe2022 hRun
    exact keep_of_mktPost Pre Post (fun _ => ⟨rfl, rfl, rfl, rfl⟩) rfl

theorem keep_claimReward (w : TypedWorld) : Keeps w .claimReward := by
  intro c c' _ hStep
  cases hStep with
  | live _ _ metas signers ix hCpi sPost hB hPol _ _ hRun _ =>
    obtain ⟨b, -, -, -, -, -, -, -, -, Pre, ⟨Post, _⟩⟩ :=
      handleClaimReward_complete hB hPol w.hProgNe2022 hRun
    exact keep_of_mktPost Pre Post (fun _ => ⟨rfl, rfl, rfl, rfl⟩) rfl

theorem keep_closeAccount (w : TypedWorld) : Keeps w .closeAccount := by
  intro c c' _ hStep
  intro k a m2 ha _ _ hb hmb
  cases hStep with
  | live _ _ metas signers ix _ sPost bounds _ _ _ run _ =>
    obtain ⟨t, defaultRun, committed⟩ :=
      TypedSimpleWire.simple_default_run (o := .closeAccount) (by simp) run
    obtain ⟨b, -, ne, -, hWrt, wj, hOwnPre, closeSize, size, hSzVal, -, hRun⟩ :=
      TypedSimpleSpecs.closeAccount_effect bounds defaultRun
    have fit4 : 4 ≤ closeSize.toNat := size.elim (· ▸ by decide) (· ▸ by decide)
    have ni : b.tx.nonDup 0 = true := b.acc_nonDup
    have nj := b.dest_canon_nonDup
    have info := AgaveAuto.readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := [])
      (s := b.tx.sPre) (MemStackOr.refl _ _) ni
    change (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat = _ at info
    rw [hSzVal] at info
    have hs : (b.tx.acct 0).data.size = closeSize.toNat := info.symm
    have hold : c.accts b.accKey = some (b.tx.acct 0) :=
      TypedVaultSpecs.present_of_data_size_pos (show 0 < (b.tx.acct 0).data.size by omega)
    have distinct : (0 : Fin 3) ≠ b.destCanon :=
      fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)
    obtain ⟨_, mid, hFr0, hLam, magic⟩ := TypedSimpleSpecs.closeTail b.tx ni nj distinct hWrt wj hSzVal
      (Nat.le_of_eq hs.symm) fit4 b.dest_canon_key hRun
    have h4 : 4 ≤ (b.tx.acct 0).data.size := hs ▸ fit4
    have slot := b.tx.slot_info ni
    have keep {x} (hx : inSlotHeaderOrData (b.tx.slotPtr 0) (b.tx.acct 0).data.size x) :
        t.mem x = mid.mem x := by
      have lo := inSlotHeaderOrData_ge_accLo slot.1 slot.2.1 hx
      have sep {j : Fin 3} (hj : b.tx.nonDup j = true) :=
        TypedSimpleWire.lamports_avoid b.tx hj (D := fun _ => False)
          (0 : Fin 3).val (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x hx
      exact hLam x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) lo),
        not_or.mpr ⟨sep nj, sep ni⟩⟩)
    have head := b.tx.hdr_unchanged_of_inDirtyDataSlots hFr0 ni
    have valid := FrameAuto.slot_spanValid (FrameAuto.slot_base_span (b := b.tx) (i := 0) (w := 88)
      (by simp [LeanSVM.Verify.FrameAuto.slotSize, ABI.maxPermittedDataIncrease])) ni
    have hm := (readU32_eq_of_memEqRange (a := b.tx.dataPtr 0) (s1 := t) (s2 := mid)
      (Nat.le_trans (Nat.add_le_add_left fit4 _)
        (Nat.le_of_lt (b.tx.slot_dataSpanValid_of_eq ni hSzVal).2))
      (fun x hx => keep (.inr (.inr ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left h4 _)⟩)))).trans magic
    obtain ⟨aPost, haPost, hPostOwn, hPostSz, -, -, -, hPostU32, -⟩ := b.tx.commitTx_dirty_readback _
      (i := 0) ni hold hWrt (fun x hx => (keep (.inl hx)).trans
        ((head.subspan valid (off := 40) (subSz := 32) (by decide) x hx).symm))
        fun x hx => (keep (.inr (.inl hx))).trans
          ((head.subspan valid (off := 80) (subSz := 8) (by decide) x hx).symm)
    have hRet : IsRetiredAcct w.progId aPost := ⟨hPostOwn.trans hOwnPre, hPostSz ▸ h4, by
      rw [hPostU32 0 h4, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
      exact hm⟩
    have different : k ≠ b.accKey := by
      intro same
      rw [committed] at haPost
      change (commitTx c metas signers sPost).accts b.accKey = some aPost at haPost
      have eq : aPost = m2 := Option.some.inj (haPost.symm.trans (same ▸ hb))
      have magic : (mktOf m2).magic = MAGIC_CLOSED := by
        have h1 : Percolator.Verify.TypedInsuranceSpecs.acctMagic m2 = MAGIC_CLOSED :=
          eq ▸ hRet.2.2
        exact h1
      exact (by decide : MAGIC_MARKET ≠ MAGIC_CLOSED) (hmb.2.2.symm.trans magic)
    have avoid := (LeanSVM.Verify.AgaveAuto.SlotsAvoid.of_dirtyDataSlots
      (b := b.tx) (dirty := (· = b.accKey)) (slots := [0]) fun _ h =>
        congrArg b.tx.key (Fin.ext (List.mem_singleton.mp h))).union
          ((TypedSimpleWire.lamports_avoid b.tx b.dest_canon_nonDup).union
            (TypedSimpleWire.lamports_avoid b.tx b.acc_nonDup))
    have accounts := LeanSVM.Verify.AgaveAuto.accountFrame_of_avoid bounds rfl
      (hFr0.trans_union hLam) avoid
    obtain ⟨a', lookup, -, data, -⟩ := accounts.present k a different ha
    rw [committed] at lookup
    have equal : m2 = a' := Option.some.inj (hb.symm.trans lookup)
    exact mktEq_of_data_eq (by rw [equal, data])

open TxCommitAuto in
theorem keep_resolveMarket (w : TypedWorld) : Keeps w .resolveMarket := by
  apply keep_of_simple (by decide) fun w c metas signers ix sPost hB _ hRun => by
    obtain ⟨b, d, m, mid, hd, hm, hDl, hMkt, _, pf, hFr, _, rf4, run⟩ :=
      (TypedSimpleSpecs.resolveMarket_effect hB hRun).2
    have hSwFr := TypedTradeWire1.sweepResolvedDust_frame pf run
    have hFoot : MemStackOr b.tx.sPre sPost (b.tx.inDirtyDataSlots [0, 1]) := by
      have h1 : MemStackOr b.tx.sPre mid (b.tx.inDirtyDataSlots [0, 1]) :=
        hFr.weaken fun x hx =>
          TypedSimpleWire.in_slot_dirty (i := 1) (b.allNonDup 1) (by decide) hm hMkt.2.1 hx
      have h2 : MemStackOr mid sPost (b.tx.inDirtyDataSlots [0, 1]) :=
        hSwFr.weaken fun x hx => by
          rcases hx with hdx | hmk
          · exact TypedSimpleWire.in_slot_dirty (i := 0) (b.allNonDup 0) (by decide) hd hDl.2.1
              (inFieldSpans_inSpan pf.vd (by decide) hdx)
          · exact TypedSimpleWire.in_slot_dirty (i := 1) (b.allNonDup 1) (by decide) hm hMkt.2.1
              (inFieldSpans_inSpan pf.vm (by decide) hmk)
      exact h1.trans_same h2
    have hEqMid : MarketOracleFieldsEq (mktOf m) (Market.read mid b.mktData) := by
      rw [rf4]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have hSwQ : QOracle b.mktData mid sPost :=
      (IdK.run (sweep_oracle_idk pf) (fun hk => absurd hk (by omega)) run).2
    have hEqPost : MarketOracleFieldsEq (mktOf m) (Market.read sPost b.mktData) :=
      hEqMid.trans (hSwQ.toEq pf.vm)
    let post := commitTx c metas signers sPost
    let wire : ChainWireEnv c w.progId (fun _ _ => .ok () sPost) metas signers ix 2 post :=
      ⟨b.tx, sPost, rfl, rfl⟩
    have effect : CommitEffect wire [0, 1] := ⟨fun x clean => hFoot x clean⟩
    have hMx := commit_mem_to_acct wire effect (b.allNonDup 1) (Or.inl b.mkt_writable)
    have fM : Market.size.toNat ≤ (b.tx.acct 1).data.size := by
      have hacc : b.tx.acct 1 = m := by
        show c.acctOrEmpty b.mktKey = m
        simp [Chain.acctOrEmpty, hm]
      rw [hacc, hMkt.2.1]
      exact Nat.le_refl _
    have hRdM : mktOf (post.acctOrEmpty b.mktKey) = Market.read sPost b.mktData :=
      hMx.struct (svm_codec Market) fM
    intro k a b' ha hma _ hb _
    by_cases hk1 : k = b.mktKey
    · subst hk1
      have haEq : a = m := Option.some.inj (ha.symm.trans hm)
      subst haEq
      have hPost1 : post.acctOrEmpty b.mktKey = b' := by simp [post, Chain.acctOrEmpty, hb]
      rw [← hPost1, hRdM]
      exact hEqPost
    · have hk0 : k ≠ b.dexKey := by
        intro heq
        subst heq
        have haEq : a = d := Option.some.inj (ha.symm.trans hd)
        exact absurd ((haEq ▸ hma.2.1).symm.trans hDl.2.1) (by decide)
      have clean : CleanKey b.tx [0, 1] k := CleanKey.of_key_ne fun i mem eq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with h | h
        · exact hk0 (eq.symm.trans (congrArg b.tx.key (Fin.ext h)))
        · exact hk1 (eq.symm.trans (congrArg b.tx.key (Fin.ext h)))
      have same : post.accts k = c.accts k := by svm_commit_wire with wire
      have hbEq : b' = a := Option.some.inj (hb.symm.trans (same.trans ha))
      subst hbEq
      exact mktEq_refl _

theorem keep_initDex (w : TypedWorld) : Keeps w .initDex := by
  intro c c' _ hStep
  cases hStep with
  | live _ _ metas signers ix hCpi sPost hB hPol h22 _ hRun _ =>
    have hG : hCpi = defaultCpiHandler ∨ (w.progId ≠ splToken2022ProgId ∧
        TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi) :=
      Or.inr ⟨w.hProgNe2022, h22⟩
    obtain ⟨b, -, -, -, old, s4, hd, sd, -, -, -, vaultSize, -, hW4, -, hTail⟩ :=
      TypedSimpleSpecs.initDex_effect hB hPol hG (fun h => TypedSimpleWire.initDex_unpack_default h) hRun
    have nd := b.allNonDup
    have inside : FrameAuto.WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
      FrameAuto.slot_subspan (nd 3) (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
    have hW4' : MemStackOr b.tx.sPre s4 (fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
        b.tx.inDirtySlots [3] x) :=
      hW4.weaken fun _ => Or.imp_right fun hit => ⟨3, by decide, nd 3, TypedSimpleWire.withinSlot_full inside hit⟩
    have hFrame := (hW4'.trans hTail).weaken
      (w2 := fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
        inSpan b.dexData Dex.size x ∨ b.tx.inDirtySlots [3] x)
      fun _ hx => hx.elim (Or.imp_right Or.inr) (Or.inr ∘ Or.inl)
    let dirty : Pubkey → Prop := fun k => k = b.dexKey ∨ k = b.vaultPdaKey
    have avoidDex : AgaveAuto.SlotsAvoid c metas signers dirty (inSpan b.dexData Dex.size) :=
      (AgaveAuto.SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0])
        (fun i hi => Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))))).mono
        fun _ hx => TypedSimpleWire.in_slot_dirty (i := 0) (nd 0) (List.mem_singleton_self 0) hd sd hx
    have avoidVault : AgaveAuto.SlotsAvoid c metas signers dirty (b.tx.inDirtySlots [3]) :=
      AgaveAuto.SlotsAvoid.of_dirtySlots (b := b.tx) fun i hi =>
        Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))
    have avoidLam : AgaveAuto.SlotsAvoid c metas signers dirty
        (inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8) :=
      TypedSimpleWire.lamports_avoid b.tx (nd 1)
    have avoid := avoidLam.union (avoidDex.union avoidVault)
    have accounts := AgaveAuto.accountFrame_of_avoid hB rfl
      (by
        intro x hx
        exact (hFrame x hx).trans (congrFun (serializeTxWithCpi_mem c metas signers ix w.progId hCpi) x))
      avoid
    intro k a b' ha hma _ hb _
    have hnotDirty : ¬ dirty k := by
      intro hdk
      rcases hdk with rfl | rfl
      · have haEq : a = old := Option.some.inj (ha.symm.trans hd)
        exact absurd ((haEq ▸ hma.2.1).symm.trans sd) (by decide)
      · have hacc : b.tx.acct 3 = a := by
          show c.acctOrEmpty b.vaultPdaKey = a
          simp [Chain.acctOrEmpty, ha]
        exact absurd ((hacc ▸ hma.2.1).symm.trans vaultSize) (by decide)
    obtain ⟨a', lookup, -, data, -⟩ := accounts.present k a hnotDirty ha
    have eq : b' = a' := Option.some.inj (hb.symm.trans lookup)
    exact mktEq_of_data_eq (by rw [eq, data])

local macro "sfOF" : tactic => `(tactic| (
  unfold SfO NonOracleOff
  first
  | exact Or.inl ⟨rfl, by decide⟩
  | exact Or.inr (Or.inl ⟨rfl, by decide⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))
  | exact Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩))))

set_option hygiene false in
local macro "ikOFs" : tactic => `(tactic| first
  | with_reducible exact IdK.store64_O f c (by sfOF)
  | with_reducible exact IdK.add64_O f c (by sfOF)
  | with_reducible exact IdK.sub64_O f c (by sfOF)
  | with_reducible exact IdK.store8_O f c (by sfOF)
  | with_reducible exact IdK.mulDiv c _ _ _
  | ik_step c)

private theorem claimResolved_body_qoracle {d m p idx : Ptr} (pf : PFrame d m p) (hi : idx.toNat < 8)
    {s post : SvmState} (room : StackRoom s 40)
    (hRun : (do
      let pp ← Leg.get_posPnl (legPtrAt p idx)
      let num ← Market.get_resolvedNum m
      let den ← Market.get_resolvedDen m
      let pay ← if den == 0 || pp == 0 then pure 0 else LeanSVM.Math.mulDiv64 pp num den
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pp > 0 then
        let _ ← Market.sub_totalPosPnl m pp
      Leg.set_posPnl (legPtrAt p idx) 0
      freeLegIfEmpty p idx
      sweepResolvedDust d m) s = .ok () post) :
    MarketOracleFieldsEq (Market.read s m) (Market.read post m) := by
  have f := pf.leg hi
  have c := clOracle f.vm
  have hId : IdK (QOracle m) 40 (do
      let pp ← Leg.get_posPnl (legPtrAt p idx)
      let num ← Market.get_resolvedNum m
      let den ← Market.get_resolvedDen m
      let pay ← if den == 0 || pp == 0 then pure 0 else LeanSVM.Math.mulDiv64 pp num den
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pp > 0 then
        let _ ← Market.sub_totalPosPnl m pp
      Leg.set_posPnl (legPtrAt p idx) 0
      freeLegIfEmpty p idx
      sweepResolvedDust d m) := by
    apply IdK.mono
    · unfold Leg.get_posPnl Market.get_resolvedNum Market.get_resolvedDen
        Market.sub_realizedPool Dex.sub_totalResidual PortfolioHeader.add_capital
        Dex.add_totalCapital Market.sub_totalPosPnl Leg.set_posPnl
      repeat (first
        | with_reducible exact freeLegIfEmpty_oracle_idk pf hi
        | with_reducible exact sweep_oracle_idk pf
        | ikOFs
        | dsimp only)
    · omega
  exact (IdK.run hId (fun _ => room) hRun).2.toEq pf.vm

theorem keep_claimResolved (w : TypedWorld) : Keeps w .claimResolved := by
  intro c c' _ hStep
  cases hStep with
  | live _ _ metas sg ix hCpi sPost hB _ _ _ hRun _ =>
    obtain ⟨u, cert⟩ := TypedTradeWire1.handleClaimResolved_cert w hB hRun
    obtain ⟨u2, idx, -, hi, -, hBody⟩ := TypedCoreLiveOpsDischarge.claimResolved_prefix hB hRun
    have hRoom := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi
      (k := 40) (by omega)
    have hEq := claimResolved_body_qoracle u2.pf hi hRoom hBody
    have hFoot : MemStackOr (serializeTxWithCpi c metas sg ix w.progId hCpi) sPost
        (TypedKernelInvPfl.PflFoot (u2.b.dataPtr 0) (u2.b.dataPtr 1) (u2.b.dataPtr 2)) := by
      have hsame0 : u.b.dataPtr 0 = u2.b.dataPtr 0 := rfl
      have hsame1 : u.b.dataPtr 1 = u2.b.dataPtr 1 := rfl
      have hsame2 : u.b.dataPtr 2 = u2.b.dataPtr 2 := rfl
      have hc1 : MemStackOr (serializeTxWithCpi c metas sg ix w.progId hCpi) sPost
          (TypedKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) := cert.1
      simpa only [hsame0, hsame1, hsame2] using hc1
    exact dmp_frozen_of_oracleEq w u2 hFoot hEq

private theorem o13Rest_qoracle {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot rawB : UInt64) (side : UInt8) (wd : Bool) {s post : SvmState}
    (hSp : StackRoom s 64)
    (h : TypedTradeWire1.o13Rest m p i curSlot rawB side wd s = .ok () post) :
    QOracle m s post := by
  have f := pf.leg hi
  have c := clOracle f.vm
  have hTail : IdK (QOracle m) 44 (do
      Leg.set_side (legPtrAt p i) SIDE_FLAT
      Leg.set_rawBasis (legPtrAt p i) 0
      let _ ← Market.sub_activeLegs m 1
      syncLegMargins m p i curSlot
      freeLegIfEmpty p i) := by
    apply IdK.mono
    · unfold Leg.set_side Leg.set_rawBasis Market.sub_activeLegs
      repeat (first
        | with_reducible exact sync_oracle_idk pf hi curSlot
        | with_reducible exact freeLegIfEmpty_oracle_idk pf hi
        | ikOFs
        | dsimp only)
    · omega
  unfold TypedTradeWire1.o13Rest at h
  rcases TypedTradeWire1.dmp_ifRun h with ⟨hLong, h⟩ | ⟨hLong, h⟩
  · obtain ⟨_, sMid, hClose, hRest⟩ := (bind_ok_iff ..).mp h
    have h1 := IdK.run (close_oracle_idk pf true rawB wd) (fun _ => hSp.mono (by omega)) hClose
    have h2 := IdK.run hTail (fun _ => StackStep.room_after (hSp.mono (by omega)) h1.1) hRest
    exact fun x hx => (h2.2 x hx).trans (h1.2 x hx)
  · obtain ⟨_, sMid, hClose, hRest⟩ := (bind_ok_iff ..).mp h
    have h1 := IdK.run (close_oracle_idk pf false rawB wd) (fun _ => hSp.mono (by omega)) hClose
    have h2 := IdK.run hTail (fun _ => StackStep.room_after (hSp.mono (by omega)) h1.1) hRest
    exact fun x hx => (h2.2 x hx).trans (h1.2 x hx)

private theorem settle_oracle_run {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx curSlot : UInt64} (hi : slotIdx.toNat < 8) (ab : Bool)
    {s t : SvmState} {r : UInt64} (hSp : StackRoom s 128)
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok r t) :
    StackStep s t (40 + 8 + 8) ∧ QOracle m s t :=
  IdK.run (settle_oracle_idk pf hi curSlot ab) (fun _ => hSp.mono (by omega)) h

theorem keep_clearDeadLeg (w : TypedWorld) : Keeps w .clearDeadLeg := by
  intro c c' _ hStep
  cases hStep with
  | live _ _ metas sg ix hCpi sPost hB _ _ _ hRun _ =>
    obtain ⟨u0, -, -, -, -, cert⟩ := TypedTradeWire1.handleClearDeadLeg_core_spec w hB hRun
    unfold LiveOp.handler Core.TradeAndLiqOps.handleClearDeadLeg at hRun
    obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp hRun
    dsimp only at h
    obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := TypedTradeWire1.dmp_prefix hCpi hB hParse hChk hR1 hR2
    have pf := u.pf
    have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi
      (k := 2048) (Nat.le_refl _)
    svm_peel_step h
    obtain ⟨curSlot, sc, hClk, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hClkM, hClkS⟩ := TypedTradeWire1.o13_clock (hSp0.mono (by omega)) hClk
    have hQ1 : QOracle (u.b.dataPtr 1) (u.b.sPreCpi hCpi) sc := QOracle.of_stackOnly pf.vm hClkM
    svm_peel_step h
    obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hsF, _⟩ := findLegLoop_spec (h := hFind)
    subst sF
    svm_peel_step h
    have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
    unfold Leg.require_market at h
    svm_peel_all h
    obtain ⟨_, s2, hSettle, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hSp1 := TypedTradeWire1.o13_room hSp0 hClkS (need := 1960) (by omega)
    have hSet := settle_oracle_run pf hi true (hSp1.mono (by omega)) hSettle
    have hSp2 := TypedTradeWire1.o13_room hSp0 (hClkS.trans hSet.1) (need := 1800) (by omega)
    obtain ⟨s3, hm3, hst3, hRest⟩ := TypedTradeWire1.o13_fresh_branch pf (input := ACC_MEM_LO)
      (mkt := u.b.slotPtr 1) (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr)
      (fData := AccountView.dataPtr (u.b.slotPtr 2)) (curSlot := curSlot) (hSp2.mono (by omega)) h
    have hQ3 : QOracle (u.b.dataPtr 1) s2 s3 := QOracle.of_stackOnly pf.vm hm3
    have hSp3 := TypedTradeWire1.o13_room hSp0 ((hClkS.trans hSet.1).trans hst3) (need := 64) (by omega)
    have hQ4 := o13Rest_qoracle pf hi curSlot _ _ _ hSp3 hRest
    have hFoot : MemStackOr (serializeTxWithCpi c metas sg ix w.progId hCpi) sPost
        (TypedKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) := cert.1
    exact dmp_frozen_of_oracleEq w u hFoot
      (QOracle.toEq pf.vm (fun x hx => (hQ4 x hx).trans ((hQ3 x hx).trans ((hSet.2 x hx).trans (hQ1 x hx)))))

private theorem refreshLeg_bankrupt_qoracle {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx curSlot : UInt64} (hi : slotIdx.toNat < 8)
    {sM sPost : SvmState} (hSp1 : StackRoom sM 64)
    (h : (do
      Leg.set_bankruptMark (legPtrAt p slotIdx) 1
      Leg.set_lastRefreshSlot (legPtrAt p slotIdx) curSlot) sM = .ok () sPost) :
    QOracle m sM sPost := by
  have f := pf.leg hi
  have c := clOracle f.vm
  have hId : IdK (QOracle m) 8 (do
    Leg.set_bankruptMark (legPtrAt p slotIdx) 1
    Leg.set_lastRefreshSlot (legPtrAt p slotIdx) curSlot) := by
    apply IdK.mono
    · unfold Leg.set_bankruptMark Leg.set_lastRefreshSlot
      repeat (first | ikOFs | dsimp only)
    · omega
  exact (IdK.run hId (fun _ => hSp1.mono (by omega)) h).2

theorem keep_refreshLeg (w : TypedWorld) : Keeps w .refreshLeg := by
  intro c c' _ hStep
  cases hStep with
  | live _ _ metas sg ix hCpi sPost hB _ _ _ hRun _ =>
    obtain ⟨u0, cert⟩ := TypedTradeWire1.handleRefreshLeg_cert w hB hRun
    unfold LiveOp.handler Core.TradeAndLiqOps.handleRefreshLeg at hRun
    obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp hRun
    dsimp only at h
    obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := TypedTradeWire1.dmp_prefix hCpi hB hParse hChk hR1 hR2
    have pf := u.pf
    have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix w.progId hCpi
      (k := 2048) (Nat.le_refl _)
    svm_peel_step h
    obtain ⟨curSlot, sc, hClk, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hClkM, hClkS⟩ := TypedTradeWire1.o13_clock (hSp0.mono (by omega)) hClk
    have hQ1 : QOracle (u.b.dataPtr 1) (u.b.sPreCpi hCpi) sc := QOracle.of_stackOnly pf.vm hClkM
    have hSp1 := TypedTradeWire1.o13_room hSp0 hClkS (need := 1960) (by omega)
    svm_peel_all h
    obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hsF, _⟩ := findLegLoop_spec (h := hFind)
    subst sF
    svm_peel_step h
    have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
    unfold Leg.require_market at h
    svm_peel_step h
    have hQRest : QOracle (u.b.dataPtr 1) sc sPost := by
      rcases TypedTradeWire1.dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
      all_goals
        svm_peel_step h
        rcases TypedTradeWire1.dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
        · svm_peel_step h
          rcases TypedTradeWire1.dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
          all_goals
            svm_peel_step h
            obtain ⟨_, sM, hk, h⟩ := (bind_ok_iff ..).mp h
            obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec (by decide) (hSp1.mono (by omega)) hk
            svm_peel_all h
            have hM1 : QOracle (u.b.dataPtr 1) sc sM := QOracle.of_stackOnly pf.vm hstep.2.1
            have hSpM := StackStep.room_after (need := 64) (hSp1.mono (by omega)) hstep.1
            have hM2 := refreshLeg_bankrupt_qoracle pf hi hSpM h
            exact fun x hx => (hM2 x hx).trans (hM1 x hx)
        · svm_peel_step h
          obtain ⟨_, s4, hSet, hFree⟩ := (bind_ok_iff ..).mp h
          have hS := IdK.run (settle_oracle_idk pf hi curSlot false) (fun _ => hSp1.mono (by omega)) hSet
          have hF := IdK.run (freeLegIfEmpty_oracle_idk pf hi) (fun hk => absurd hk (by omega)) hFree
          exact fun x hx => (hF.2 x hx).trans (hS.2 x hx)
    have hFoot : MemStackOr (serializeTxWithCpi c metas sg ix w.progId hCpi) sPost
        (TypedKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) := by
      have hc1 : MemStackOr (serializeTxWithCpi c metas sg ix w.progId hCpi) sPost
          (TypedKernelInvPfl.PflFoot (u0.b.dataPtr 0) (u0.b.dataPtr 1) (u0.b.dataPtr 2)) := cert.1
      exact hc1
    exact dmp_frozen_of_oracleEq w u hFoot
      (QOracle.toEq pf.vm (fun x hx => (hQRest x hx).trans (hQ1 x hx)))

end Percolator.Verify.TypedOracleFieldFrame

#print axioms Percolator.Verify.TypedOracleFieldFrame.routeOK
#print axioms Percolator.Verify.TypedOracleFieldFrame.update
#print axioms Percolator.Verify.TypedOracleFieldFrame.keep_clearDeadLeg
#print axioms Percolator.Verify.TypedOracleFieldFrame.keep_refreshLeg
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOracleFieldFrame."
