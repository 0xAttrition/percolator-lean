/-
  Percolator.Verify.TypedOutageExit -- constructive outage exit as chain-level `ProgramAgaveTrace`s
  over the compiled `Core.dispatch`: StartWindDown -> ClearDeadLeg -> ResolveMarket -> Withdraw,
  StartWindDown -> ResolveMarket -> ClaimResolved -> Withdraw, and a two-portfolio 5-step exit.
-/
import Percolator.Verify.TypedWindDownTrace

namespace Percolator.Verify.TypedOutageExit

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.ChainLiveness
open LeanSVM.Input
open Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownTrace
open Percolator.TypedAccounts

theorem parse7_exists {c metas sg ix pid} (b : TxSlotBundle c metas sg ix pid 7)
    (hnd : ∀ i, b.nonDup i = true) :
    parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, UInt64.ofNat (metas.length - 7),
        { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size },
        afterAccsPtr ACC_MEM_LO b.specs + 8 + UInt64.ofNat ix.size) b.sPre := by
  have hv := b.validInput
  have hlen : 7 ≤ metas.length := b.hLen
  have hn : Input.numAccounts ACC_MEM_LO b.sPre = .ok (UInt64.ofNat metas.length) b.sPre := by
    unfold Input.numAccounts
    refine (rawLoadU64_ok_iff ..).mpr ⟨?_, rfl⟩
    have := hv.numAccsEq; rw [TxSlotBundle.specs, txAccSpecs_length] at this; exact this.symm
  have h64 : metas.length < 2 ^ 64 := by
    have := hv.lenLt64; rw [TxSlotBundle.specs, txAccSpecs_length] at this; exact this
  have hge : decide (UInt64.ofNat metas.length ≥ 7) = true := by
    exact decide_eq_true (UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64]; exact hlen))
  have hc : ∀ i : Nat, i < 7 → AccountView.nextCursor (b.slotPtr i) b.sPre = .ok (b.slotPtr (i + 1)) b.sPre :=
    fun i hi => b.nextCursor_at (by omega)
  have hsk := b.skipAccounts_ok (n := 7) hlen
  have hix : rawLoadU64 (afterAccsPtr ACC_MEM_LO b.specs) b.sPre = .ok (UInt64.ofNat ix.size) b.sPre :=
    (rawLoadU64_ok_iff ..).mpr ⟨hv.ixLenEq.symm, rfl⟩
  have hmk : ∀ i : Fin 7, AccountView.requireNonDup (b.slotPtr i.val) PErr.aliasedAccounts b.sPre = .ok () b.sPre :=
    fun i => (AccountView.requireNonDup_ok_iff ..).mpr ⟨(b.slot_info (hnd i)).2.2.1, rfl⟩
  unfold parseStrict7Trail
  rw [b.firstAcc_eq]
  refine bind_step hn (bind_step (guard hge) ?_)
  refine bind_step (hc 0 (by omega)) (bind_step (hc 1 (by omega)) (bind_step (hc 2 (by omega))
    (bind_step (hc 3 (by omega)) (bind_step (hc 4 (by omega)) (bind_step (hc 5 (by omega))
    (bind_step (hc 6 (by omega)) ?_))))))
  have hcnt : UInt64.ofNat metas.length - 7 = UInt64.ofNat (metas.length - 7) := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64,
      Nat.mod_eq_of_lt (by omega)]
    · rfl
    · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64]; exact hlen
  refine bind_step (by rw [hcnt]; exact hsk) (bind_step hix ?_)
  exact bind_step (hmk 0) (bind_step (hmk 1) (bind_step (hmk 2) (bind_step (hmk 3)
    (bind_step (hmk 4) (bind_step (hmk 5) (bind_step (hmk 6) ((pure_ok_iff ..).mpr ⟨by rw [hcnt], rfl⟩)))))))

theorem slot_rd8 {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) {a : ChainAcct} (ha : c.accts (b.key i) = some a)
    (off : UInt64) (hfit : off.toNat < a.data.size) :
    b.sPre.readU8 (b.dataPtr i.val + off) = byteArrayRead a.data off.toNat :=
  serializeTx_slot_readU8_at c metas sg ix pid b.hB (j := i.val)
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) ha off hfit

theorem slot_rd32 {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) {a : ChainAcct} (ha : c.accts (b.key i) = some a)
    (off : UInt64) (hfit : off.toNat + 4 ≤ a.data.size) :
    b.sPre.readU32 (b.dataPtr i.val + off) = byteArrayReadU32 a.data off.toNat :=
  serializeTx_slot_readU32_at c metas sg ix pid b.hB (j := i.val)
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) ha off hfit

theorem slot_rdPk {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) {a : ChainAcct} (ha : c.accts (b.key i) = some a)
    (off : UInt64) (hfit : off.toNat + 32 ≤ a.data.size) :
    readPubkey b.sPre (b.dataPtr i.val + off) = byteArrayReadPubkey a.data off.toNat :=
  serializeTx_slot_readPubkey_at c metas sg ix pid b.hB (j := i.val)
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) ha off hfit

theorem slot_splAmt {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) {a : ChainAcct} (ha : c.accts (b.key i) = some a)
    (hSz : 72 ≤ a.data.size) :
    splBalance b.sPre (b.slotPtr i.val) = a.splAmount :=
  serializeTx_slot_splAmount c metas sg ix pid b.hB (j := i.val)
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) ha hSz

/-- Raw non-overlap of two non-dup slots (header + data + realloc buffer). -/
theorem slot_disj_nat' {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i j : Fin n}
    (hne : i ≠ j) (ni : b.nonDup i = true) (nj : b.nonDup j = true) :
    (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      (b.slotPtr j.val).toNat ∨
    (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      (b.slotPtr i.val).toNat :=
  serializeTx_nonDup_disj_slots c metas sg ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (Nat.lt_of_lt_of_le j.isLt b.hLen)
    (fun h => hne (Fin.ext h)) (b.hNonDup i ni) (b.hNonDup j nj)

theorem slot_basic {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) :
    STACK_MEM_HI.toNat ≤ (b.slotPtr i.val).toNat ∧
    (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 < 2 ^ 64 ∧
    b.sPre.mem (b.slotPtr i.val) = ABI.nonDupMarker ∧
    accKey b.sPre (b.slotPtr i.val) = b.key i ∧
    accOwner b.sPre (b.slotPtr i.val) = (b.acct i).owner ∧
    b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size ∧
    (b.sPre.mem (b.slotPtr i.val + ABI.accIsSignerOffset) ≠ 0 ↔ b.key i ∈ sg) ∧
    (b.sPre.mem (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0 ↔
      metaIsWritable metas (b.key i) = true) := by
  obtain ⟨lo, hi, nd', key, own, _, len, sig, wr, _⟩ := b.slot_info nd
  have h : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, hi, nd', key, own, by simpa using len, sig, wr⟩

theorem slot_disj88 {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i j : Fin n}
    (hne : i ≠ j) (ni : b.nonDup i = true) (nj : b.nonDup j = true) {szi szj : UInt64}
    (hi : szi.toNat ≤ (b.acct i).data.size) (hj : szj.toNat ≤ (b.acct j).data.size) :
    spansDisjoint (b.slotPtr i.val) (88 + szi) (b.slotPtr j.val) (88 + szj) := by
  have d := slot_disj_nat' b hne ni nj
  have bi := (slot_basic b ni).2.1
  have bj := (slot_basic b nj).2.1
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have e1 : (88 + szi).toNat = 88 + szi.toNat := by
    rw [u64_add_toNat_noWrap (by omega), h88]
  have e2 : (88 + szj).toNat = 88 + szj.toNat := by
    rw [u64_add_toNat_noWrap (by omega), h88]
  have hm : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold spansDisjoint
  rw [e1, e2]
  rcases d with h | h
  · left; omega
  · right; omega

theorem data_field_disj {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i j : Fin n}
    (hne : i ≠ j) (ni : b.nonDup i = true) (nj : b.nonDup j = true) {oi oj wi wj : UInt64}
    (hi : oi.toNat + wi.toNat ≤ (b.acct i).data.size)
    (hj : oj.toNat + wj.toNat ≤ (b.acct j).data.size) :
    spansDisjoint (b.dataPtr i.val + oi) wi (b.dataPtr j.val + oj) wj := by
  have d := slot_disj_nat' b hne ni nj
  have bi := (slot_basic b ni).2.1
  have bj := (slot_basic b nj).2.1
  have hm : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have pi := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have pj := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  have ei : (b.dataPtr i.val + oi).toNat = (b.dataPtr i.val).toNat + oi.toNat :=
    u64_add_toNat_noWrap (by change (AccountView.dataPtr (b.slotPtr i.val)).toNat + _ < _; omega)
  have ej : (b.dataPtr j.val + oj).toNat = (b.dataPtr j.val).toNat + oj.toNat :=
    u64_add_toNat_noWrap (by change (AccountView.dataPtr (b.slotPtr j.val)).toNat + _ < _; omega)
  unfold spansDisjoint
  rw [ei, ej]
  change (AccountView.dataPtr (b.slotPtr i.val)).toNat = _ at pi
  change (AccountView.dataPtr (b.slotPtr j.val)).toNat = _ at pj
  change (AccountView.dataPtr (b.slotPtr i.val)).toNat + oi.toNat + wi.toNat ≤
      (AccountView.dataPtr (b.slotPtr j.val)).toNat + oj.toNat ∨
    (AccountView.dataPtr (b.slotPtr j.val)).toNat + oj.toNat + wj.toNat ≤
      (AccountView.dataPtr (b.slotPtr i.val)).toNat + oi.toNat
  rcases d with h | h
  · left; omega
  · right; omega

theorem dex_decimals_eq (s : SvmState) (p : Ptr) :
    (Dex.read s p).decimals = s.mem (p + DexOff.decimals) := by
  unfold Dex.read; rfl

theorem dex_bump_eq (s : SvmState) (p : Ptr) :
    (Dex.read s p).vaultBump = s.mem (p + DexOff.vaultBump) := by
  unfold Dex.read; rfl

/-- A successful `Core.dispatch` is a `ProgramAgaveStep.targetTx` landing on `commitTx`. -/
theorem agaveStep_of_dispatch_ok {c : Chain} {pid : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (hOk : Core.dispatch ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () t)
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) :
    ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard c (commitTx c metas signers t) signers := by
  have h := ProgramAgaveStep.targetTx (progId := pid) (prog := Core.dispatch)
    (isOffCurve := isOffCurve) (isProgPda := isProgPda) (allowedSigners := allowedSigners)
    (allowedInboundPdas := allowedInboundPdas) (matcherIxGuard := matcherIxGuard)
    c metas signers ix bounds hSign
  rwa [executeChainTxnWithCpi_default, executeChainTxn_of_ok c pid Core.dispatch metas signers ix hOk] at h

theorem span_dirty {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    {dirty : List Nat} (hi : i.val ∈ dirty) (nd : b.nonDup i = true) {off w x : UInt64}
    (hfit : off.toNat + w.toNat ≤ (b.acct i).data.size)
    (hin : inSpan (b.dataPtr i.val + off) w x) : b.inDirtyDataSlots dirty x := by
  have bi := (slot_basic b nd).2.1
  have pi := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hm : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have ei : (b.dataPtr i.val + off).toNat = (b.dataPtr i.val).toNat + off.toNat :=
    u64_add_toNat_noWrap (by change (AccountView.dataPtr (b.slotPtr i.val)).toNat + _ < _; omega)
  refine ⟨i, hi, nd, ?_⟩
  unfold inSpan at hin
  unfold inSpanNat
  rw [ei] at hin
  omega

def withdrawMetas (dexKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey) : List TxAccMeta :=
  [⟨dexKey, true⟩, ⟨pflKey, true⟩, ⟨ownerKey, false⟩, ⟨destKey, true⟩, ⟨mintKey, false⟩,
    ⟨vaultKey, true⟩, ⟨tokKey, false⟩]

theorem op7_withdraw_constructive
    (c : Chain) (pid dexKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (d f dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64)
    (bounds : AgaveTxBounds c
      (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] ix)
    (distinct : [dexKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f)
    (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt)
    (ixOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (ixLen : 9 ≤ ix.size)
    (ixAmt : byteArrayReadU64 ix 1 = amount) (amtPos : 0 < amount.toNat)
    (owner : d.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (PortfolioHeader.readBytes f.data).dex = dexKey ∧
      (PortfolioHeader.readBytes f.data).owner = ownerKey)
    (tokId : tokKey = splTokenProgId)
    (dexMint : (Dex.readBytes d.data).quoteMint = mintKey)
    (dexVault : (Dex.readBytes d.data).vaultPda = vaultKey)
    (flat : ∀ j : UInt64, j.toNat < 8 →
      (portfolioLayout.readSlotBytes f.data j.toNat).active = 0 ∨
      (portfolioLayout.readSlotBytes f.data j.toNat).side = SIDE_FLAT)
    (capGe : amount.toNat ≤ (PortfolioHeader.readBytes f.data).capital.toNat)
    (noOv : ((PortfolioHeader.readBytes f.data).capital.toNat - amount.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (PortfolioHeader.readBytes f.data).totalIm.toNat ≤
      ((PortfolioHeader.readBytes f.data).capital.toNat - amount.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (totCapGe : amount.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat)
    (vaultBalGe : amount.toNat ≤ (Dex.readBytes d.data).vaultBalance.toNat)
    (splOwn : vlt.owner = splTokenProgId ∧ mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : vlt.data.size = 165 ∧ mnt.data.size = 82 ∧ dst.data.size = 165)
    (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (Dex.readBytes d.data).decimals)
    (vaultSt : byteArrayRead vlt.data 108 = 1) (destSt : byteArrayRead dst.data 108 = 1)
    (vaultMint : byteArrayReadPubkey vlt.data 0 = mintKey)
    (destMint : byteArrayReadPubkey dst.data 0 = mintKey)
    (vaultNN : byteArrayReadU32 vlt.data 109 = 0) (destNN : byteArrayReadU32 dst.data 109 = 0)
    (vaultAuth : byteArrayReadPubkey vlt.data 32 = vaultKey)
    (splBal : amount.toNat ≤ vlt.splAmount.toNat)
    (splNoOv : dst.splAmount.toNat + amount.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey (Dex.readBytes d.data).vaultBump)
      (pubkeyToBytes pid) = pubkeyToBytes vaultKey)
    (offCurve : ConcreteIsOffCurvePda vaultKey) :
    ∃ t,
      Core.dispatch ACC_MEM_LO (serializeTx c
        (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] ix pid) =
        .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
        (matcherIxGuard : ByteArray → Prop),
        allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey →
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard c
          (commitTx c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey)
            [ownerKey] t) [ownerKey]) ∧
      (∀ key, key ≠ dexKey → key ≠ pflKey → key ≠ destKey → key ≠ vaultKey →
        (commitTx c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey)
          [ownerKey] t).accts key = c.accts key) ∧
      (let post := commitTx c
        (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] t
      ∃ d' f' vlt' dst', post.accts dexKey = some d' ∧ post.accts pflKey = some f' ∧
        post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧
        d'.owner = pid ∧ f'.owner = pid ∧ vlt'.owner = vlt.owner ∧ dst'.owner = dst.owner ∧
        d'.data.size = d.data.size ∧ f'.data.size = f.data.size ∧
        vlt'.data.size = vlt.data.size ∧ dst'.data.size = dst.data.size ∧
        (Dex.readBytes d'.data).totalCapital = (Dex.readBytes d.data).totalCapital - amount ∧
        (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d.data).vaultBalance - amount ∧
        (PortfolioHeader.readBytes f'.data).capital =
          (PortfolioHeader.readBytes f.data).capital - amount ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount) := by
  let metas := withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
  have hnodup : (metas.map TxAccMeta.key).Nodup := by
    simpa only [metas, withdrawMetas, List.map_cons, List.map_nil] using distinct
  let b : TxSlotBundle c metas [ownerKey] ix pid 7 :=
    mkStrictBundle bounds (by simp [metas, withdrawMetas]) (fun j =>
      txAccSpecs_all_nonDup_of_nodup c metas [ownerKey] hnodup j.val j.isLt)
  have nd : ∀ i : Fin 7, b.nonDup i = true := fun _ => rfl
  have g0 : c.accts (b.key (0 : Fin 7)) = some d := hd
  have g1 : c.accts (b.key (1 : Fin 7)) = some f := hf
  have g3 : c.accts (b.key (3 : Fin 7)) = some dst := hdst
  have g4 : c.accts (b.key (4 : Fin 7)) = some mnt := hmnt
  have g5 : c.accts (b.key (5 : Fin 7)) = some vlt := hvlt
  have a0 : b.acct 0 = d := slot_acct b g0
  have a1 : b.acct 1 = f := slot_acct b g1
  have a3 : b.acct 3 = dst := slot_acct b g3
  have a4 : b.acct 4 = mnt := slot_acct b g4
  have a5 : b.acct 5 = vlt := slot_acct b g5
  obtain ⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8⟩ := slot_basic b (nd 0)
  obtain ⟨hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8⟩ := slot_basic b (nd 1)
  obtain ⟨hO1, hO2, hO3, hO4, hO5, hO6, hO7, hO8⟩ := slot_basic b (nd 2)
  obtain ⟨hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8⟩ := slot_basic b (nd 3)
  obtain ⟨hM1, hM2, hM3, hM4, hM5, hM6, hM7, hM8⟩ := slot_basic b (nd 4)
  obtain ⟨hV1, hV2, hV3, hV4, hV5, hV6, hV7, hV8⟩ := slot_basic b (nd 5)
  obtain ⟨hK1, hK2, hK3, hK4, hK5, hK6, hK7, hK8⟩ := slot_basic b (nd 6)
  rw [a0] at hD2 hD5 hD6
  rw [a1] at hF2 hF5 hF6
  rw [a3] at hT2 hT5 hT6
  rw [a4] at hM2 hM5 hM6
  rw [a5] at hV2 hV5 hV6
  have hTot : portfolioLayout.totalSize.toNat = 976 := by decide
  have hDsz : Dex.size.toNat = 136 := rfl
  have hParse := parse7_exists b nd
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := by rw [a0, size.1]; exact Nat.le_refl _
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 1).data.size := by
    rw [a1, size.2]; exact Nat.le_refl _
  have preD := Dex.readBytes_eq_read_pre b (nd 0) ds
  rw [a0] at preD
  obtain ⟨preF, preLeg, _⟩ := portfolioLayout.readBytes_pre b (i := 1) (nd 1) fs
  rw [a1] at preF preLeg
  change PortfolioHeader.readBytes f.data =
    PortfolioHeader.read b.sPre (AccountView.dataPtr (b.slotPtr 1)) at preF
  change Dex.readBytes d.data = Dex.read b.sPre (AccountView.dataPtr (b.slotPtr 0)) at preD
  have preLeg' : ∀ j : UInt64, j.toNat < 8 →
      portfolioLayout.readSlotBytes f.data j.toNat =
        portfolioLayout.readSlot b.sPre (AccountView.dataPtr (b.slotPtr 1)) j := fun j hj => by
    have := preLeg j.toNat (by have : portfolioLayout.count.toNat = 8 := by decide
                               omega)
    rwa [UInt64.ofNat_toNat] at this
  have hStackHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hDexSz : DexOff.size.toNat = 136 := rfl
  have fsz : f.data.size = 976 := by rw [size.2, hTot]
  have dsz : d.data.size = 136 := by rw [size.1, hDsz]
  have vsz := splSz.1
  have msz := splSz.2.1
  have tsz := splSz.2.2
  -- Memory-reading facts for `Dex` / `PortfolioHeader`.
  have hDexMagic : b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 0) + DexOff.magic) = MAGIC_DEX := by
    have := magic.1; rw [preD] at this; exact this
  have hPflMagic : b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 1) + PflOff.magic) =
      MAGIC_PORTFOLIO := by
    have := magic.2; rw [preF] at this; exact this
  have hPflDex : accKey b.sPre (b.slotPtr 0) =
      readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 1) + PflOff.dex) := by
    have := linked.1; rw [preF] at this
    exact hD4.trans this.symm
  have hPflOwner : accKey b.sPre (b.slotPtr 2) =
      readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 1) + PflOff.owner) := by
    have := linked.2; rw [preF] at this
    exact hO4.trans this.symm
  have hDexMint : accKey b.sPre (b.slotPtr 4) =
      readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 0) + DexOff.quoteMint) := by
    have := dexMint; rw [preD] at this
    exact hM4.trans this.symm
  have hDexVault : accKey b.sPre (b.slotPtr 5) =
      readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 0) + DexOff.vaultPda) := by
    have := dexVault; rw [preD] at this
    exact hV4.trans this.symm
  have hFlat : ∀ j : UInt64, j.toNat < 8 →
      b.sPre.mem (Core.Kernels.legPtrAt (AccountView.dataPtr (b.slotPtr 1)) j + LegOff.active) = 0 ∨
      b.sPre.mem (Core.Kernels.legPtrAt (AccountView.dataPtr (b.slotPtr 1)) j + LegOff.side) =
        SIDE_FLAT := fun j hj => by
    have := flat j hj
    rw [preLeg' j hj] at this
    exact this
  have hCapGe : amount.toNat ≤
      (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.capital)).toNat := by
    have := capGe; rw [preF] at this; exact this
  have hNoOvTot : ((b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.capital)).toNat -
        amount.toNat) +
      (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.totalLockedMm)).toNat < 2 ^ 64 := by
    have := noOv; rw [preF] at this; exact this
  have hImOk : (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.totalIm)).toNat ≤
      ((b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.capital)).toNat -
        amount.toNat) +
      (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.totalLockedMm)).toNat := by
    have := imOk; rw [preF] at this; exact this
  have hTotCapGe : amount.toNat ≤
      (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.totalCapital)).toNat := by
    have := totCapGe; rw [preD] at this; exact this
  have hVaultBalGe : amount.toNat ≤
      (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.vaultBalance)).toNat := by
    have := vaultBalGe; rw [preD] at this; exact this
  have kD : accKey b.sPre (b.slotPtr 0) = dexKey := hD4
  have kM : accKey b.sPre (b.slotPtr 4) = mintKey := hM4
  have kV : accKey b.sPre (b.slotPtr 5) = vaultKey := hV4
  have sB5 : splBalance b.sPre (b.slotPtr 5) = vlt.splAmount :=
    slot_splAmt b (nd 5) g5 (by rw [vsz]; decide)
  have sB3 : splBalance b.sPre (b.slotPtr 3) = dst.splAmount :=
    slot_splAmt b (nd 3) g3 (by rw [tsz]; decide)
  have e44 : (44 : UInt64).toNat = 44 := rfl
  have e45 : (45 : UInt64).toNat = 45 := rfl
  have e108 : (108 : UInt64).toNat = 108 := rfl
  have e109 : (109 : UInt64).toNat = 109 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have hMintDec : b.sPre.mem (AccountView.dataPtr (b.slotPtr 4) + 44) =
      b.sPre.mem (AccountView.dataPtr (b.slotPtr 0) + DexOff.decimals) := by
    have r := slot_rd8 b (nd 4) g4 44 (by rw [msz]; decide)
    have h1 := mintDec; rw [preD] at h1
    have h2 : byteArrayRead mnt.data (44 : UInt64).toNat =
        (Dex.read b.sPre (AccountView.dataPtr (b.slotPtr 0))).decimals := by rw [e44]; exact h1
    have h3 := dex_decimals_eq b.sPre (AccountView.dataPtr (b.slotPtr 0))
    exact (r.trans h2).trans h3
  have hMintInit : b.sPre.mem (AccountView.dataPtr (b.slotPtr 4) + 45) = 1 := by
    have r := slot_rd8 b (nd 4) g4 45 (by rw [msz]; decide)
    exact r.trans (by rw [e45]; exact mintInit)
  have hVaultSt : b.sPre.mem (AccountView.dataPtr (b.slotPtr 5) + 108) = 1 := by
    have r := slot_rd8 b (nd 5) g5 108 (by rw [vsz]; decide)
    exact r.trans (by rw [e108]; exact vaultSt)
  have hDestSt : b.sPre.mem (AccountView.dataPtr (b.slotPtr 3) + 108) = 1 := by
    have r := slot_rd8 b (nd 3) g3 108 (by rw [tsz]; decide)
    exact r.trans (by rw [e108]; exact destSt)
  have hVaultNN : b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 5) + 109) = 0 := by
    have r := slot_rd32 b (nd 5) g5 109 (by rw [vsz]; decide)
    exact r.trans (by rw [e109]; exact vaultNN)
  have hDestNN : b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 3) + 109) = 0 := by
    have r := slot_rd32 b (nd 3) g3 109 (by rw [tsz]; decide)
    exact r.trans (by rw [e109]; exact destNN)
  have hVaultMint : readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 5)) =
      accKey b.sPre (b.slotPtr 4) := by
    have r := slot_rdPk b (nd 5) g5 0 (by rw [vsz]; decide)
    rw [kM]
    have r' : readPubkey b.sPre (b.dataPtr 5 + 0) = mintKey := r.trans (by rw [e0]; exact vaultMint)
    rw [u64_add_0] at r'
    exact r'
  have hDestMint : readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 3)) =
      accKey b.sPre (b.slotPtr 4) := by
    have r := slot_rdPk b (nd 3) g3 0 (by rw [tsz]; decide)
    rw [kM]
    have r' : readPubkey b.sPre (b.dataPtr 3 + 0) = mintKey := r.trans (by rw [e0]; exact destMint)
    rw [u64_add_0] at r'
    exact r'
  have hVaultAuth : readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 5) + 32) =
      accKey b.sPre (b.slotPtr 5) := by
    have r := slot_rdPk b (nd 5) g5 32 (by rw [vsz]; decide)
    rw [kV]
    exact r.trans (by rw [e32]; exact vaultAuth)
  have hSplBal : amount.toNat ≤ (splBalance b.sPre (b.slotPtr 5)).toNat := by
    rw [sB5]; exact splBal
  have hSplNoOv : (splBalance b.sPre (b.slotPtr 3)).toNat + amount.toNat < 2 ^ 64 := by
    rw [sB3]; exact splNoOv
  have hPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey b.sPre (b.slotPtr 0))
      (b.sPre.mem (AccountView.dataPtr (b.slotPtr 0) + DexOff.vaultBump)))
      b.sPre.callerProgramId = pubkeyToBytes (accKey b.sPre (b.slotPtr 5)) := by
    have := pda; rw [preD, dex_bump_eq] at this
    rw [kD, kV]; exact this
  -- Stack / allocator / caller facts.
  have hSpAl := (serializeTx_stack_aligned c metas [ownerKey] ix pid)
  have hSpLo : 1024 ≤ b.sPre.stackSp.toNat := by
    change 1024 ≤ (serializeTx c metas [ownerKey] ix pid).stackSp.toNat
    rw [hSpAl.1]; decide
  have hSpHi : b.sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    change (serializeTx c metas [ownerKey] ix pid).stackSp.toNat ≤ STACK_MEM_HI.toNat
    rw [hSpAl.1]; decide
  have hCallerL : b.sPre.callerProgramId.length = 32 := by
    change (pubkeyToBytes pid).length = 32
    simp only [pubkeyToBytes, List.length_append]
    have h8 : ∀ w : UInt64, (u64ToLeBytes w).length = 8 := fun _ => rfl
    rw [h8, h8, h8, h8]
  -- Account geometry.
  have nb0 : (b.slotPtr 0).toNat + 88 + d.data.size + 10240 < 2 ^ 64 := hD2
  have nb1 : (b.slotPtr 1).toNat + 88 + f.data.size + 10240 < 2 ^ 64 := hF2
  have nb3 : (b.slotPtr 3).toNat + 88 + dst.data.size + 10240 < 2 ^ 64 := hT2
  have nb4 : (b.slotPtr 4).toNat + 88 + mnt.data.size + 10240 < 2 ^ 64 := hM2
  have nb5 : (b.slotPtr 5).toNat + 88 + vlt.data.size + 10240 < 2 ^ 64 := hV2
  have nb6 : (b.slotPtr 6).toNat + 88 + (b.acct 6).data.size + 10240 < 2 ^ 64 := hK2
  have nwD : (b.slotPtr 0).toNat + 88 + DexOff.size.toNat ≤ 2 ^ 64 := by rw [hDexSz]; omega
  have nwF : (b.slotPtr 1).toNat + 88 + PflOff.size.toNat ≤ 2 ^ 64 := by rw [hPflSz]; omega
  have nwK : (b.slotPtr 6).toNat + 88 < 2 ^ 64 := by omega
  have nwV : (b.slotPtr 5).toNat + 88 + 165 < 2 ^ 64 := by omega
  have nwM : (b.slotPtr 4).toNat + 88 + 82 < 2 ^ 64 := by omega
  have nwT : (b.slotPtr 3).toNat + 88 + 165 < 2 ^ 64 := by omega
  have dis : ∀ {i j : Fin 7} {szi szj : UInt64}, i ≠ j →
      szi.toNat ≤ (b.acct i).data.size → szj.toNat ≤ (b.acct j).data.size →
      spansDisjoint (b.slotPtr i.val) (88 + szi) (b.slotPtr j.val) (88 + szj) :=
    fun hne hi hj => slot_disj88 b hne (nd _) (nd _) hi hj
  have s0 : (0 : UInt64).toNat ≤ (b.acct 6).data.size := Nat.zero_le _
  have sz0 : DexOff.size.toNat ≤ (b.acct 0).data.size := by rw [a0, dsz]; omega
  have sz1 : PflOff.size.toNat ≤ (b.acct 1).data.size := by rw [a1, fsz]; omega
  have sz5 : (165 : UInt64).toNat ≤ (b.acct 5).data.size := by rw [a5, vsz]; decide
  have sz4 : (82 : UInt64).toNat ≤ (b.acct 4).data.size := by rw [a4, msz]; decide
  have sz3 : (165 : UInt64).toNat ≤ (b.acct 3).data.size := by rw [a3, tsz]; decide
  have hDisjDP := dis (i := 0) (j := 1) (by decide) sz0 sz1
  have hDisjDV := dis (i := 0) (j := 5) (by decide) sz0 sz5
  have hDisjDM := dis (i := 0) (j := 4) (by decide) sz0 sz4
  have hDisjDD := dis (i := 0) (j := 3) (by decide) sz0 sz3
  have hDisjDT : spansDisjoint (b.slotPtr 0) (88 + DexOff.size) (b.slotPtr 6) 88 := by
    have := dis (i := 0) (j := 6) (by decide) sz0 s0
    rwa [UInt64.add_zero] at this
  have hDisjPV := dis (i := 1) (j := 5) (by decide) sz1 sz5
  have hDisjPM := dis (i := 1) (j := 4) (by decide) sz1 sz4
  have hDisjPD := dis (i := 1) (j := 3) (by decide) sz1 sz3
  have hDisjPT : spansDisjoint (b.slotPtr 1) (88 + PflOff.size) (b.slotPtr 6) 88 := by
    have := dis (i := 1) (j := 6) (by decide) sz1 s0
    rwa [UInt64.add_zero] at this
  have hDisjVD : spansDisjoint (AccountView.dataPtr (b.slotPtr 5) + 64) 8
      (AccountView.dataPtr (b.slotPtr 3) + 64) 8 :=
    data_field_disj b (i := 5) (j := 3) (by decide) (nd _) (nd _) (oi := 64) (oj := 64) (wi := 8)
      (wj := 8) (by rw [a5, vsz]; decide) (by rw [a3, tsz]; decide)
  -- Instruction data.
  have hIxSz : ix.size < 2 ^ 64 := by have := bounds.2.2; omega
  have hIxLen : (UInt64.ofNat ix.size) ≥ 9 := by
    refine UInt64.le_iff_toNat_le.mpr ?_
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxSz]; exact ixLen
  have hAmtLoad : b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = amount := by
    have := serializeTx_ix_readU64 (s := b.sPre) (off := 1) bounds (fun _ _ => rfl) (by omega)
    rw [show (UInt64.ofNat 1) = 1 from rfl] at this
    exact this.trans ixAmt
  -- Flags, owners, lengths.
  have wr : ∀ k, (k = dexKey ∨ k = pflKey ∨ k = destKey ∨ k = vaultKey) →
      metaIsWritable metas k = true := fun k hk => by
    rcases hk with rfl | rfl | rfl | rfl <;> simp [metaIsWritable, metas, withdrawMetas]
  have hOwnerSig : b.sPre.mem (b.slotPtr 2 + ABI.accIsSignerOffset) ≠ 0 :=
    hO7.mpr (List.mem_singleton_self _)
  have hDexWr : b.sPre.mem (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 :=
    hD8.mpr (wr _ (Or.inl rfl))
  have hPflWr : b.sPre.mem (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0 :=
    hF8.mpr (wr _ (Or.inr (Or.inl rfl)))
  have hDestWr : b.sPre.mem (b.slotPtr 3 + ABI.accIsWritableOffset) ≠ 0 :=
    hT8.mpr (wr _ (Or.inr (Or.inr (Or.inl rfl))))
  have hVaultWr : b.sPre.mem (b.slotPtr 5 + ABI.accIsWritableOffset) ≠ 0 :=
    hV8.mpr (wr _ (Or.inr (Or.inr (Or.inr rfl))))
  have hDexOwn : accOwner b.sPre (b.slotPtr 0) =
      readPubkey b.sPre (afterAccsPtr ACC_MEM_LO b.specs + 8 + UInt64.ofNat ix.size) :=
    hD5.trans (owner.1.trans b.lift_progId.symm)
  have hPflOwn : accOwner b.sPre (b.slotPtr 1) =
      readPubkey b.sPre (afterAccsPtr ACC_MEM_LO b.specs + 8 + UInt64.ofNat ix.size) :=
    hF5.trans (owner.2.trans b.lift_progId.symm)
  have hDexLen : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = DexOff.size := by
    rw [show b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = _ from hD6, size.1,
      UInt64.ofNat_toNat]
  have hPflLen : b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = PflOff.size := by
    rw [show b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = _ from hF6, size.2,
      UInt64.ofNat_toNat]
    decide
  have hVaultSz : b.sPre.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) = 165 := by
    rw [show b.sPre.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) = _ from hV6, vsz]; rfl
  have hMintSz : b.sPre.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) = 82 := by
    rw [show b.sPre.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) = _ from hM6, msz]; rfl
  have hDestSz : b.sPre.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165 := by
    rw [show b.sPre.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = _ from hT6, tsz]; rfl
  have hTokId : accKey b.sPre (b.slotPtr 6) = splTokenProgId := hK4.trans tokId
  have hVaultOwn : accOwner b.sPre (b.slotPtr 5) = splTokenProgId := hV5.trans splOwn.1
  have hMintOwn : accOwner b.sPre (b.slotPtr 4) = splTokenProgId := hM5.trans splOwn.2.1
  have hDestOwn : accOwner b.sPre (b.slotPtr 3) = splTokenProgId := hT5.trans splOwn.2.2
  have kT : accKey b.sPre (b.slotPtr 3) = destKey := hT4
  have hDestNeV : accKey b.sPre (b.slotPtr 3) ≠ accKey b.sPre (b.slotPtr 5) := by
    rw [kT, kV]; intro h; subst h; simp at distinct
  have hMintNeD : accKey b.sPre (b.slotPtr 4) ≠ accKey b.sPre (b.slotPtr 3) := by
    rw [kT, kM]; intro h; subst h; simp at distinct
  have hTxAlloc : b.sPre.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
    change (0 : _) ≤ _; decide
  obtain ⟨s', hH, hCap', hTC', hVB', hSv', hSd', hFr⟩ := op7_core_withdraw_flat
    (input := ACC_MEM_LO) (dex := b.slotPtr 0)
    (pfl := b.slotPtr 1) (owner := b.slotPtr 2) (destTok := b.slotPtr 3) (mint := b.slotPtr 4)
    (vaultPda := b.slotPtr 5) (tokProg := b.slotPtr 6)
    (ix := { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size })
    (progId := afterAccsPtr ACC_MEM_LO b.specs + 8 + UInt64.ofNat ix.size)
    (amount := amount) (trailStart := b.slotPtr 7) (s := b.sPre)
    hParse rfl hSpLo hSpHi hTxAlloc hCallerL hD1 nwD hF1 nwF hK1 nwK hV1 nwV hM1 nwM hT1 nwT
    hDisjDP hDisjDV hDisjDM hDisjDD hDisjDT hDisjPV hDisjPM hDisjPD hDisjPT hDisjVD
    hIxLen hAmtLoad (UInt64.lt_iff_toNat_lt.mpr amtPos) hOwnerSig hDexWr hPflWr hVaultWr hDestWr
    hDexOwn hDexLen hDexMagic hPflOwn hPflLen hPflMagic hPflDex hPflOwner hK3 hM3 hV3 hTokId
    hDexMint hDexVault hDestNeV hMintNeD hSpAl.2 hFlat hCapGe hNoOvTot hImOk hTotCapGe
    hVaultBalGe hVaultOwn hMintOwn hDestOwn hVaultSz hMintSz hDestSz hMintInit hMintDec
    hVaultSt hDestSt hVaultMint hDestMint hVaultNN hDestNN hVaultAuth hSplBal hSplNoOv hPda
    (by rw [kV]; exact offCurve)
  have disp : Core.dispatch ACC_MEM_LO b.sPre = .ok () s' := by
    change Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerKey] ix pid) = _
    rw [route_serialized bounds (by omega), ixOp]
    unfold TypedChainComposition.route
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    exact hH
  have disp' : Core.dispatch ACC_MEM_LO
      (serializeTx c metas [ownerKey] ix pid) = .ok () s' := disp
  have hDirty : MemStackOr b.sPre s' (b.inDirtyDataSlots [0, 1, 3, 5]) := by
    intro x hx
    have hx' : ¬ x.toNat < STACK_MEM_HI.toNat ∧ ¬ b.inDirtyDataSlots [0, 1, 3, 5] x := by
      unfold stackOrRegion at hx; exact not_or.mp hx
    have hHi : STACK_MEM_HI.toNat ≤ x.toNat := by omega
    refine hFr x hHi ?_ ?_ ?_ ?_ ?_
    · exact fun h => hx'.2 (span_dirty b (i := 1) (by decide) (nd _) (by rw [a1, fsz]; decide) h)
    · exact fun h => hx'.2 (span_dirty b (i := 0) (by decide) (nd _) (by rw [a0, dsz]; decide) h)
    · exact fun h => hx'.2 (span_dirty b (i := 0) (by decide) (nd _) (by rw [a0, dsz]; decide) h)
    · exact fun h => hx'.2 (span_dirty b (i := 5) (by decide) (nd _) (by rw [a5, vsz]; decide) h)
    · exact fun h => hx'.2 (span_dirty b (i := 3) (by decide) (nd _) (by rw [a3, tsz]; decide) h)
  refine ⟨s', disp', ?_, ?_, ?_⟩
  · intro isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard h
    exact agaveStep_of_dispatch_ok bounds disp' (fun k hk => by
      rw [List.mem_singleton.mp hk]; exact h)
  · intro key h1 h2 h3 h4
    apply commitTx_not_writable_eq
    simp [withdrawMetas, metaIsWritable, beq_false_of_ne (Ne.symm h1),
      beq_false_of_ne (Ne.symm h2), beq_false_of_ne (Ne.symm h3), beq_false_of_ne (Ne.symm h4)]
  · obtain ⟨d', hd', dOwn, dSz, -, -, -, -, dU64, -⟩ :=
      b.commitTx_dirty_readback_of_dataWrites (s0 := b.sPre) rfl hDirty (nd 0) g0
        (wr _ (Or.inl rfl))
    obtain ⟨f', hf', fOwn, fSz, -, -, -, -, fU64, -⟩ :=
      b.commitTx_dirty_readback_of_dataWrites (s0 := b.sPre) rfl hDirty (nd 1) g1
        (wr _ (Or.inr (Or.inl rfl)))
    obtain ⟨v', hv', vOwn, vSz, -, -, -, -, vU64, -⟩ :=
      b.commitTx_dirty_readback_of_dataWrites (s0 := b.sPre) rfl hDirty (nd 5) g5
        (wr _ (Or.inr (Or.inr (Or.inr rfl))))
    obtain ⟨t', ht', tOwn, tSz, -, -, -, -, tU64, -⟩ :=
      b.commitTx_dirty_readback_of_dataWrites (s0 := b.sPre) rfl hDirty (nd 3) g3
        (wr _ (Or.inr (Or.inr (Or.inl rfl))))
    have eTC := dU64 DexOff.totalCapital.toNat (by rw [dsz]; decide)
    have eVB := dU64 DexOff.vaultBalance.toNat (by rw [dsz]; decide)
    have eCap := fU64 PflOff.capital.toNat (by rw [fsz]; decide)
    have eV := vU64 64 (by rw [vsz]; decide)
    have eT := tU64 64 (by rw [tsz]; decide)
    rw [UInt64.ofNat_toNat] at eTC eVB eCap
    refine ⟨d', f', v', t', hd', hf', hv', ht', dOwn.trans owner.1, fOwn.trans owner.2, vOwn, tOwn,
      dSz, fSz, vSz, tSz, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : (Dex.readBytes d'.data).totalCapital = s'.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.totalCapital) := eTC
      have h2 : (Dex.readBytes d.data).totalCapital = b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.totalCapital) := by rw [preD]; rfl
      rw [h1, h2]; exact hTC'
    · have h1 : (Dex.readBytes d'.data).vaultBalance = s'.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.vaultBalance) := eVB
      have h2 : (Dex.readBytes d.data).vaultBalance = b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.vaultBalance) := by rw [preD]; rfl
      rw [h1, h2]; exact hVB'
    · have h1 : (PortfolioHeader.readBytes f'.data).capital = s'.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.capital) := eCap
      have h2 : (PortfolioHeader.readBytes f.data).capital = b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.capital) := by rw [preF]; rfl
      rw [h1, h2]; exact hCap'
    · have h1 : v'.splAmount = splBalance s' (b.slotPtr 5) := eV
      rw [h1, hSv', sB5]
    · have h1 : t'.splAmount = splBalance s' (b.slotPtr 3) := eT
      rw [h1, hSd', sB3]

/-- Data bounds survive a step whenever every post account has the size of a pre account. -/
theorem chainDataBounded_of_sizes {c c' : Chain} (hc : ChainDataBounded c)
    (h : ∀ k a', c'.accts k = some a' → ∃ a, c.accts k = some a ∧ a'.data.size = a.data.size) :
    ChainDataBounded c' := fun k a' ha' => by
  obtain ⟨a, ha, hs⟩ := h k a' ha'
  rw [hs]
  exact hc k a ha

theorem commitTx_slot' (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (t : SvmState) :
    (commitTx c metas signers t).slot = c.slot := rfl

theorem bounds_of_cdb (c : Chain) (metas : List TxAccMeta) (ix : ByteArray)
    (hc : ChainDataBounded c) (hl : metas.length ≤ 255) (hix : ix.size ≤ 1232) :
    AgaveTxBounds c metas [] ix :=
  agaveTxBounds_of_chainDataBounded c metas [] ix hc hl hix

/-- Single `ProgramAgaveStep` as a one-step trace over `Core.dispatch`. -/
abbrev AT (pid : Pubkey) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop) : Chain → Chain → Prop :=
  ProgramAgaveTrace pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
    matcherIxGuard

section Steps
variable {pid : Pubkey} {isOffCurve : IsOffCurvePda}
  {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop} {matcherIxGuard : ByteArray → Prop}

theorem step14 (c : Chain) (mktKey : Pubkey) (a : ChainAcct) (hc : ChainDataBounded c)
    (ha : c.accts mktKey = some a) (ho : a.owner = pid)
    (hs : a.data.size = Market.size.toNat)
    (hm : (Market.readBytes a.data).magic = MAGIC_MARKET)
    (active : (Market.readBytes a.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes a.data).lastOracleSlot.toNat +
      (Market.readBytes a.data).maxStaleness.toNat < c.slot.toNat) :
    ∃ c1, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c1 ∧
      ChainDataBounded c1 ∧ c1.slot = c.slot ∧
      (∃ a', c1.accts mktKey = some a' ∧ a'.owner = pid ∧ a'.data.size = Market.size.toNat ∧
        Market.readBytes a'.data = { Market.readBytes a.data with status := STATUS_WINDDOWN }) ∧
      ∀ key, key ≠ mktKey → c1.accts key = c.accts key := by
  have hB : AgaveTxBounds c (windDownMetas mktKey) [] windDownIx :=
    bounds_of_cdb c _ _ hc (by simp [windDownMetas]) (by decide)
  obtain ⟨t, hOk, hpost, hrest⟩ :=
    op14_startWindDown_constructive c pid mktKey a ha ho hs hm active stale hB
  refine ⟨commitTx c (windDownMetas mktKey) [] t,
    ProgramAgaveTrace.single (agaveStep_of_dispatch_ok hB hOk (fun _ h => by cases h)), ?_,
    rfl, hpost, hrest⟩
  refine chainDataBounded_of_sizes hc fun k a' hk => ?_
  by_cases hk' : k = mktKey
  · subst hk'
    obtain ⟨a'', h1, _, h3, _⟩ := hpost
    rw [h1] at hk
    cases hk
    exact ⟨a, ha, by rw [h3, hs]⟩
  · rw [hrest k hk'] at hk
    exact ⟨a', hk, rfl⟩



theorem cdb_update2 {c c' : Chain} (hc : ChainDataBounded c) {k1 k2 : Pubkey} {o1 o2 n1 n2 : ChainAcct}
    (h1 : c.accts k1 = some o1) (h2 : c.accts k2 = some o2)
    (g1 : c'.accts k1 = some n1) (g2 : c'.accts k2 = some n2)
    (s1 : n1.data.size = o1.data.size) (s2 : n2.data.size = o2.data.size)
    (frame : ∀ key, key ≠ k1 → key ≠ k2 → c'.accts key = c.accts key) : ChainDataBounded c' :=
  chainDataBounded_of_sizes hc fun k a' hk => by
    by_cases e1 : k = k1
    · subst e1; rw [g1] at hk; cases hk; exact ⟨o1, h1, s1⟩
    · by_cases e2 : k = k2
      · subst e2; rw [g2] at hk; cases hk; exact ⟨o2, h2, s2⟩
      · rw [frame k e1 e2] at hk; exact ⟨a', hk, rfl⟩

theorem cdb_update3 {c c' : Chain} (hc : ChainDataBounded c) {k1 k2 k3 : Pubkey}
    {o1 o2 o3 n1 n2 n3 : ChainAcct}
    (h1 : c.accts k1 = some o1) (h2 : c.accts k2 = some o2) (h3 : c.accts k3 = some o3)
    (g1 : c'.accts k1 = some n1) (g2 : c'.accts k2 = some n2) (g3 : c'.accts k3 = some n3)
    (s1 : n1.data.size = o1.data.size) (s2 : n2.data.size = o2.data.size)
    (s3 : n3.data.size = o3.data.size)
    (frame : ∀ key, key ≠ k1 → key ≠ k2 → key ≠ k3 → c'.accts key = c.accts key) :
    ChainDataBounded c' :=
  chainDataBounded_of_sizes hc fun k a' hk => by
    by_cases e1 : k = k1
    · subst e1; rw [g1] at hk; cases hk; exact ⟨o1, h1, s1⟩
    · by_cases e2 : k = k2
      · subst e2; rw [g2] at hk; cases hk; exact ⟨o2, h2, s2⟩
      · by_cases e3 : k = k3
        · subst e3; rw [g3] at hk; cases hk; exact ⟨o3, h3, s3⟩
        · rw [frame k e1 e2 e3] at hk; exact ⟨a', hk, rfl⟩

theorem step13
    (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (live : (Market.readBytes m.data).status = STATUS_ACTIVE ∨
      (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settled : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.entryK = (if l.side = SIDE_LONG then (Market.readBytes m.data).kLong
        else (Market.readBytes m.data).kShort) ∧ l.posPnl = 0)
    (zeroOi : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      (if l.side = SIDE_LONG then (Market.readBytes m.data).oiLong
        else (Market.readBytes m.data).oiShort) = 0)
    (rawFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.rawBasis.toNat ≤ (if l.side = SIDE_LONG then (Market.readBytes m.data).rawBasisLong
        else (Market.readBytes m.data).rawBasisShort).toNat)
    (legsLeft : 0 < (Market.readBytes m.data).activeLegs.toNat)
    (mmFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (imFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (lockFits : (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64) :
    ∃ c2, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c2 ∧
      ChainDataBounded c2 ∧ c2.slot = c.slot ∧
      let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (∃ d' m' f', c2.accts dexKey = some d' ∧ c2.accts mktKey = some m' ∧
        c2.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data =
          { closeM (Market.readBytes m.data) l.side l.rawBasis with
            activeLegs := (Market.readBytes m.data).activeLegs - 1 } ∧
        PortfolioHeader.readBytes f'.data =
          { h with totalMm := if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0
                   totalIm := if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0
                   capital := h.capital + l.lockedMm
                   totalLockedMm := h.totalLockedMm - l.lockedMm } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = Core.Kernels.Specs.zeroLeg ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → c2.accts key = c.accts key := by
  have hB : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] clearDeadIx :=
    bounds_of_cdb c _ _ hc (by simp [op17Metas]) (by decide)
  obtain ⟨t, hOk, hpost, hrest⟩ := op13_clearDeadLeg_constructive c pid dexKey mktKey pflKey d m f hB distinct hd hm hf owner size magic linked live idx idxLt first target settled zeroOi rawFits legsLeft mmFits imFits lockFits capFits
  refine ⟨commitTx c (op17Metas dexKey mktKey pflKey) [] t,
    ProgramAgaveTrace.single (agaveStep_of_dispatch_ok hB hOk (fun _ h => by cases h)), ?_, rfl, hpost, hrest⟩
  obtain ⟨d', m', f', hd', hm', hf', _, _, _, sd, sm, sf, _⟩ := hpost
  exact cdb_update3 hc hd hm hf hd' hm' hf' sd sm sf hrest

theorem step16
    (c : Chain) (pid dexKey mktKey : Pubkey) (d m : ChainAcct)
    (distinct : dexKey ≠ mktKey)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (do' : d.owner = pid) (mo : m.owner = pid)
    (ds : d.data.size = Dex.size.toNat) (ms : m.data.size = Market.size.toNat)
    (dm : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (mm : (Market.readBytes m.data).magic = MAGIC_MARKET)
    (linked : (Market.readBytes m.data).dex = dexKey)
    (wind : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (ol : (Market.readBytes m.data).oiLong = 0)
    (os : (Market.readBytes m.data).oiShort = 0)
    (rl : (Market.readBytes m.data).rawBasisLong = 0)
    (rs : (Market.readBytes m.data).rawBasisShort = 0)
    (flat : (Market.readBytes m.data).activeLegs = 0)
    (pnl : (Market.readBytes m.data).totalPosPnl ≠ 0)
    (hc : ChainDataBounded c) :
    ∃ c3, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c3 ∧
      ChainDataBounded c3 ∧ c3.slot = c.slot ∧
      (∀ key, key ≠ dexKey → key ≠ mktKey → c3.accts key = c.accts key) ∧
      ∃ d' m', c3.accts dexKey = some d' ∧ c3.accts mktKey = some m' ∧
        d'.owner = pid ∧ m'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data = { Market.readBytes m.data with
          status := STATUS_RESOLVED
          resolvedNum := min (Market.readBytes m.data).realizedPool (Market.readBytes m.data).totalPosPnl
          resolvedDen := (Market.readBytes m.data).totalPosPnl
          insFronted := 0 }
 := by
  have hB : AgaveTxBounds c (resolveMetas dexKey mktKey) [] resolveIx :=
    bounds_of_cdb c _ _ hc (by simp [resolveMetas]) (by decide)
  obtain ⟨t, hOk, hpost⟩ := op16_resolveMarket_constructive c pid dexKey mktKey d m distinct hd hm do' mo ds ms dm mm linked wind ol os rl rs flat pnl hB
  have hfr : ∀ key, key ≠ dexKey → key ≠ mktKey →
      (commitTx c (resolveMetas dexKey mktKey) [] t).accts key = c.accts key := by
    intro key h1 h2
    apply commitTx_not_writable_eq
    simp [resolveMetas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)]
  refine ⟨commitTx c (resolveMetas dexKey mktKey) [] t,
    ProgramAgaveTrace.single (agaveStep_of_dispatch_ok hB hOk (fun _ h => by cases h)), ?_, rfl, hfr, hpost⟩
  obtain ⟨d', m', hd', hm', _, _, sd, sm, _⟩ := hpost
  exact cdb_update2 hc hd hm hd' hm' sd sm hfr

theorem step17
    (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (resolved : (Market.readBytes m.data).status = STATUS_RESOLVED)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (den : (Market.readBytes m.data).resolvedDen ≠ 0)
    (payFits : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (payPool : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat ≤ (Market.readBytes m.data).realizedPool.toNat)
    (payResidual : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat ≤ (Dex.readBytes d.data).totalResidual.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (totalCapFits : (Dex.readBytes d.data).totalCapital.toNat +
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (pnlRemains : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat <
      (Market.readBytes m.data).totalPosPnl.toNat) :
    ∃ c4, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c4 ∧
      ChainDataBounded c4 ∧ c4.slot = c.slot ∧
      let pay : UInt64 := UInt64.ofNat ((portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat)
      (∃ d' m' f', c4.accts dexKey = some d' ∧ c4.accts mktKey = some m' ∧
        c4.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = { Dex.readBytes d.data with
          totalResidual := (Dex.readBytes d.data).totalResidual - pay
          totalCapital := (Dex.readBytes d.data).totalCapital + pay } ∧
        Market.readBytes m'.data = { Market.readBytes m.data with
          realizedPool := (Market.readBytes m.data).realizedPool - pay
          totalPosPnl := (Market.readBytes m.data).totalPosPnl -
            (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl } ∧
        PortfolioHeader.readBytes f'.data = { PortfolioHeader.readBytes f.data with
          capital := (PortfolioHeader.readBytes f.data).capital + pay } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          (if (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm = 0
            then Core.Kernels.Specs.zeroLeg
            else { portfolioLayout.readSlotBytes f.data idx.toNat with posPnl := 0 }) ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → c4.accts key = c.accts key
 := by
  have hB : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] op17Ix :=
    bounds_of_cdb c _ _ hc (by simp [op17Metas]) (by decide)
  obtain ⟨t, hOk, hpost, hrest⟩ := op17_claimResolved_constructive c pid dexKey mktKey pflKey d m f hB distinct hd hm hf owner size magic linked resolved idx idxLt first target den payFits payPool payResidual capFits totalCapFits pnlRemains
  refine ⟨commitTx c (op17Metas dexKey mktKey pflKey) [] t,
    ProgramAgaveTrace.single (agaveStep_of_dispatch_ok hB hOk (fun _ h => by cases h)), ?_, rfl, hpost, hrest⟩
  obtain ⟨d', m', f', hd', hm', hf', _, _, _, sd, sm, sf, _⟩ := hpost
  exact cdb_update3 hc hd hm hf hd' hm' hf' sd sm sf hrest

end Steps

/-- Market record right after `StartWindDown`. -/
def windM (M : Market) : Market := { M with status := STATUS_WINDDOWN }

/-- Market record right after `ClearDeadLeg` of leg `l` from market record `M1`. -/
def clearedM (M1 : Market) (l : Leg) : Market :=
  { closeM M1 l.side l.rawBasis with activeLegs := M1.activeLegs - 1 }

/-- Market record right after `ResolveMarket`. -/
def resolvedM (M : Market) : Market :=
  { M with status := STATUS_RESOLVED
           resolvedNum := min M.realizedPool M.totalPosPnl
           resolvedDen := M.totalPosPnl
           insFronted := 0 }

/-- Portfolio header after `ClearDeadLeg` of leg `l`. -/
def clearedH (h : PortfolioHeader) (l : Leg) : PortfolioHeader :=
  { h with totalMm := if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0
           totalIm := if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0
           capital := h.capital + l.lockedMm
           totalLockedMm := h.totalLockedMm - l.lockedMm }

theorem closeM_status (M : Market) (side : UInt8) (r : UInt64) :
    (closeM M side r).status = M.status := by unfold closeM; split <;> rfl
theorem closeM_oiLong (M : Market) (side : UInt8) (r : UInt64) :
    (closeM M side r).oiLong = M.oiLong := by unfold closeM; split <;> rfl
theorem closeM_oiShort (M : Market) (side : UInt8) (r : UInt64) :
    (closeM M side r).oiShort = M.oiShort := by unfold closeM; split <;> rfl
theorem closeM_dex (M : Market) (side : UInt8) (r : UInt64) :
    (closeM M side r).dex = M.dex := by unfold closeM; split <;> rfl
theorem closeM_magic (M : Market) (side : UInt8) (r : UInt64) :
    (closeM M side r).magic = M.magic := by unfold closeM; split <;> rfl
theorem closeM_marketId (M : Market) (side : UInt8) (r : UInt64) :
    (closeM M side r).marketId = M.marketId := by unfold closeM; split <;> rfl
theorem closeM_realizedPool (M : Market) (side : UInt8) (r : UInt64) :
    (closeM M side r).realizedPool = M.realizedPool := by unfold closeM; split <;> rfl
theorem closeM_totalPosPnl (M : Market) (side : UInt8) (r : UInt64) :
    (closeM M side r).totalPosPnl = M.totalPosPnl := by unfold closeM; split <;> rfl

theorem closeM_rawBasisLong_zero (M : Market) (side : UInt8) (r : UInt64)
    (hEq : r = (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort))
    (hOther : (if side = SIDE_LONG then M.rawBasisShort else M.rawBasisLong) = 0) :
    (closeM M side r).rawBasisLong = 0 := by
  unfold closeM
  by_cases h : side = SIDE_LONG
  · simp only [h, ↓reduceIte] at hEq ⊢
    rw [hEq]; exact UInt64.sub_self _
  · simp only [h, ↓reduceIte] at hOther ⊢
    exact hOther

theorem closeM_rawBasisShort_zero (M : Market) (side : UInt8) (r : UInt64)
    (hEq : r = (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort))
    (hOther : (if side = SIDE_LONG then M.rawBasisShort else M.rawBasisLong) = 0) :
    (closeM M side r).rawBasisShort = 0 := by
  unfold closeM
  by_cases h : side = SIDE_LONG
  · simp only [h, ↓reduceIte] at hOther ⊢
    exact hOther
  · simp only [h, ↓reduceIte] at hEq ⊢
    rw [hEq]; exact UInt64.sub_self _

theorem clearedM_magic (M1 : Market) (l : Leg) : (clearedM M1 l).magic = M1.magic :=
  closeM_magic M1 l.side l.rawBasis
theorem clearedM_marketId (M1 : Market) (l : Leg) : (clearedM M1 l).marketId = M1.marketId :=
  closeM_marketId M1 l.side l.rawBasis
theorem clearedM_realizedPool (M1 : Market) (l : Leg) :
    (clearedM M1 l).realizedPool = M1.realizedPool := closeM_realizedPool M1 l.side l.rawBasis
theorem clearedM_dex (M1 : Market) (l : Leg) : (clearedM M1 l).dex = M1.dex :=
  closeM_dex M1 l.side l.rawBasis
theorem clearedM_status (M1 : Market) (l : Leg) : (clearedM M1 l).status = M1.status :=
  closeM_status M1 l.side l.rawBasis
theorem clearedM_oiLong (M1 : Market) (l : Leg) : (clearedM M1 l).oiLong = M1.oiLong :=
  closeM_oiLong M1 l.side l.rawBasis
theorem clearedM_oiShort (M1 : Market) (l : Leg) : (clearedM M1 l).oiShort = M1.oiShort :=
  closeM_oiShort M1 l.side l.rawBasis
theorem clearedM_totalPosPnl (M1 : Market) (l : Leg) :
    (clearedM M1 l).totalPosPnl = M1.totalPosPnl :=
  closeM_totalPosPnl M1 l.side l.rawBasis
theorem clearedM_activeLegs (M1 : Market) (l : Leg) :
    (clearedM M1 l).activeLegs = M1.activeLegs - 1 := rfl
theorem clearedM_rawBasisLong (M1 : Market) (l : Leg)
    (hEq : l.rawBasis = (if l.side = SIDE_LONG then M1.rawBasisLong else M1.rawBasisShort))
    (hOther : (if l.side = SIDE_LONG then M1.rawBasisShort else M1.rawBasisLong) = 0) :
    (clearedM M1 l).rawBasisLong = 0 :=
  closeM_rawBasisLong_zero M1 l.side l.rawBasis hEq hOther
theorem clearedM_rawBasisShort (M1 : Market) (l : Leg)
    (hEq : l.rawBasis = (if l.side = SIDE_LONG then M1.rawBasisLong else M1.rawBasisShort))
    (hOther : (if l.side = SIDE_LONG then M1.rawBasisShort else M1.rawBasisLong) = 0) :
    (clearedM M1 l).rawBasisShort = 0 :=
  closeM_rawBasisShort_zero M1 l.side l.rawBasis hEq hOther

section Prefix
variable {isOffCurve : IsOffCurvePda}
  {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop} {matcherIxGuard : ByteArray → Prop}

/-- `StartWindDown → ClearDeadLeg → ResolveMarket` on one portfolio of an empty-OI market. -/
theorem prefixClear (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (active : (Market.readBytes m.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes m.data).lastOracleSlot.toNat +
      (Market.readBytes m.data).maxStaleness.toNat < c.slot.toNat)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settled : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.entryK = (if l.side = SIDE_LONG then (Market.readBytes m.data).kLong
        else (Market.readBytes m.data).kShort) ∧ l.posPnl = 0)
    (ol : (Market.readBytes m.data).oiLong = 0) (os : (Market.readBytes m.data).oiShort = 0)
    (rbEq : (portfolioLayout.readSlotBytes f.data idx.toNat).rawBasis =
      (if (portfolioLayout.readSlotBytes f.data idx.toNat).side = SIDE_LONG
        then (Market.readBytes m.data).rawBasisLong else (Market.readBytes m.data).rawBasisShort))
    (rbOther : (if (portfolioLayout.readSlotBytes f.data idx.toNat).side = SIDE_LONG
        then (Market.readBytes m.data).rawBasisShort else (Market.readBytes m.data).rawBasisLong) = 0)
    (legsOne : (Market.readBytes m.data).activeLegs = 1)
    (pnl : (Market.readBytes m.data).totalPosPnl ≠ 0)
    (mmFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (imFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (lockFits : (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64) :
    ∃ c3, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c3 ∧
      ChainDataBounded c3 ∧ c3.slot = c.slot ∧
      (∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → c3.accts key = c.accts key) ∧
      ∃ d' m' f', c3.accts dexKey = some d' ∧ c3.accts mktKey = some m' ∧
        c3.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data = resolvedM (clearedM (windM (Market.readBytes m.data))
          (portfolioLayout.readSlotBytes f.data idx.toNat)) ∧
        PortfolioHeader.readBytes f'.data =
          clearedH (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx.toNat) ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = Core.Kernels.Specs.zeroLeg ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) := by
  have hdm : dexKey ≠ mktKey := fun h => by simp [h] at distinct
  have hdf : dexKey ≠ pflKey := fun h => by simp [h] at distinct
  have hmf : mktKey ≠ pflKey := fun h => by simp [h] at distinct
  -- Op 14
  obtain ⟨c1, tr1, cdb1, sl1, ⟨a1, ha1, o1, s1, r1⟩, fr1⟩ :=
    step14 (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) c mktKey m hc hm owner.2.1 size.2.1 magic.2.1 active stale
  have e1 : Market.readBytes a1.data = windM (Market.readBytes m.data) := r1
  have hd1 : c1.accts dexKey = some d := by rw [fr1 _ hdm]; exact hd
  have hf1 : c1.accts pflKey = some f := by rw [fr1 _ hmf.symm]; exact hf
  -- Op 13
  obtain ⟨c2, tr2, cdb2, sl2, ⟨d2, m2, f2, hd2, hm2, hf2, od2, om2, of2, sd2, sm2, sf2, rd2, rm2,
      rf2, rz2, ro2⟩, fr2⟩ :=
    step13 (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) c1 pid dexKey mktKey pflKey d a1 f cdb1 distinct hd1 ha1 hf1
      ⟨owner.1, o1, owner.2.2⟩ ⟨size.1, s1, size.2.2⟩
      ⟨magic.1, by rw [e1]; exact magic.2.1, magic.2.2⟩
      ⟨by rw [e1]; exact linked.1, linked.2⟩
      (Or.inr (by rw [e1]; rfl)) idx idxLt (by rw [e1]; exact first) (by rw [e1]; exact target)
      (by rw [e1]; exact settled)
      (by
        have h1 := ol
        have h2 := os
        show (if (portfolioLayout.readSlotBytes f.data idx.toNat).side = SIDE_LONG
          then (Market.readBytes a1.data).oiLong else (Market.readBytes a1.data).oiShort) = 0
        rw [e1]
        split
        · exact h1
        · exact h2)
      (by
        show (portfolioLayout.readSlotBytes f.data idx.toNat).rawBasis.toNat ≤ _
        rw [e1]
        exact Nat.le_of_eq (congrArg UInt64.toNat rbEq))
      (by
        show 0 < (Market.readBytes a1.data).activeLegs.toNat
        rw [e1]
        change 0 < (Market.readBytes m.data).activeLegs.toNat
        rw [legsOne]; decide)
      (by rw [e1]; exact mmFits) (by rw [e1]; exact imFits) lockFits capFits
  have e2 : Market.readBytes m2.data =
      clearedM (windM (Market.readBytes m.data)) (portfolioLayout.readSlotBytes f.data idx.toNat) := by
    rw [rm2, e1]; rfl
  have hd2' : c2.accts dexKey = some d2 := hd2
  -- Op 16
  obtain ⟨c3, tr3, cdb3, sl3, fr3, d3, m3, hd3, hm3, od3, om3, sd3, sm3, rd3, rm3⟩ :=
    step16 (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) c2 pid dexKey mktKey d2 m2 hdm hd2 hm2 od2 om2
      (sd2.trans size.1) (sm2.trans s1)
      (by rw [rd2]; exact magic.1)
      (by rw [e2, clearedM_magic]; exact magic.2.1)
      (by rw [e2, clearedM_dex]; exact linked.1)
      (by rw [e2, clearedM_status]; rfl)
      (by rw [e2, clearedM_oiLong]; exact ol)
      (by rw [e2, clearedM_oiShort]; exact os)
      (by rw [e2]; exact clearedM_rawBasisLong _ _ rbEq rbOther)
      (by rw [e2]; exact clearedM_rawBasisShort _ _ rbEq rbOther)
      (by rw [e2, clearedM_activeLegs]; change (Market.readBytes m.data).activeLegs - 1 = 0
          rw [legsOne]; rfl)
      (by rw [e2, clearedM_totalPosPnl]; exact pnl)
      cdb2
  refine ⟨c3, ProgramAgaveTrace.trans tr1 (ProgramAgaveTrace.trans tr2 tr3), cdb3,
    sl3.trans (sl2.trans sl1), ?_, d3, m3, f2, hd3, hm3, ?_, od3, om3, of2, ?_, ?_, sf2, ?_, ?_,
    rf2, rz2, ro2⟩
  · intro key h1 h2 h3
    rw [fr3 key h1 h2, fr2 key h1 h2 h3, fr1 key h2]
  · rw [fr3 pflKey hdf.symm hmf.symm]
    exact hf2
  · rw [sd3, sd2]
  · rw [sm3, sm2, s1, size.2.1]
  · rw [rd3, rd2]
  · rw [rm3, e2]; rfl

/-- Claimable payout of leg `l` against resolved market record `M`. -/
def payOf (l : Leg) (M : Market) : Nat :=
  l.posPnl.toNat * M.resolvedNum.toNat / M.resolvedDen.toNat

/-- `StartWindDown → ResolveMarket → ClaimResolved` on an empty market with a flat claimant leg. -/
theorem prefixClaim (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (active : (Market.readBytes m.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes m.data).lastOracleSlot.toNat +
      (Market.readBytes m.data).maxStaleness.toNat < c.slot.toNat)
    (ol : (Market.readBytes m.data).oiLong = 0) (os : (Market.readBytes m.data).oiShort = 0)
    (rl : (Market.readBytes m.data).rawBasisLong = 0)
    (rs : (Market.readBytes m.data).rawBasisShort = 0)
    (flat : (Market.readBytes m.data).activeLegs = 0)
    (pnl : (Market.readBytes m.data).totalPosPnl ≠ 0)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (payFits : payOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (resolvedM (windM (Market.readBytes m.data))) < 2 ^ 64)
    (payPool : payOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (resolvedM (windM (Market.readBytes m.data))) ≤ (Market.readBytes m.data).realizedPool.toNat)
    (payResidual : payOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (resolvedM (windM (Market.readBytes m.data))) ≤ (Dex.readBytes d.data).totalResidual.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      payOf (portfolioLayout.readSlotBytes f.data idx.toNat)
        (resolvedM (windM (Market.readBytes m.data))) < 2 ^ 64)
    (totalCapFits : (Dex.readBytes d.data).totalCapital.toNat +
      payOf (portfolioLayout.readSlotBytes f.data idx.toNat)
        (resolvedM (windM (Market.readBytes m.data))) < 2 ^ 64)
    (pnlRemains : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat <
      (Market.readBytes m.data).totalPosPnl.toNat) :
    ∃ c4, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c4 ∧
      ChainDataBounded c4 ∧ c4.slot = c.slot ∧
      (∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → c4.accts key = c.accts key) ∧
      let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let M3 := resolvedM (windM (Market.readBytes m.data))
      let pay : UInt64 := UInt64.ofNat (payOf l M3)
      ∃ d' m' f', c4.accts dexKey = some d' ∧ c4.accts mktKey = some m' ∧
        c4.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = { Dex.readBytes d.data with
          totalResidual := (Dex.readBytes d.data).totalResidual - pay
          totalCapital := (Dex.readBytes d.data).totalCapital + pay } ∧
        Market.readBytes m'.data = { M3 with
          realizedPool := M3.realizedPool - pay
          totalPosPnl := M3.totalPosPnl - l.posPnl } ∧
        PortfolioHeader.readBytes f'.data = { PortfolioHeader.readBytes f.data with
          capital := (PortfolioHeader.readBytes f.data).capital + pay } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          (if l.lockedMm = 0 then Core.Kernels.Specs.zeroLeg else { l with posPnl := 0 }) ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) := by
  have hdm : dexKey ≠ mktKey := fun h => by simp [h] at distinct
  have hdf : dexKey ≠ pflKey := fun h => by simp [h] at distinct
  have hmf : mktKey ≠ pflKey := fun h => by simp [h] at distinct
  obtain ⟨c1, tr1, cdb1, sl1, ⟨a1, ha1, o1, s1, r1⟩, fr1⟩ :=
    step14 (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) c mktKey m hc hm owner.2.1 size.2.1 magic.2.1 active stale
  have e1 : Market.readBytes a1.data = windM (Market.readBytes m.data) := r1
  have hd1 : c1.accts dexKey = some d := by rw [fr1 _ hdm]; exact hd
  have hf1 : c1.accts pflKey = some f := by rw [fr1 _ hmf.symm]; exact hf
  obtain ⟨c2, tr2, cdb2, sl2, fr2, d2, m2, hd2, hm2, od2, om2, sd2, sm2, rd2, rm2⟩ :=
    step16 (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) c1 pid dexKey mktKey d a1 hdm hd1 ha1 owner.1 o1
      size.1 s1 magic.1 (by rw [e1]; exact magic.2.1) (by rw [e1]; exact linked.1)
      (by rw [e1]; rfl) (by rw [e1]; exact ol) (by rw [e1]; exact os)
      (by rw [e1]; exact rl) (by rw [e1]; exact rs) (by rw [e1]; exact flat)
      (by rw [e1]; exact pnl) cdb1
  have e2 : Market.readBytes m2.data = resolvedM (windM (Market.readBytes m.data)) := by
    rw [rm2, e1]; rfl
  have hf2 : c2.accts pflKey = some f := by rw [fr2 _ hdf.symm hmf.symm]; exact hf1
  obtain ⟨c4, tr4, cdb4, sl4, ⟨d4, m4, f4, hd4, hm4, hf4, od4, om4, of4, sd4, sm4, sf4, rd4, rm4,
      rf4, rz4, ro4⟩, fr4⟩ :=
    step17 (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) c2 pid dexKey mktKey pflKey d2 m2 f cdb2 distinct hd2 hm2 hf2
      ⟨od2, om2, owner.2.2⟩ ⟨sd2.trans size.1, sm2.trans (s1.trans rfl), size.2.2⟩
      ⟨by rw [rd2]; exact magic.1, by rw [e2]; exact magic.2.1, magic.2.2⟩
      ⟨by rw [e2]; exact linked.1, linked.2⟩ (by rw [e2]; rfl) idx idxLt
      (by rw [e2]; exact first) (by rw [e2]; exact target)
      (by rw [e2]; exact pnl)
      (by rw [e2]; exact payFits) (by rw [e2]; exact payPool)
      (by rw [e2, rd2]; exact payResidual) (by rw [e2]; exact capFits)
      (by rw [e2, rd2]; exact totalCapFits) (by rw [e2]; exact pnlRemains)
  refine ⟨c4, ProgramAgaveTrace.trans tr1 (ProgramAgaveTrace.trans tr2 tr4), cdb4,
    sl4.trans (sl2.trans sl1), ?_, d4, m4, f4, hd4, hm4, hf4, od4, om4, of4, ?_, ?_, sf4, ?_, ?_,
    ?_, rz4, ro4⟩
  · intro key h1 h2 h3
    rw [fr4 key h1 h2 h3, fr2 key h1 h2, fr1 key h2]
  · rw [sd4, sd2]
  · rw [sm4, sm2, s1, size.2.1]
  · rw [rd4, rd2, e2]; rfl
  · rw [rm4, e2]; rfl
  · rw [rf4, e2]; rfl

/-- Market record after wind-down, clearing leg `l`, and resolution. -/
def resolvedAfterClear (M : Market) (l : Leg) : Market := resolvedM (clearedM (windM M) l)

theorem resolvedAfterClear_magic (M : Market) (l : Leg) :
    (resolvedAfterClear M l).magic = M.magic := clearedM_magic _ _
theorem resolvedAfterClear_dex (M : Market) (l : Leg) :
    (resolvedAfterClear M l).dex = M.dex := clearedM_dex _ _
theorem resolvedAfterClear_marketId (M : Market) (l : Leg) :
    (resolvedAfterClear M l).marketId = M.marketId := clearedM_marketId _ _
theorem resolvedAfterClear_realizedPool (M : Market) (l : Leg) :
    (resolvedAfterClear M l).realizedPool = M.realizedPool := clearedM_realizedPool _ _
theorem resolvedAfterClear_den (M : Market) (l : Leg) :
    (resolvedAfterClear M l).resolvedDen = M.totalPosPnl := clearedM_totalPosPnl _ _
theorem resolvedAfterClear_totalPosPnl (M : Market) (l : Leg) :
    (resolvedAfterClear M l).totalPosPnl = M.totalPosPnl := clearedM_totalPosPnl _ _

/-- `StartWindDown → ClearDeadLeg (A) → ResolveMarket → ClaimResolved (B)`. -/
theorem prefixFull (c : Chain) (pid dexKey mktKey pflA pflB : Pubkey) (d m fA fB : ChainAcct)
    (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflA, pflB].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hA : c.accts pflA = some fA) (hB : c.accts pflB = some fB)
    (owner : d.owner = pid ∧ m.owner = pid ∧ fA.owner = pid ∧ fB.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      fA.data.size = portfolioLayout.totalSize.toNat ∧ fB.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes fA.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes fB.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fA.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fB.data).dex = dexKey)
    (active : (Market.readBytes m.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes m.data).lastOracleSlot.toNat +
      (Market.readBytes m.data).maxStaleness.toNat < c.slot.toNat)
    (idxA : UInt64) (idxALt : idxA.toNat < 8)
    (firstA : ∀ j < idxA.toNat, let l := portfolioLayout.readSlotBytes fA.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (targetA : let l := portfolioLayout.readSlotBytes fA.data idxA.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settledA : let l := portfolioLayout.readSlotBytes fA.data idxA.toNat
      l.entryK = (if l.side = SIDE_LONG then (Market.readBytes m.data).kLong
        else (Market.readBytes m.data).kShort) ∧ l.posPnl = 0)
    (ol : (Market.readBytes m.data).oiLong = 0) (os : (Market.readBytes m.data).oiShort = 0)
    (rbEq : (portfolioLayout.readSlotBytes fA.data idxA.toNat).rawBasis =
      (if (portfolioLayout.readSlotBytes fA.data idxA.toNat).side = SIDE_LONG
        then (Market.readBytes m.data).rawBasisLong else (Market.readBytes m.data).rawBasisShort))
    (rbOther : (if (portfolioLayout.readSlotBytes fA.data idxA.toNat).side = SIDE_LONG
        then (Market.readBytes m.data).rawBasisShort else (Market.readBytes m.data).rawBasisLong) = 0)
    (legsOne : (Market.readBytes m.data).activeLegs = 1)
    (pnl : (Market.readBytes m.data).totalPosPnl ≠ 0)
    (mmFits : let l := portfolioLayout.readSlotBytes fA.data idxA.toNat
      let h := PortfolioHeader.readBytes fA.data
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (imFits : let l := portfolioLayout.readSlotBytes fA.data idxA.toNat
      let h := PortfolioHeader.readBytes fA.data
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (lockFits : (portfolioLayout.readSlotBytes fA.data idxA.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes fA.data).totalLockedMm.toNat)
    (capFitsA : (PortfolioHeader.readBytes fA.data).capital.toNat +
      (PortfolioHeader.readBytes fA.data).totalLockedMm.toNat < 2 ^ 64)
    (idxB : UInt64) (idxBLt : idxB.toNat < 8)
    (firstB : ∀ j < idxB.toNat, let l := portfolioLayout.readSlotBytes fB.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (targetB : let l := portfolioLayout.readSlotBytes fB.data idxB.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (payFits : payOf (portfolioLayout.readSlotBytes fB.data idxB.toNat)
      (resolvedAfterClear (Market.readBytes m.data) (portfolioLayout.readSlotBytes fA.data idxA.toNat)) < 2 ^ 64)
    (payPool : payOf (portfolioLayout.readSlotBytes fB.data idxB.toNat)
      (resolvedAfterClear (Market.readBytes m.data) (portfolioLayout.readSlotBytes fA.data idxA.toNat)) ≤
        (Market.readBytes m.data).realizedPool.toNat)
    (payResidual : payOf (portfolioLayout.readSlotBytes fB.data idxB.toNat)
      (resolvedAfterClear (Market.readBytes m.data) (portfolioLayout.readSlotBytes fA.data idxA.toNat)) ≤
        (Dex.readBytes d.data).totalResidual.toNat)
    (capFitsB : (PortfolioHeader.readBytes fB.data).capital.toNat +
      payOf (portfolioLayout.readSlotBytes fB.data idxB.toNat)
        (resolvedAfterClear (Market.readBytes m.data) (portfolioLayout.readSlotBytes fA.data idxA.toNat)) < 2 ^ 64)
    (totalCapFits : (Dex.readBytes d.data).totalCapital.toNat +
      payOf (portfolioLayout.readSlotBytes fB.data idxB.toNat)
        (resolvedAfterClear (Market.readBytes m.data) (portfolioLayout.readSlotBytes fA.data idxA.toNat)) < 2 ^ 64)
    (pnlRemains : (portfolioLayout.readSlotBytes fB.data idxB.toNat).posPnl.toNat <
      (Market.readBytes m.data).totalPosPnl.toNat) :
    ∃ c4, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c4 ∧
      ChainDataBounded c4 ∧ c4.slot = c.slot ∧
      (∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflA → key ≠ pflB → c4.accts key = c.accts key) ∧
      let lA := portfolioLayout.readSlotBytes fA.data idxA.toNat
      let lB := portfolioLayout.readSlotBytes fB.data idxB.toNat
      let M3 := resolvedAfterClear (Market.readBytes m.data) lA
      let pay : UInt64 := UInt64.ofNat (payOf lB M3)
      ∃ d' m' a' b', c4.accts dexKey = some d' ∧ c4.accts mktKey = some m' ∧
        c4.accts pflA = some a' ∧ c4.accts pflB = some b' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ a'.owner = pid ∧ b'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        a'.data.size = fA.data.size ∧ b'.data.size = fB.data.size ∧
        Dex.readBytes d'.data = { Dex.readBytes d.data with
          totalResidual := (Dex.readBytes d.data).totalResidual - pay
          totalCapital := (Dex.readBytes d.data).totalCapital + pay } ∧
        Market.readBytes m'.data = { M3 with
          realizedPool := M3.realizedPool - pay
          totalPosPnl := M3.totalPosPnl - lB.posPnl } ∧
        PortfolioHeader.readBytes a'.data =
          clearedH (PortfolioHeader.readBytes fA.data) lA ∧
        portfolioLayout.readSlotBytes a'.data idxA.toNat = Core.Kernels.Specs.zeroLeg ∧
        (∀ j, j < 8 → j ≠ idxA.toNat →
          portfolioLayout.readSlotBytes a'.data j = portfolioLayout.readSlotBytes fA.data j) ∧
        PortfolioHeader.readBytes b'.data = { PortfolioHeader.readBytes fB.data with
          capital := (PortfolioHeader.readBytes fB.data).capital + pay } ∧
        portfolioLayout.readSlotBytes b'.data idxB.toNat =
          (if lB.lockedMm = 0 then Core.Kernels.Specs.zeroLeg else { lB with posPnl := 0 }) ∧
        (∀ j, j < 8 → j ≠ idxB.toNat →
          portfolioLayout.readSlotBytes b'.data j = portfolioLayout.readSlotBytes fB.data j) := by
  have hdm : dexKey ≠ mktKey := fun h => by simp [h] at distinct
  have hdA : dexKey ≠ pflA := fun h => by simp [h] at distinct
  have hdB : dexKey ≠ pflB := fun h => by simp [h] at distinct
  have hmA : mktKey ≠ pflA := fun h => by simp [h] at distinct
  have hmB : mktKey ≠ pflB := fun h => by simp [h] at distinct
  have hAB : pflA ≠ pflB := fun h => by simp [h] at distinct
  have distA : [dexKey, mktKey, pflA].Nodup := by simp [hdm, hdA, hmA]
  have distB : [dexKey, mktKey, pflB].Nodup := by simp [hdm, hdB, hmB]
  -- Op 14, Op 13 (A), Op 16 exactly as in `prefixClear`
  obtain ⟨c3, tr3, cdb3, sl3, fr3, d3, m3, a3, hd3, hm3, ha3, od3, om3, oa3, sd3, sm3, sa3, rd3, rm3,
      ra3, rz3, ro3⟩ :=
    prefixClear (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) c pid dexKey mktKey pflA d m fA hc distA hd hm hA
      ⟨owner.1, owner.2.1, owner.2.2.1⟩ ⟨size.1, size.2.1, size.2.2.1⟩
      ⟨magic.1, magic.2.1, magic.2.2.1⟩ ⟨linked.1, linked.2.1⟩ active stale idxA idxALt firstA
      targetA settledA ol os rbEq rbOther legsOne pnl mmFits imFits lockFits capFitsA
  have e3 : Market.readBytes m3.data =
      resolvedAfterClear (Market.readBytes m.data) (portfolioLayout.readSlotBytes fA.data idxA.toNat) :=
    rm3
  have hB3 : c3.accts pflB = some fB := by rw [fr3 _ hdB.symm hmB.symm hAB.symm]; exact hB
  -- Op 17 (B)
  obtain ⟨c4, tr4, cdb4, sl4, ⟨d4, m4, b4, hd4, hm4, hb4, od4, om4, ob4, sd4, sm4, sb4, rd4, rm4,
      rb4, rz4, ro4⟩, fr4⟩ :=
    step17 (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) c3 pid dexKey mktKey pflB d3 m3 fB cdb3 distB hd3 hm3 hB3
      ⟨od3, om3, owner.2.2.2⟩ ⟨sd3.trans size.1, sm3.trans size.2.1, size.2.2.2⟩
      ⟨by rw [rd3]; exact magic.1, by rw [e3, resolvedAfterClear_magic]; exact magic.2.1, magic.2.2.2⟩
      ⟨by rw [e3, resolvedAfterClear_dex]; exact linked.1, linked.2.2⟩ (by rw [e3]; rfl) idxB idxBLt
      (by rw [e3, resolvedAfterClear_marketId]; exact firstB)
      (by rw [e3, resolvedAfterClear_marketId]; exact targetB)
      (by rw [e3, resolvedAfterClear_den]; exact pnl)
      (by rw [e3]; exact payFits) (by rw [e3, resolvedAfterClear_realizedPool]; exact payPool)
      (by rw [e3, rd3]; exact payResidual) (by rw [e3]; exact capFitsB)
      (by rw [e3, rd3]; exact totalCapFits) (by rw [e3, resolvedAfterClear_totalPosPnl]; exact pnlRemains)
  have ha4 : c4.accts pflA = some a3 := by rw [fr4 _ hdA.symm hmA.symm hAB]; exact ha3
  refine ⟨c4, ProgramAgaveTrace.trans tr3 tr4, cdb4, sl4.trans sl3, ?_, d4, m4, a3, b4, hd4, hm4,
    ha4, hb4, od4, om4, oa3, ob4, ?_, ?_, sa3, sb4, ?_, ?_, ra3, rz3, ro3, ?_, rz4, ro4⟩
  · intro key h1 h2 h3 h4
    rw [fr4 key h1 h2 h4, fr3 key h1 h2 h3]
  · rw [sd4, sd3]
  · rw [sm4, sm3]
  · rw [rd4, rd3, e3]; rfl
  · rw [rm4, e3]; rfl
  · rw [rb4, e3]; rfl

/-- SPL-side and instruction facts for `Op 7` (withdraw), collected once. -/
def WithdrawSplFacts (pid dexKey mintKey vaultKey tokKey : Pubkey)
    (d dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64) : Prop :=
  (byteArrayRead ix 0 = IxOp.withdrawCollateral ∧ 9 ≤ ix.size ∧ ix.size ≤ 1232 ∧
    byteArrayReadU64 ix 1 = amount ∧ 0 < amount.toNat) ∧
  tokKey = splTokenProgId ∧
  (Dex.readBytes d.data).quoteMint = mintKey ∧
  (Dex.readBytes d.data).vaultPda = vaultKey ∧
  amount.toNat ≤ (Dex.readBytes d.data).vaultBalance.toNat ∧
  (vlt.owner = splTokenProgId ∧ mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId) ∧
  (vlt.data.size = 165 ∧ mnt.data.size = 82 ∧ dst.data.size = 165) ∧
  byteArrayRead mnt.data 45 = 1 ∧
  byteArrayRead mnt.data 44 = (Dex.readBytes d.data).decimals ∧
  byteArrayRead vlt.data 108 = 1 ∧ byteArrayRead dst.data 108 = 1 ∧
  byteArrayReadPubkey vlt.data 0 = mintKey ∧ byteArrayReadPubkey dst.data 0 = mintKey ∧
  byteArrayReadU32 vlt.data 109 = 0 ∧ byteArrayReadU32 dst.data 109 = 0 ∧
  byteArrayReadPubkey vlt.data 32 = vaultKey ∧
  amount.toNat ≤ vlt.splAmount.toNat ∧
  dst.splAmount.toNat + amount.toNat < 2 ^ 64 ∧
  pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey (Dex.readBytes d.data).vaultBump)
    (pubkeyToBytes pid) = pubkeyToBytes vaultKey ∧
  ConcreteIsOffCurvePda vaultKey

theorem constructive_outage_exit_clear_to_withdraw
    (c : Chain) (pid dexKey mktKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (d m f dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64)
    (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (pflOwner : (PortfolioHeader.readBytes f.data).owner = ownerKey)
    (active : (Market.readBytes m.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes m.data).lastOracleSlot.toNat +
      (Market.readBytes m.data).maxStaleness.toNat < c.slot.toNat)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settled : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.entryK = (if l.side = SIDE_LONG then (Market.readBytes m.data).kLong
        else (Market.readBytes m.data).kShort) ∧ l.posPnl = 0)
    (ol : (Market.readBytes m.data).oiLong = 0) (os : (Market.readBytes m.data).oiShort = 0)
    (rbEq : (portfolioLayout.readSlotBytes f.data idx.toNat).rawBasis =
      (if (portfolioLayout.readSlotBytes f.data idx.toNat).side = SIDE_LONG
        then (Market.readBytes m.data).rawBasisLong else (Market.readBytes m.data).rawBasisShort))
    (rbOther : (if (portfolioLayout.readSlotBytes f.data idx.toNat).side = SIDE_LONG
        then (Market.readBytes m.data).rawBasisShort else (Market.readBytes m.data).rawBasisLong) = 0)
    (legsOne : (Market.readBytes m.data).activeLegs = 1)
    (pnl : (Market.readBytes m.data).totalPosPnl ≠ 0)
    (mmFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (imFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (lockFits : (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64)
    (otherFlat : ∀ j : UInt64, j.toNat < 8 → j ≠ idx →
      (portfolioLayout.readSlotBytes f.data j.toNat).active = 0 ∨
      (portfolioLayout.readSlotBytes f.data j.toNat).side = SIDE_FLAT)
    (spl : WithdrawSplFacts pid dexKey mintKey vaultKey tokKey d dst mnt vlt ix amount)
    (hSign : allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey)
    (totCapGe : amount.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat)
    (capGe : amount.toNat ≤ (clearedH (PortfolioHeader.readBytes f.data)
      (portfolioLayout.readSlotBytes f.data idx.toNat)).capital.toNat)
    (noOv : ((clearedH (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data idx.toNat)).capital.toNat - amount.toNat) +
      (clearedH (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data idx.toNat)).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (clearedH (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data idx.toNat)).totalIm.toNat ≤
      ((clearedH (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data idx.toNat)).capital.toNat - amount.toNat) +
      (clearedH (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data idx.toNat)).totalLockedMm.toNat) :
    ∃ cPre t, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cPre ∧
      Core.dispatch ACC_MEM_LO (serializeTx cPre
        (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] ix pid) =
        .ok () t ∧
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c
        (commitTx cPre (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey)
          [ownerKey] t) ∧
      let post := commitTx cPre (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey)
        [ownerKey] t
      ∃ m' d' f' vlt' dst', post.accts mktKey = some m' ∧ post.accts dexKey = some d' ∧
        post.accts pflKey = some f' ∧ post.accts vaultKey = some vlt' ∧
        post.accts destKey = some dst' ∧
        Market.readBytes m'.data = resolvedM (clearedM (windM (Market.readBytes m.data))
          (portfolioLayout.readSlotBytes f.data idx.toNat)) ∧
        (Dex.readBytes d'.data).totalCapital = (Dex.readBytes d.data).totalCapital - amount ∧
        (PortfolioHeader.readBytes f'.data).capital =
          (clearedH (PortfolioHeader.readBytes f.data)
            (portfolioLayout.readSlotBytes f.data idx.toNat)).capital - amount ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  have nd := distinct
  have n : ∀ {a b : Pubkey}, ([a, b].Nodup → a ≠ b) := fun h => by
    intro e; subst e; simp at h
  have dist3 : [dexKey, mktKey, pflKey].Nodup := distinct.sublist (by simp)
  have dist7 : [dexKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup :=
    distinct.sublist (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _)))
  have ne : ∀ k, k ∈ [ownerKey, destKey, mintKey, vaultKey, tokKey] →
      k ≠ dexKey ∧ k ≠ mktKey ∧ k ≠ pflKey := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false,
      List.nodup_nil, and_true] at nd
    obtain ⟨⟨_, _, a4, a5, a6, a7, a8⟩, ⟨_, b3, b4, b5, b6, b7⟩, ⟨c4, c5, c6, c7, c8⟩, _⟩ := nd
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Ne.symm a4, Ne.symm b3, Ne.symm c4⟩
    · exact ⟨Ne.symm a5, Ne.symm b4, Ne.symm c5⟩
    · exact ⟨Ne.symm a6, Ne.symm b5, Ne.symm c6⟩
    · exact ⟨Ne.symm a7, Ne.symm b6, Ne.symm c7⟩
    · exact ⟨Ne.symm a8, Ne.symm b7, Ne.symm c8⟩
  obtain ⟨c3, tr3, cdb3, sl3, fr3, d3, m3, f3, hd3, hm3, hf3, od3, om3, of3, sd3, sm3, sf3, rd3, rm3,
      rf3, rz3, ro3⟩ :=
    prefixClear (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) c pid dexKey mktKey pflKey d m f hc dist3 hd hm hf owner
      size magic linked active stale idx idxLt first target settled ol os rbEq rbOther legsOne pnl
      mmFits imFits lockFits capFits
  have fr : ∀ k, k ∈ [ownerKey, destKey, mintKey, vaultKey, tokKey] → c3.accts k = c.accts k :=
    fun k hk => by
      obtain ⟨h1, h2, h3⟩ := ne k hk
      exact fr3 k h1 h2 h3
  have hdst3 : c3.accts destKey = some dst := by rw [fr destKey (by simp)]; exact hdst
  have hmnt3 : c3.accts mintKey = some mnt := by rw [fr mintKey (by simp)]; exact hmnt
  have hvlt3 : c3.accts vaultKey = some vlt := by rw [fr vaultKey (by simp)]; exact hvlt
  obtain ⟨⟨ixOp, ixLen, ixSz, ixAmt, amtPos⟩, tokId, dexMint, dexVault, vaultBalGe, splOwn,
    splSz, mintInit, mintDec, vaultSt, destSt, vaultMint, destMint, vaultNN, destNN, vaultAuth,
    splBal, splNoOv, pda, offCurve⟩ := spl
  have hB : AgaveTxBounds c3 (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey)
      [ownerKey] ix :=
    agaveTxBounds_of_chainDataBounded c3 _ [ownerKey] ix cdb3 (by simp only [withdrawMetas, List.length_cons, List.length_nil]; decide) ixSz
  obtain ⟨t, hOk, -, fr7, post7⟩ := op7_withdraw_constructive c3 pid dexKey pflKey ownerKey destKey mintKey vaultKey
    tokKey d3 f3 dst mnt vlt ix amount hB dist7 hd3 hf3 hdst3 hmnt3 hvlt3 ixOp ixLen ixAmt amtPos
    ⟨od3, of3⟩ ⟨sd3.trans size.1, sf3.trans size.2.2⟩
    ⟨by rw [rd3]; exact magic.1, by rw [rf3]; exact magic.2.2⟩
    ⟨by rw [rf3]; exact linked.2, by rw [rf3]; exact pflOwner⟩ tokId
    (by rw [rd3]; exact dexMint) (by rw [rd3]; exact dexVault)
    (by
      intro j hj
      by_cases hji : j = idx
      · subst hji; exact Or.inl (by rw [rz3]; rfl)
      · have hne : j.toNat ≠ idx.toNat := fun e => hji (UInt64.toNat_inj.mp e)
        rw [ro3 j.toNat hj hne]; exact otherFlat j hj hji)
    (by rw [rf3]; exact capGe) (by rw [rf3]; exact noOv) (by rw [rf3]; exact imOk)
    (by rw [rd3]; exact totCapGe) (by rw [rd3]; exact vaultBalGe) splOwn splSz mintInit
    (by rw [rd3]; exact mintDec) vaultSt destSt vaultMint destMint vaultNN destNN vaultAuth splBal
    splNoOv (by rw [rd3]; exact pda) offCurve
  have step := agaveStep_of_dispatch_ok (isOffCurve := isOffCurve) (isProgPda := isProgPda)
    (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
    (matcherIxGuard := matcherIxGuard) hB hOk
    (fun k hk => by rw [List.mem_singleton] at hk; subst hk; exact hSign)
  obtain ⟨d', f', vlt', dst', hd', hf', hv', hs', -, -, -, -, -, -, -, -, tc, -, cap, va, da⟩ := post7
  have hdm : dexKey ≠ mktKey := fun h => by simp [h] at dist3
  have hmf : mktKey ≠ pflKey := fun h => by simp [h] at dist3
  refine ⟨c3, t, tr3, hOk, ProgramAgaveTrace.trans tr3 (ProgramAgaveTrace.single step), m3, d', f',
    vlt', dst', ?_, hd', hf', hv', hs', ?_, ?_, ?_, va, da⟩
  · rw [fr7 mktKey hdm.symm hmf (ne destKey (by simp)).2.1.symm (ne vaultKey (by simp)).2.1.symm]; exact hm3
  · rw [rm3]
  · rw [tc, rd3]
  · rw [cap, rf3]

theorem leg_side_posPnl_zero (l : Leg) (h : l.side = SIDE_FLAT) :
    ({ l with posPnl := 0 } : Leg).side = SIDE_FLAT := h

theorem constructive_outage_exit_claim_to_withdraw
    (c : Chain) (pid dexKey mktKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (d m f dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64)
    (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (pflOwner : (PortfolioHeader.readBytes f.data).owner = ownerKey)
    (active : (Market.readBytes m.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes m.data).lastOracleSlot.toNat +
      (Market.readBytes m.data).maxStaleness.toNat < c.slot.toNat)
    (ol : (Market.readBytes m.data).oiLong = 0) (os : (Market.readBytes m.data).oiShort = 0)
    (rl : (Market.readBytes m.data).rawBasisLong = 0)
    (rs : (Market.readBytes m.data).rawBasisShort = 0)
    (flat : (Market.readBytes m.data).activeLegs = 0)
    (pnl : (Market.readBytes m.data).totalPosPnl ≠ 0)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (payFits : payOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (resolvedM (windM (Market.readBytes m.data))) < 2 ^ 64)
    (payPool : payOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (resolvedM (windM (Market.readBytes m.data))) ≤ (Market.readBytes m.data).realizedPool.toNat)
    (payResidual : payOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (resolvedM (windM (Market.readBytes m.data))) ≤ (Dex.readBytes d.data).totalResidual.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      payOf (portfolioLayout.readSlotBytes f.data idx.toNat)
        (resolvedM (windM (Market.readBytes m.data))) < 2 ^ 64)
    (totalCapFits : (Dex.readBytes d.data).totalCapital.toNat +
      payOf (portfolioLayout.readSlotBytes f.data idx.toNat)
        (resolvedM (windM (Market.readBytes m.data))) < 2 ^ 64)
    (pnlRemains : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat <
      (Market.readBytes m.data).totalPosPnl.toNat)
    (otherFlat : ∀ j : UInt64, j.toNat < 8 → j ≠ idx →
      (portfolioLayout.readSlotBytes f.data j.toNat).active = 0 ∨
      (portfolioLayout.readSlotBytes f.data j.toNat).side = SIDE_FLAT)
    (spl : WithdrawSplFacts pid dexKey mintKey vaultKey tokKey d dst mnt vlt ix amount)
    (hSign : allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey)
    (totCapGe : amount.toNat ≤ ((Dex.readBytes d.data).totalCapital +
      UInt64.ofNat (payOf (portfolioLayout.readSlotBytes f.data idx.toNat)
        (resolvedM (windM (Market.readBytes m.data))))).toNat)
    (capGe : amount.toNat ≤ ((PortfolioHeader.readBytes f.data).capital +
      UInt64.ofNat (payOf (portfolioLayout.readSlotBytes f.data idx.toNat)
        (resolvedM (windM (Market.readBytes m.data))))).toNat)
    (noOv : (((PortfolioHeader.readBytes f.data).capital +
        UInt64.ofNat (payOf (portfolioLayout.readSlotBytes f.data idx.toNat)
          (resolvedM (windM (Market.readBytes m.data))))).toNat - amount.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (PortfolioHeader.readBytes f.data).totalIm.toNat ≤
      (((PortfolioHeader.readBytes f.data).capital +
        UInt64.ofNat (payOf (portfolioLayout.readSlotBytes f.data idx.toNat)
          (resolvedM (windM (Market.readBytes m.data))))).toNat - amount.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat) :
    let l := portfolioLayout.readSlotBytes f.data idx.toNat
    let M3 := resolvedM (windM (Market.readBytes m.data))
    let pay : UInt64 := UInt64.ofNat (payOf l M3)
    ∃ cPre t, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cPre ∧
      Core.dispatch ACC_MEM_LO (serializeTx cPre
        (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] ix pid) =
        .ok () t ∧
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c
        (commitTx cPre (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey)
          [ownerKey] t) ∧
      let post := commitTx cPre (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey)
        [ownerKey] t
      ∃ m' d' f' vlt' dst', post.accts mktKey = some m' ∧ post.accts dexKey = some d' ∧
        post.accts pflKey = some f' ∧ post.accts vaultKey = some vlt' ∧
        post.accts destKey = some dst' ∧
        Market.readBytes m'.data = { M3 with realizedPool := (M3.realizedPool - pay), totalPosPnl := (M3.totalPosPnl - l.posPnl) } ∧
        (Dex.readBytes d'.data).totalCapital = ((Dex.readBytes d.data).totalCapital + pay) - amount ∧
        (PortfolioHeader.readBytes f'.data).capital =
          ((PortfolioHeader.readBytes f.data).capital + pay) - amount ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  have nd := distinct
  have dist3 : [dexKey, mktKey, pflKey].Nodup := distinct.sublist (by simp)
  have dist7 : [dexKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup :=
    distinct.sublist (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _)))
  have ne : ∀ k, k ∈ [ownerKey, destKey, mintKey, vaultKey, tokKey] →
      k ≠ dexKey ∧ k ≠ mktKey ∧ k ≠ pflKey := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false,
      List.nodup_nil, and_true] at nd
    obtain ⟨⟨_, _, a4, a5, a6, a7, a8⟩, ⟨_, b3, b4, b5, b6, b7⟩, ⟨c4, c5, c6, c7, c8⟩, _⟩ := nd
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Ne.symm a4, Ne.symm b3, Ne.symm c4⟩
    · exact ⟨Ne.symm a5, Ne.symm b4, Ne.symm c5⟩
    · exact ⟨Ne.symm a6, Ne.symm b5, Ne.symm c6⟩
    · exact ⟨Ne.symm a7, Ne.symm b6, Ne.symm c7⟩
    · exact ⟨Ne.symm a8, Ne.symm b7, Ne.symm c8⟩
  obtain ⟨c3, tr3, cdb3, sl3, fr3, hc3⟩ :=
    prefixClaim (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) c pid dexKey mktKey pflKey d m f hc dist3 hd hm hf owner
      size magic linked active stale ol os rl rs flat pnl idx idxLt first target payFits payPool
      payResidual capFits totalCapFits pnlRemains
  obtain ⟨d3, m3, f3, hd3, hm3, hf3, od3, om3, of3, sd3, sm3, sf3, rd3, rm3, rf3, rz3, ro3⟩ := hc3
  have fr : ∀ k, k ∈ [ownerKey, destKey, mintKey, vaultKey, tokKey] → c3.accts k = c.accts k :=
    fun k hk => by
      obtain ⟨h1, h2, h3⟩ := ne k hk
      exact fr3 k h1 h2 h3
  have hdst3 : c3.accts destKey = some dst := by rw [fr destKey (by simp)]; exact hdst
  have hmnt3 : c3.accts mintKey = some mnt := by rw [fr mintKey (by simp)]; exact hmnt
  have hvlt3 : c3.accts vaultKey = some vlt := by rw [fr vaultKey (by simp)]; exact hvlt
  obtain ⟨⟨ixOp, ixLen, ixSz, ixAmt, amtPos⟩, tokId, dexMint, dexVault, vaultBalGe, splOwn,
    splSz, mintInit, mintDec, vaultSt, destSt, vaultMint, destMint, vaultNN, destNN, vaultAuth,
    splBal, splNoOv, pda, offCurve⟩ := spl
  have hB : AgaveTxBounds c3 (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey)
      [ownerKey] ix :=
    agaveTxBounds_of_chainDataBounded c3 _ [ownerKey] ix cdb3
      (by simp only [withdrawMetas, List.length_cons, List.length_nil]; decide) ixSz
  obtain ⟨t, hOk, -, fr7, post7⟩ := op7_withdraw_constructive c3 pid dexKey pflKey ownerKey destKey mintKey vaultKey
    tokKey d3 f3 dst mnt vlt ix amount hB dist7 hd3 hf3 hdst3 hmnt3 hvlt3 ixOp ixLen ixAmt amtPos
    ⟨od3, of3⟩ ⟨sd3.trans size.1, sf3.trans size.2.2⟩
    ⟨by rw [rd3]; exact magic.1, by rw [rf3]; exact magic.2.2⟩
    ⟨by rw [rf3]; exact linked.2, by rw [rf3]; exact pflOwner⟩ tokId
    (by rw [rd3]; exact dexMint) (by rw [rd3]; exact dexVault)
    (by
      intro j hj
      by_cases hji : j = idx
      · subst hji
        have hside : (portfolioLayout.readSlotBytes f.data j.toNat).side = SIDE_FLAT :=
          target.2.2.2.1
        rw [rz3]
        split
        · exact Or.inl rfl
        · exact Or.inr (leg_side_posPnl_zero _ hside)
      · have hne : j.toNat ≠ idx.toNat := fun e => hji (UInt64.toNat_inj.mp e)
        rw [ro3 j.toNat hj hne]; exact otherFlat j hj hji)
    (by rw [rf3]; exact capGe) (by rw [rf3]; exact noOv) (by rw [rf3]; exact imOk)
    (by rw [rd3]; exact totCapGe) (by rw [rd3]; exact vaultBalGe) splOwn splSz mintInit
    (by rw [rd3]; exact mintDec) vaultSt destSt vaultMint destMint vaultNN destNN vaultAuth splBal
    splNoOv (by rw [rd3]; exact pda) offCurve
  have step := agaveStep_of_dispatch_ok (isOffCurve := isOffCurve) (isProgPda := isProgPda)
    (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
    (matcherIxGuard := matcherIxGuard) hB hOk
    (fun k hk => by rw [List.mem_singleton] at hk; subst hk; exact hSign)
  obtain ⟨d', f', vlt', dst', hd', hf', hv', hs', -, -, -, -, -, -, -, -, tc, -, cap, va, da⟩ := post7
  have hdm : dexKey ≠ mktKey := fun h => by simp [h] at dist3
  have hmf : mktKey ≠ pflKey := fun h => by simp [h] at dist3
  refine ⟨c3, t, tr3, hOk, ProgramAgaveTrace.trans tr3 (ProgramAgaveTrace.single step), m3, d', f',
    vlt', dst', ?_, hd', hf', hv', hs', ?_, ?_, ?_, va, da⟩
  · rw [fr7 mktKey hdm.symm hmf (ne destKey (by simp)).2.1.symm (ne vaultKey (by simp)).2.1.symm]
    exact hm3
  · rw [rm3] <;> rfl
  · rw [tc, rd3] <;> rfl
  · rw [cap, rf3] <;> rfl

theorem constructive_outage_exit_two_portfolio_full
    (c : Chain) (pid dexKey mktKey pflA pflB ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (d m fA fB dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64)
    (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflA, pflB, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hA : c.accts pflA = some fA) (hB : c.accts pflB = some fB)
    (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt)
    (owner : d.owner = pid ∧ m.owner = pid ∧ fA.owner = pid ∧ fB.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      fA.data.size = portfolioLayout.totalSize.toNat ∧ fB.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes fA.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes fB.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fA.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fB.data).dex = dexKey)
    (active : (Market.readBytes m.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes m.data).lastOracleSlot.toNat +
      (Market.readBytes m.data).maxStaleness.toNat < c.slot.toNat)
    (idxA : UInt64) (idxALt : idxA.toNat < 8)
    (firstA : ∀ j < idxA.toNat, let l := portfolioLayout.readSlotBytes fA.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (targetA : let l := portfolioLayout.readSlotBytes fA.data idxA.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settledA : let l := portfolioLayout.readSlotBytes fA.data idxA.toNat
      l.entryK = (if l.side = SIDE_LONG then (Market.readBytes m.data).kLong
        else (Market.readBytes m.data).kShort) ∧ l.posPnl = 0)
    (ol : (Market.readBytes m.data).oiLong = 0) (os : (Market.readBytes m.data).oiShort = 0)
    (rbEq : (portfolioLayout.readSlotBytes fA.data idxA.toNat).rawBasis =
      (if (portfolioLayout.readSlotBytes fA.data idxA.toNat).side = SIDE_LONG
        then (Market.readBytes m.data).rawBasisLong else (Market.readBytes m.data).rawBasisShort))
    (rbOther : (if (portfolioLayout.readSlotBytes fA.data idxA.toNat).side = SIDE_LONG
        then (Market.readBytes m.data).rawBasisShort else (Market.readBytes m.data).rawBasisLong) = 0)
    (legsOne : (Market.readBytes m.data).activeLegs = 1)
    (pnl : (Market.readBytes m.data).totalPosPnl ≠ 0)
    (mmFits : let l := portfolioLayout.readSlotBytes fA.data idxA.toNat
      let h := PortfolioHeader.readBytes fA.data
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (imFits : let l := portfolioLayout.readSlotBytes fA.data idxA.toNat
      let h := PortfolioHeader.readBytes fA.data
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (lockFits : (portfolioLayout.readSlotBytes fA.data idxA.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes fA.data).totalLockedMm.toNat)
    (capFitsA : (PortfolioHeader.readBytes fA.data).capital.toNat +
      (PortfolioHeader.readBytes fA.data).totalLockedMm.toNat < 2 ^ 64)
    (idxB : UInt64) (idxBLt : idxB.toNat < 8)
    (firstB : ∀ j < idxB.toNat, let l := portfolioLayout.readSlotBytes fB.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (targetB : let l := portfolioLayout.readSlotBytes fB.data idxB.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (payFits : payOf (portfolioLayout.readSlotBytes fB.data idxB.toNat)
      (resolvedAfterClear (Market.readBytes m.data) (portfolioLayout.readSlotBytes fA.data idxA.toNat)) < 2 ^ 64)
    (payPool : payOf (portfolioLayout.readSlotBytes fB.data idxB.toNat)
      (resolvedAfterClear (Market.readBytes m.data) (portfolioLayout.readSlotBytes fA.data idxA.toNat)) ≤
        (Market.readBytes m.data).realizedPool.toNat)
    (payResidual : payOf (portfolioLayout.readSlotBytes fB.data idxB.toNat)
      (resolvedAfterClear (Market.readBytes m.data) (portfolioLayout.readSlotBytes fA.data idxA.toNat)) ≤
        (Dex.readBytes d.data).totalResidual.toNat)
    (capFitsB : (PortfolioHeader.readBytes fB.data).capital.toNat +
      payOf (portfolioLayout.readSlotBytes fB.data idxB.toNat)
        (resolvedAfterClear (Market.readBytes m.data) (portfolioLayout.readSlotBytes fA.data idxA.toNat)) < 2 ^ 64)
    (totalCapFits : (Dex.readBytes d.data).totalCapital.toNat +
      payOf (portfolioLayout.readSlotBytes fB.data idxB.toNat)
        (resolvedAfterClear (Market.readBytes m.data) (portfolioLayout.readSlotBytes fA.data idxA.toNat)) < 2 ^ 64)
    (pnlRemains : (portfolioLayout.readSlotBytes fB.data idxB.toNat).posPnl.toNat <
      (Market.readBytes m.data).totalPosPnl.toNat)
    (pflOwner : (PortfolioHeader.readBytes fB.data).owner = ownerKey)
    (otherFlat : ∀ j : UInt64, j.toNat < 8 → j ≠ idxB →
      (portfolioLayout.readSlotBytes fB.data j.toNat).active = 0 ∨
      (portfolioLayout.readSlotBytes fB.data j.toNat).side = SIDE_FLAT)
    (spl : WithdrawSplFacts pid dexKey mintKey vaultKey tokKey d dst mnt vlt ix amount)
    (hSign : allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey)
    (totCapGe : amount.toNat ≤ ((Dex.readBytes d.data).totalCapital +
      UInt64.ofNat (payOf (portfolioLayout.readSlotBytes fB.data idxB.toNat)
        (resolvedAfterClear (Market.readBytes m.data)
          (portfolioLayout.readSlotBytes fA.data idxA.toNat)))).toNat)
    (capGe : amount.toNat ≤ ((PortfolioHeader.readBytes fB.data).capital +
      UInt64.ofNat (payOf (portfolioLayout.readSlotBytes fB.data idxB.toNat)
        (resolvedAfterClear (Market.readBytes m.data)
          (portfolioLayout.readSlotBytes fA.data idxA.toNat)))).toNat)
    (noOv : (((PortfolioHeader.readBytes fB.data).capital +
        UInt64.ofNat (payOf (portfolioLayout.readSlotBytes fB.data idxB.toNat)
          (resolvedAfterClear (Market.readBytes m.data)
            (portfolioLayout.readSlotBytes fA.data idxA.toNat)))).toNat - amount.toNat) +
      (PortfolioHeader.readBytes fB.data).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (PortfolioHeader.readBytes fB.data).totalIm.toNat ≤
      (((PortfolioHeader.readBytes fB.data).capital +
        UInt64.ofNat (payOf (portfolioLayout.readSlotBytes fB.data idxB.toNat)
          (resolvedAfterClear (Market.readBytes m.data)
            (portfolioLayout.readSlotBytes fA.data idxA.toNat)))).toNat - amount.toNat) +
      (PortfolioHeader.readBytes fB.data).totalLockedMm.toNat) :
    let lA := portfolioLayout.readSlotBytes fA.data idxA.toNat
    let lB := portfolioLayout.readSlotBytes fB.data idxB.toNat
    let M3 := resolvedAfterClear (Market.readBytes m.data) lA
    let pay : UInt64 := UInt64.ofNat (payOf lB M3)
    ∃ cPre t, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cPre ∧
      Core.dispatch ACC_MEM_LO (serializeTx cPre
        (withdrawMetas dexKey pflB ownerKey destKey mintKey vaultKey tokKey) [ownerKey] ix pid) =
        .ok () t ∧
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c
        (commitTx cPre (withdrawMetas dexKey pflB ownerKey destKey mintKey vaultKey tokKey)
          [ownerKey] t) ∧
      let post := commitTx cPre (withdrawMetas dexKey pflB ownerKey destKey mintKey vaultKey tokKey)
        [ownerKey] t
      ∃ m' d' f' vlt' dst' a', post.accts mktKey = some m' ∧ post.accts dexKey = some d' ∧
        post.accts pflB = some f' ∧ post.accts vaultKey = some vlt' ∧
        post.accts destKey = some dst' ∧
        post.accts pflA = some a' ∧
        PortfolioHeader.readBytes a'.data = clearedH (PortfolioHeader.readBytes fA.data) lA ∧
        portfolioLayout.readSlotBytes a'.data idxA.toNat = Core.Kernels.Specs.zeroLeg ∧
        Market.readBytes m'.data = { M3 with realizedPool := (M3.realizedPool - pay), totalPosPnl := (M3.totalPosPnl - lB.posPnl) } ∧
        (Dex.readBytes d'.data).totalCapital = ((Dex.readBytes d.data).totalCapital + pay) - amount ∧
        (PortfolioHeader.readBytes f'.data).capital =
          ((PortfolioHeader.readBytes fB.data).capital + pay) - amount ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  have nd := distinct
  have distF : [dexKey, mktKey, pflA, pflB].Nodup := distinct.sublist (by simp)
  have dist7 : [dexKey, pflB, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup :=
    distinct.sublist (by simp)
  have ne : ∀ k, k ∈ [ownerKey, destKey, mintKey, vaultKey, tokKey] →
      k ≠ dexKey ∧ k ≠ mktKey ∧ k ≠ pflA ∧ k ≠ pflB := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false,
      List.nodup_nil, and_true] at nd
    obtain ⟨⟨_, _, _, a5, a6, a7, a8, a9⟩, ⟨_, _, b4, b5, b6, b7, b8⟩, ⟨_, c4, c5, c6, c7, c8⟩,
      ⟨d4, d5, d6, d7, d8⟩, _⟩ := nd
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Ne.symm a5, Ne.symm b4, Ne.symm c4, Ne.symm d4⟩
    · exact ⟨Ne.symm a6, Ne.symm b5, Ne.symm c5, Ne.symm d5⟩
    · exact ⟨Ne.symm a7, Ne.symm b6, Ne.symm c6, Ne.symm d6⟩
    · exact ⟨Ne.symm a8, Ne.symm b7, Ne.symm c7, Ne.symm d7⟩
    · exact ⟨Ne.symm a9, Ne.symm b8, Ne.symm c8, Ne.symm d8⟩
  obtain ⟨c3, tr3, cdb3, sl3, fr3, hc3⟩ :=
    prefixFull (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) c pid dexKey mktKey pflA pflB d m fA fB hc distF hd hm hA hB
      owner size magic linked active stale idxA idxALt firstA targetA settledA ol os rbEq rbOther
      legsOne pnl mmFits imFits lockFits capFitsA idxB idxBLt firstB targetB payFits payPool
      payResidual capFitsB totalCapFits pnlRemains
  obtain ⟨d3, m3, a3, b3, hd3, hm3, ha3, hb3, od3, om3, oa3, ob3, sd3, sm3, sa3, sb3, rd3, rm3, ra3,
    za3, oa3', rb3, zb3, ob3'⟩ := hc3
  have fr : ∀ k, k ∈ [ownerKey, destKey, mintKey, vaultKey, tokKey] → c3.accts k = c.accts k :=
    fun k hk => by
      obtain ⟨h1, h2, h3, h4⟩ := ne k hk
      exact fr3 k h1 h2 h3 h4
  have hdst3 : c3.accts destKey = some dst := by rw [fr destKey (by simp)]; exact hdst
  have hmnt3 : c3.accts mintKey = some mnt := by rw [fr mintKey (by simp)]; exact hmnt
  have hvlt3 : c3.accts vaultKey = some vlt := by rw [fr vaultKey (by simp)]; exact hvlt
  obtain ⟨⟨ixOp, ixLen, ixSz, ixAmt, amtPos⟩, tokId, dexMint, dexVault, vaultBalGe, splOwn,
    splSz, mintInit, mintDec, vaultSt, destSt, vaultMint, destMint, vaultNN, destNN, vaultAuth,
    splBal, splNoOv, pda, offCurve⟩ := spl
  have hBd : AgaveTxBounds c3 (withdrawMetas dexKey pflB ownerKey destKey mintKey vaultKey tokKey)
      [ownerKey] ix :=
    agaveTxBounds_of_chainDataBounded c3 _ [ownerKey] ix cdb3
      (by simp only [withdrawMetas, List.length_cons, List.length_nil]; decide) ixSz
  obtain ⟨t, hOk, -, fr7, post7⟩ := op7_withdraw_constructive c3 pid dexKey pflB ownerKey destKey mintKey
    vaultKey tokKey d3 b3 dst mnt vlt ix amount hBd dist7 hd3 hb3 hdst3 hmnt3 hvlt3 ixOp ixLen ixAmt
    amtPos ⟨od3, ob3⟩ ⟨sd3.trans size.1, sb3.trans size.2.2.2⟩
    ⟨by rw [rd3]; exact magic.1, by rw [rb3]; exact magic.2.2.2⟩
    ⟨by rw [rb3]; exact linked.2.2, by rw [rb3]; exact pflOwner⟩ tokId
    (by rw [rd3]; exact dexMint) (by rw [rd3]; exact dexVault)
    (by
      intro j hj
      by_cases hji : j = idxB
      · subst hji
        have hside : (portfolioLayout.readSlotBytes fB.data j.toNat).side = SIDE_FLAT :=
          targetB.2.2.2.1
        rw [zb3]
        split
        · exact Or.inl rfl
        · exact Or.inr (leg_side_posPnl_zero _ hside)
      · have hne : j.toNat ≠ idxB.toNat := fun e => hji (UInt64.toNat_inj.mp e)
        rw [ob3' j.toNat hj hne]; exact otherFlat j hj hji)
    (by rw [rb3]; exact capGe) (by rw [rb3]; exact noOv) (by rw [rb3]; exact imOk)
    (by rw [rd3]; exact totCapGe) (by rw [rd3]; exact vaultBalGe) splOwn splSz mintInit
    (by rw [rd3]; exact mintDec) vaultSt destSt vaultMint destMint vaultNN destNN vaultAuth splBal
    splNoOv (by rw [rd3]; exact pda) offCurve
  have step := agaveStep_of_dispatch_ok (isOffCurve := isOffCurve) (isProgPda := isProgPda)
    (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
    (matcherIxGuard := matcherIxGuard) hBd hOk
    (fun k hk => by rw [List.mem_singleton] at hk; subst hk; exact hSign)
  obtain ⟨d', f', vlt', dst', hd', hf', hv', hs', -, -, -, -, -, -, -, -, tc, -, cap, va, da⟩ := post7
  have hdm : dexKey ≠ mktKey := fun h => by simp [h] at distF
  have hmB : mktKey ≠ pflB := fun h => by simp [h] at distF
  have hdA : dexKey ≠ pflA := fun h => by simp [h] at distF
  have hAB : pflA ≠ pflB := fun h => by simp [h] at distF
  refine ⟨c3, t, tr3, hOk, ProgramAgaveTrace.trans tr3 (ProgramAgaveTrace.single step), m3, d', f',
    vlt', dst', a3, ?_, hd', hf', hv', hs', ?_, ?_, ?_, ?_, ?_, ?_, va, da⟩
  · rw [fr7 mktKey hdm.symm hmB (ne destKey (by simp)).2.1.symm (ne vaultKey (by simp)).2.1.symm]
    exact hm3
  · rw [fr7 pflA hdA.symm hAB (ne destKey (by simp)).2.2.1.symm (ne vaultKey (by simp)).2.2.1.symm]
    exact ha3
  · exact ra3
  · exact za3
  · rw [rm3] <;> rfl
  · rw [tc, rd3] <;> rfl
  · rw [cap, rb3] <;> rfl

end Prefix

end Percolator.Verify.TypedOutageExit
