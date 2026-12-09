/-
  Percolator.Verify.TypedOutageExit -- constructive outage exit as chain-level `ProgramAgaveTrace`s
  over the compiled `Core.dispatch`: StartWindDown -> ClearDeadLeg -> ResolveMarket -> Withdraw,
  StartWindDown -> ResolveMarket -> ClaimResolved -> Withdraw, and a two-portfolio 5-step exit.
-/
import Percolator.Verify.TypedWindDownTrace
import LeanSVM.Verify.TxForward

namespace Percolator.Verify.TypedOutageExit

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.ChainLiveness
open LeanSVM.Input
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.WireAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.FrameAuto
open Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownTrace
open Percolator.TypedAccounts

private abbrev dexOf (a : ChainAcct) := Dex.readBytes a.data
private abbrev marketOf (a : ChainAcct) := Market.readBytes a.data
private abbrev headerOf (a : ChainAcct) := PortfolioHeader.readBytes a.data
private abbrev legOf (a : ChainAcct) (index : Nat) := portfolioLayout.readSlotBytes a.data index

theorem parse7_exists {c metas sg ix pid} (b : TxSlotBundle c metas sg ix pid 7)
    (hnd : ∀ i, b.nonDup i = true) :
    parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, UInt64.ofNat (metas.length - 7),
        { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size },
        afterAccsPtr ACC_MEM_LO b.specs + 8 + UInt64.ofNat ix.size) b.sPre := by
  have hlen := b.hLen
  have hn : b.sPre.readU64 ACC_MEM_LO = UInt64.ofNat metas.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.validInput.numAccsEq
  have h64 : metas.length < 2 ^ 64 := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.validInput.lenLt64
  have hnNat : (UInt64.ofNat metas.length).toNat = metas.length := Nat.mod_eq_of_lt h64
  have hge : (7 : UInt64) ≤ UInt64.ofNat metas.length := by
    apply UInt64.le_iff_toNat_le.mpr
    rwa [hnNat]
  have hcnt : UInt64.ofNat metas.length - 7 = UInt64.ofNat (metas.length - 7) := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hge), hnNat]
    exact (Nat.mod_eq_of_lt (by omega : metas.length - 7 < 2 ^ 64)).symm
  have hsk := b.skipAccounts_ok (n := 7) hlen
  rw [← hcnt] at hsk
  have hnRun : rawLoadU64 ACC_MEM_LO b.sPre = .ok (UInt64.ofNat metas.length) b.sPre :=
    (rawLoadU64_ok_iff ..).mpr ⟨hn.symm, rfl⟩
  have hix := b.validInput.ixLenEq
  have marker (i : Fin 7) :
      AccountView.requireNonDup (b.slotPtr i.val) PErr.aliasedAccounts b.sPre = .ok () b.sPre :=
    (AccountView.requireNonDup_ok_iff ..).mpr ⟨(b.slot_info (hnd i)).2.2.1, rfl⟩
  unfold parseStrict7Trail Input.numAccounts
  rw [b.firstAcc_eq, ← hcnt]
  refine bind_step hnRun ?_
  svm_fwd using [hsk, marker 0, marker 1, marker 2, marker 3, marker 4, marker 5, marker 6]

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
  have width : (88 : UInt64).toNat = 88 := rfl
  have padding : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold spansDisjoint
  rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)]
  omega

theorem data_field_disj {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i j : Fin n}
    (hne : i ≠ j) (ni : b.nonDup i = true) (nj : b.nonDup j = true) {oi oj wi wj : UInt64}
    (hi : oi.toNat + wi.toNat ≤ (b.acct i).data.size)
    (hj : oj.toNat + wj.toNat ≤ (b.acct j).data.size) :
    spansDisjoint (b.dataPtr i.val + oi) wi (b.dataPtr j.val + oj) wj := by
  have d := slot_disj_nat' b hne ni nj
  have bi := (slot_basic b ni).2.1
  have bj := (slot_basic b nj).2.1
  have hm : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have address (k : Fin n) (off : UInt64) (fit : (b.slotPtr k.val).toNat + 88 + off.toNat < 2 ^ 64) :
      (b.dataPtr k.val + off).toNat = (b.slotPtr k.val).toNat + 88 + off.toNat := by
    have ptr := dataPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
    change (AccountView.dataPtr (b.slotPtr k.val) + off).toNat = _
    rw [u64_add_toNat_noWrap (by omega), ptr]
  unfold spansDisjoint
  rw [address i oi (by omega), address j oj (by omega)]
  omega

theorem dex_decimals_eq (s : SvmState) (p : Ptr) :
    (Dex.read s p).decimals = s.mem (p + DexOff.decimals) := rfl

theorem dex_bump_eq (s : SvmState) (p : Ptr) :
    (Dex.read s p).vaultBump = s.mem (p + DexOff.vaultBump) := rfl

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
  exact AgaveConstructiveStep.target_of_ok
    (mkStrictBundle (k := 0) bounds (Nat.zero_le _) (fun i => Fin.elim0 i)) hSign hOk

theorem span_dirty {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    {«dirty» : List Nat} (hi : i.val ∈ «dirty») (nd : b.nonDup i = true) {off w x : UInt64}
    (hfit : off.toNat + w.toNat ≤ (b.acct i).data.size)
    (hin : inSpan (b.dataPtr i.val + off) w x) : b.inDirtyDataSlots «dirty» x := by
  have h := in_dirtyData_padded («dirty» := [i]) (by simp) nd
    (Nat.le_trans hfit (Nat.le_add_right _ _)) hin
  obtain ⟨j, hj, rest⟩ := h
  simp only [List.map_singleton, List.mem_singleton] at hj
  exact ⟨j, hj.symm ▸ hi, rest⟩

def withdrawMetas (dexKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey) : List TxAccMeta :=
  [⟨dexKey, true⟩, ⟨pflKey, true⟩, ⟨ownerKey, false⟩, ⟨destKey, true⟩, ⟨mintKey, false⟩,
    ⟨vaultKey, true⟩, ⟨tokKey, false⟩]

private abbrev WithdrawPost (c post : Chain) (pid dexKey pflKey destKey vaultKey : Pubkey)
    (d f dst vlt : ChainAcct) (amount : UInt64) : Prop :=
  (∀ key, key ≠ dexKey → key ≠ pflKey → key ≠ destKey → key ≠ vaultKey →
      post.accts key = c.accts key) ∧
  ∃ d' f' vlt' dst', post.accts dexKey = some d' ∧ post.accts pflKey = some f' ∧
    post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧
    d'.owner = pid ∧ f'.owner = pid ∧ vlt'.owner = vlt.owner ∧ dst'.owner = dst.owner ∧
    d'.data.size = d.data.size ∧ f'.data.size = f.data.size ∧
    vlt'.data.size = vlt.data.size ∧ dst'.data.size = dst.data.size ∧
    (dexOf d').totalCapital = (dexOf d).totalCapital - amount ∧
    (dexOf d').vaultBalance = (dexOf d).vaultBalance - amount ∧ (headerOf f').capital =
      (headerOf f).capital - amount ∧
    vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount

private theorem withdrawPost_of_run {c : Chain} {pid dexKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey}
    {ix : ByteArray} (b : TxSlotBundle c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey)
      [ownerKey] ix pid 7) {t : SvmState} {d f dst vlt : ChainAcct} {amount : UInt64}
    (nd : ∀ i, b.nonDup i = true)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f)
    (hdst : c.accts destKey = some dst) (hvlt : c.accts vaultKey = some vlt)
    (owner : d.owner = pid ∧ f.owner = pid)
    (sz0 : (b.acct 0).data.size = 136) (sz1 : (b.acct 1).data.size = 976)
    (sz3 : (b.acct 3).data.size = 165) (sz5 : (b.acct 5).data.size = 165)
    (preD : dexOf d = Dex.read b.sPre (b.dataPtr 0))
    (preH : headerOf f = PortfolioHeader.read b.sPre (b.dataPtr 1))
    (capOut : t.readU64 (b.dataPtr 1 + PflOff.capital) =
      b.sPre.readU64 (b.dataPtr 1 + PflOff.capital) - amount)
    (totalOut : t.readU64 (b.dataPtr 0 + DexOff.totalCapital) =
      b.sPre.readU64 (b.dataPtr 0 + DexOff.totalCapital) - amount)
    (vaultOut : t.readU64 (b.dataPtr 0 + DexOff.vaultBalance) =
      b.sPre.readU64 (b.dataPtr 0 + DexOff.vaultBalance) - amount)
    (srcOut : splBalance t (b.slotPtr 5) = vlt.splAmount - amount)
    (dstOut : splBalance t (b.slotPtr 3) = dst.splAmount + amount)
    (frame : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (b.dataPtr 1 + PflOff.capital) 8 x → ¬ inSpan (b.dataPtr 0 + DexOff.totalCapital) 8 x →
      ¬ inSpan (b.dataPtr 0 + DexOff.vaultBalance) 8 x → ¬ inSpan (b.dataPtr 5 + 64) 8 x →
      ¬ inSpan (b.dataPtr 3 + 64) 8 x → t.mem x = b.sPre.mem x) :
    WithdrawPost c (commitTx c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey)
      [ownerKey] t) pid dexKey pflKey destKey vaultKey d f dst vlt amount := by
  have a0 := slot_acct b (i := 0) hd
  have a1 := slot_acct b (i := 1) hf
  have a3 := slot_acct b (i := 3) hdst
  have a5 := slot_acct b (i := 5) hvlt
  let written : List (Fin 7) := [0, 1, 3, 5]
  have mem : MemStackOr b.sPre t (dirtyData b written) := by
    intro x h
    have ⟨hs, hd⟩ := not_or.mp h
    apply frame x (Nat.le_of_not_gt hs)
    · exact fun hx => hd (in_dirtyData_small (i := 1) (by decide) (nd 1) (by decide) hx)
    · exact fun hx => hd (in_dirtyData_small (i := 0) (by decide) (nd 0) (by decide) hx)
    · exact fun hx => hd (in_dirtyData_small (i := 0) (by decide) (nd 0) (by decide) hx)
    · exact fun hx => hd (in_dirtyData_small (i := 5) (by decide) (nd 5) (by decide) hx)
    · exact fun hx => hd (in_dirtyData_small (i := 3) (by decide) (nd 3) (by decide) hx)
  have writableSlots : ∀ i ∈ written, WritableSlot b i := by
    intro i hi
    simp only [written, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> refine ⟨nd _, ?_⟩
    all_goals
      first
      | change metaIsWritable (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) dexKey = true
      | change metaIsWritable (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) pflKey = true
      | change metaIsWritable (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) destKey = true
      | change metaIsWritable (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) vaultKey = true
      simp [withdrawMetas, metaIsWritable]
  have cover : CommitCoverage b written := by
    apply commitCoverage_of_writable_present
    intro k hk
    simp [withdrawMetas, metaIsWritable, beq_iff_eq] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [hd, hf, hdst, hvlt]
  have post := commit_dirty_and_clean (b := b) rfl mem writableSlots cover [] (by simp)
  have rd (i : Fin 7) (hi : i ∈ written) := post.readback i hi
  have r0 := rd 0 (by decide)
  have r1 := rd 1 (by decide)
  have r3 := rd 3 (by decide)
  have r5 := rd 5 (by decide)
  refine ⟨?_, postAcct b t 0, postAcct b t 1, postAcct b t 5, postAcct b t 3,
    r0.lookup, r1.lookup, r5.lookup, r3.lookup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hd hf ht hv
    apply post.clean k
    change k ∉ [dexKey, pflKey, destKey, vaultKey]
    simp [hd, hf, ht, hv]
  · rw [r0.owner_eq, a0, owner.1]
  · rw [r1.owner_eq, a1, owner.2]
  · rw [r5.owner_eq, a5]
  · rw [r3.owner_eq, a3]
  · exact (commitSlot_dataSize r0).trans (congrArg (·.data.size) a0)
  · exact (commitSlot_dataSize r1).trans (congrArg (·.data.size) a1)
  · exact (commitSlot_dataSize r5).trans (congrArg (·.data.size) a5)
  · exact (commitSlot_dataSize r3).trans (congrArg (·.data.size) a3)
  · exact (congrArg Dex.totalCapital (commitSlot_readStruct r0 (svm_codec Dex) (by rw [sz0]; decide))).trans
      (by simpa only [preD] using! totalOut)
  · exact (congrArg Dex.vaultBalance (commitSlot_readStruct r0 (svm_codec Dex) (by rw [sz0]; decide))).trans
      (by simpa only [preD] using! vaultOut)
  · exact (congrArg PortfolioHeader.capital
      (commitSlot_readStruct r1 (svm_codec PortfolioHeader) (by rw [sz1]; decide))).trans
      (by simpa only [preH] using! capOut)
  · exact (commitSlot_readU64 (off := 64) r5 (by rw [sz5]; decide)).trans srcOut
  · exact (commitSlot_readU64 (off := 64) r3 (by rw [sz3]; decide)).trans dstOut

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
    (magic : (dexOf d).magic = MAGIC_DEX ∧ (headerOf f).magic = MAGIC_PORTFOLIO)
    (linked : (headerOf f).dex = dexKey ∧ (headerOf f).owner = ownerKey)
    (tokId : tokKey = splTokenProgId)
    (dexMint : (dexOf d).quoteMint = mintKey)
    (dexVault : (dexOf d).vaultPda = vaultKey)
    (flat : ∀ j : UInt64, j.toNat < 8 → (legOf f j.toNat).active = 0 ∨ (legOf f j.toNat).side = SIDE_FLAT)
    (capGe : amount.toNat ≤ (headerOf f).capital.toNat)
    (noOv : ((headerOf f).capital.toNat - amount.toNat) + (headerOf f).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (headerOf f).totalIm.toNat ≤ ((headerOf f).capital.toNat - amount.toNat) +
      (headerOf f).totalLockedMm.toNat)
    (totCapGe : amount.toNat ≤ (dexOf d).totalCapital.toNat)
    (vaultBalGe : amount.toNat ≤ (dexOf d).vaultBalance.toNat)
    (splOwn : vlt.owner = splTokenProgId ∧ mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : vlt.data.size = 165 ∧ mnt.data.size = 82 ∧ dst.data.size = 165)
    (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (dexOf d).decimals)
    (vaultSt : byteArrayRead vlt.data 108 = 1) (destSt : byteArrayRead dst.data 108 = 1)
    (vaultMint : byteArrayReadPubkey vlt.data 0 = mintKey)
    (destMint : byteArrayReadPubkey dst.data 0 = mintKey)
    (vaultNN : byteArrayReadU32 vlt.data 109 = 0) (destNN : byteArrayReadU32 dst.data 109 = 0)
    (vaultAuth : byteArrayReadPubkey vlt.data 32 = vaultKey)
    (splBal : amount.toNat ≤ vlt.splAmount.toNat)
    (splNoOv : dst.splAmount.toNat + amount.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey (dexOf d).vaultBump)
      (pubkeyToBytes pid) = pubkeyToBytes vaultKey)
    (offCurve : ConcreteIsOffCurvePda vaultKey) :
    ∃ t,
      Core.dispatch ACC_MEM_LO (serializeTx c
        (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] ix pid) = .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
        (matcherIxGuard : ByteArray → Prop),
        allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey →
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard c
          (commitTx c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey)
            [ownerKey] t) [ownerKey]) ∧
      WithdrawPost c (commitTx c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey)
        [ownerKey] t) pid dexKey pflKey destKey vaultKey d f dst vlt amount := by
  let metas := withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
  let b : TxSlotBundle c metas [ownerKey] ix pid 7 := AgaveConstructiveStep.ofBounds (progId := pid) bounds
    (by simpa [metas, withdrawMetas] using! distinct)
  have nd (i : Fin 7) : b.nonDup i = true := rfl
  have g0 : c.accts (b.key (0 : Fin 7)) = some d := hd
  have g1 : c.accts (b.key (1 : Fin 7)) = some f := hf
  have g3 : c.accts (b.key (3 : Fin 7)) = some dst := hdst
  have g4 : c.accts (b.key (4 : Fin 7)) = some mnt := hmnt
  have g5 : c.accts (b.key (5 : Fin 7)) = some vlt := hvlt
  have a0 := slot_acct b g0
  have a1 := slot_acct b g1
  have a3 := slot_acct b g3
  have a4 := slot_acct b g4
  have a5 := slot_acct b g5
  have sz0 : (b.acct 0).data.size = 136 := a0 ▸ size.1
  have sz1 : (b.acct 1).data.size = 976 := a1 ▸ size.2
  have sz3 : (b.acct 3).data.size = 165 := a3 ▸ splSz.2.2
  have sz4 : (b.acct 4).data.size = 82 := a4 ▸ splSz.2.1
  have sz5 : (b.acct 5).data.size = 165 := a5 ▸ splSz.1
  have preD := (readStruct b (nd 0) (svm_codec Dex) (by rw [sz0]; decide)).symm
  change dexOf (b.acct 0) = Dex.read b.sPre (b.dataPtr 0) at preD
  obtain ⟨preH, preL, _⟩ := portfolioLayout.readBytes_pre b (nd 1) (by rw [sz1]; decide)
  rw [a0] at preD
  rw [a1] at preH preL
  change headerOf f = PortfolioHeader.read b.sPre (b.dataPtr 1) at preH
  have key (i : Fin 7) : accKey b.sPre (b.slotPtr i.val) = b.key i := (slotHeader b (nd i)).key
  have own (i : Fin 7) : accOwner b.sPre (b.slotPtr i.val) = (b.acct i).owner := (slotHeader b (nd i)).owner
  have len (i : Fin 7) {n : Nat} (size : (b.acct i).data.size = n) :
      b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat n :=
    size ▸ (slot_basic b (nd i)).2.2.2.2.2.1
  have wr (i : Fin 7) (h : metaIsWritable metas (b.key i) = true) :=
    (slot_basic b (nd i)).2.2.2.2.2.2.2.mpr h
  have above (i : Fin 7) := (slot_basic b (nd i)).1
  have fits (i : Fin 7) (w : Nat) (hw : w ≤ (b.acct i).data.size) :
      (b.slotPtr i.val).toNat + 88 + w < 2 ^ 64 := by
    have := (slot_basic b (nd i)).2.1
    omega
  have dis {i j : Fin 7} {w v : UInt64} (h : i ≠ j)
      (hw : w.toNat ≤ (b.acct i).data.size) (hv : v.toNat ≤ (b.acct j).data.size) :=
    slot_disj88 b h (nd i) (nd j) hw hv
  have ds : DexOff.size.toNat ≤ (b.acct 0).data.size := by rw [sz0]; decide
  have fs : PflOff.size.toNat ≤ (b.acct 1).data.size := by rw [sz1]; decide
  have ts : (165 : UInt64).toNat ≤ (b.acct 3).data.size := by rw [sz3]; decide
  have ms : (82 : UInt64).toNat ≤ (b.acct 4).data.size := by rw [sz4]; decide
  have vs : (165 : UInt64).toNat ≤ (b.acct 5).data.size := by rw [sz5]; decide
  have ks : (0 : UInt64).toNat ≤ (b.acct 6).data.size := Nat.zero_le _
  have hIx : (ixSlice b).len.toNat = ix.size := Nat.mod_eq_of_lt (by have := bounds.2.2; omega)
  have sB5 : splBalance b.sPre (b.slotPtr 5) = vlt.splAmount :=
    slot_splAmt b (nd 5) g5 (by rw [splSz.1]; decide)
  have sB3 : splBalance b.sPre (b.slotPtr 3) = dst.splAmount :=
    slot_splAmt b (nd 3) g3 (by rw [splSz.2.2]; decide)
  have k0 : accKey b.sPre (b.slotPtr 0) = dexKey := key 0
  have k2 : accKey b.sPre (b.slotPtr 2) = ownerKey := key 2
  have k3 : accKey b.sPre (b.slotPtr 3) = destKey := key 3
  have k4 : accKey b.sPre (b.slotPtr 4) = mintKey := key 4
  have k5 : accKey b.sPre (b.slotPtr 5) = vaultKey := key 5
  have sp := serializeTx_stack_aligned c metas [ownerKey] ix pid
  have mDec := mintDec
  rw [preD, dex_decimals_eq] at mDec
  have pdaRun := pda
  rw [preD, dex_bump_eq, ← k0, ← k5] at pdaRun
  obtain ⟨t, run, capOut, totalOut, vaultOut, srcOut, dstOut, frame⟩ :=
    op7_core_withdraw_flat (dex := b.slotPtr 0) (pfl := b.slotPtr 1) (owner := b.slotPtr 2)
      (destTok := b.slotPtr 3) (mint := b.slotPtr 4) (vaultPda := b.slotPtr 5) (tokProg := b.slotPtr 6)
      (ix := ixSlice b) (progId := b.progIdPtr) (amount := amount)
      (by simpa using! parse7_exists b nd) rfl
      (by change 1024 ≤ (serializeTx c metas [ownerKey] ix pid).stackSp.toNat; rw [sp.1]; decide)
      (by change (serializeTx c metas [ownerKey] ix pid).stackSp.toNat ≤ _; rw [sp.1]; decide)
      (by change (0 : UInt64) ≤ MAX_TX_DATA_ALLOC; decide)
      (by change (pubkeyToBytes pid).length = 32; simp [pubkeyToBytes, u64ToLeBytes])
      (above 0) (Nat.le_of_lt (fits 0 _ ds)) (above 1) (Nat.le_of_lt (fits 1 _ fs))
      (above 6) (by exact fits 6 0 (Nat.zero_le _)) (above 5) (fits 5 165 vs)
      (above 4) (fits 4 82 ms) (above 3) (fits 3 165 ts)
      (dis (i := 0) (j := 1) (by decide) ds fs) (dis (i := 0) (j := 5) (by decide) ds vs)
      (dis (i := 0) (j := 4) (by decide) ds ms) (dis (i := 0) (j := 3) (by decide) ds ts)
      (dis (i := 0) (j := 6) (by decide) ds ks)
      (dis (i := 1) (j := 5) (by decide) fs vs) (dis (i := 1) (j := 4) (by decide) fs ms)
      (dis (i := 1) (j := 3) (by decide) fs ts) (dis (i := 1) (j := 6) (by decide) fs ks)
      (data_field_disj b (i := 5) (j := 3) (by decide) (nd _) (nd _)
        (by rw [sz5]; decide) (by rw [sz3]; decide))
      (UInt64.le_iff_toNat_le.mpr (hIx ▸ ixLen))
      ((readIxWord b 1 ixLen).trans ixAmt) (UInt64.lt_iff_toNat_lt.mpr amtPos)
      ((slot_basic b (nd 2)).2.2.2.2.2.2.1.mpr (List.mem_singleton_self _))
      (wr 0 (by change metaIsWritable metas dexKey = true; simp [metas, withdrawMetas, metaIsWritable]))
      (wr 1 (by change metaIsWritable metas pflKey = true; simp [metas, withdrawMetas, metaIsWritable]))
      (wr 5 (by change metaIsWritable metas vaultKey = true; simp [metas, withdrawMetas, metaIsWritable]))
      (wr 3 (by change metaIsWritable metas destKey = true; simp [metas, withdrawMetas, metaIsWritable]))
      ((own 0).trans ((congrArg ChainAcct.owner a0).trans (owner.1.trans b.lift_progId.symm)))
      (len 0 sz0) (by simpa only [preD] using! magic.1)
      ((own 1).trans ((congrArg ChainAcct.owner a1).trans (owner.2.trans b.lift_progId.symm)))
      (len 1 sz1) (by simpa only [preH] using! magic.2)
      (k0.trans (by simpa only [preH] using! linked.1.symm))
      (k2.trans (by simpa only [preH] using! linked.2.symm))
      (slot_basic b (nd 6)).2.2.1 (slot_basic b (nd 4)).2.2.1 (slot_basic b (nd 5)).2.2.1
      ((key 6).trans tokId) (k4.trans (by simpa only [preD] using! dexMint.symm))
      (k5.trans (by simpa only [preD] using! dexVault.symm))
      (by
        change accKey b.sPre (b.slotPtr 3) ≠ accKey b.sPre (b.slotPtr 5)
        rw [k3, k5]
        intro e
        simp [e] at distinct)
      (by
        change accKey b.sPre (b.slotPtr 4) ≠ accKey b.sPre (b.slotPtr 3)
        rw [k4, k3]
        intro e
        simp [e] at distinct) sp.2
      (fun j hj => by simpa only [legOf, preL j.toNat hj, UInt64.ofNat_toNat] using! flat j hj)
      (by simpa only [preH] using! capGe) (by simpa only [preH] using! noOv)
      (by simpa only [preH] using! imOk) (by simpa only [preD] using! totCapGe)
      (by simpa only [preD] using! vaultBalGe)
      ((own 5).trans ((congrArg ChainAcct.owner a5).trans splOwn.1))
      ((own 4).trans ((congrArg ChainAcct.owner a4).trans splOwn.2.1))
      ((own 3).trans ((congrArg ChainAcct.owner a3).trans splOwn.2.2))
      (len 5 sz5) (len 4 sz4) (len 3 sz3)
      ((slot_rd8 b (nd 4) g4 45 (by rw [splSz.2.1]; decide)).trans mintInit)
      ((slot_rd8 b (nd 4) g4 44 (by rw [splSz.2.1]; decide)).trans mDec)
      ((slot_rd8 b (nd 5) g5 108 (by rw [splSz.1]; decide)).trans vaultSt)
      ((slot_rd8 b (nd 3) g3 108 (by rw [splSz.2.2]; decide)).trans destSt)
      (by
        change readPubkey b.sPre (b.dataPtr 5) = accKey b.sPre (b.slotPtr 4)
        rw [k4]
        simpa only [u64_add_0] using! (slot_rdPk b (nd 5) g5 0 (by rw [splSz.1]; decide)).trans vaultMint)
      (by
        change readPubkey b.sPre (b.dataPtr 3) = accKey b.sPre (b.slotPtr 4)
        rw [k4]
        simpa only [u64_add_0] using! (slot_rdPk b (nd 3) g3 0 (by rw [splSz.2.2]; decide)).trans destMint)
      ((slot_rd32 b (nd 5) g5 109 (by rw [splSz.1]; decide)).trans vaultNN)
      ((slot_rd32 b (nd 3) g3 109 (by rw [splSz.2.2]; decide)).trans destNN)
      ((slot_rdPk b (nd 5) g5 32 (by rw [splSz.1]; decide)).trans (vaultAuth.trans k5.symm))
      (by rwa [sB5]) (by rwa [sB3])
      pdaRun (by rw [k5]; exact offCurve)
  have disp : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    change Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerKey] ix pid) = _
    rw [route_serialized bounds (by omega), ixOp]
    unfold TypedChainComposition.route
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    exact run
  refine ⟨t, disp, fun _ _ _ _ _ h => agaveStep_of_dispatch_ok bounds disp (by simpa using h), ?_⟩
  apply withdrawPost_of_run b nd hd hf hdst hvlt owner sz0 sz1 sz3 sz5 preD preH capOut totalOut vaultOut
  · simpa only [sB5] using srcOut
  · simpa only [sB3] using dstOut
  · exact frame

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
    (hm : (marketOf a).magic = MAGIC_MARKET)
    (active : (marketOf a).status = STATUS_ACTIVE)
    (stale : (marketOf a).lastOracleSlot.toNat + (marketOf a).maxStaleness.toNat < c.slot.toNat) :
    ∃ c1, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c1 ∧
      ChainDataBounded c1 ∧ c1.slot = c.slot ∧
      (∃ a', c1.accts mktKey = some a' ∧ a'.owner = pid ∧ a'.data.size = Market.size.toNat ∧
        marketOf a' = { marketOf a with status := STATUS_WINDDOWN }) ∧
      ∀ key, key ≠ mktKey → c1.accts key = c.accts key := by
  have bounds : AgaveTxBounds c (windDownMetas mktKey) [] windDownIx :=
    bounds_of_cdb c _ _ hc (by simp [windDownMetas]) (by decide)
  obtain ⟨t, _, step, post, frame⟩ := op14_windDown_certified c pid mktKey a ha ho hs hm active stale bounds
  refine ⟨commitTx c (windDownMetas mktKey) [] t, ProgramAgaveTrace.single (step _ _ _ _ _),
    chainDataBounded_of_sizes hc ?_, rfl, post, frame⟩
  intro k a' found
  by_cases eq : k = mktKey
  · subst k
    obtain ⟨a'', lookup, _, size, _⟩ := post
    rw [lookup] at found
    cases found
    exact ⟨a, ha, size.trans hs.symm⟩
  · exact ⟨a', (frame k eq).symm.trans found, rfl⟩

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

private abbrev firstMatchingLeg (f : ChainAcct) (idx marketId : UInt64) : Prop :=
  ∀ j < idx.toNat, let leg := legOf f j
    leg.active = 0 ∨ leg.marketId ≠ marketId

private abbrev settledLeg (leg : Leg) (m : Market) : Prop :=
  leg.entryK = (if leg.side = SIDE_LONG then m.kLong else m.kShort) ∧ leg.posPnl = 0

private abbrev marginFits (total cached minimum : UInt64) : Prop :=
  (if total ≥ cached then total - cached else 0).toNat + minimum.toNat < 2 ^ 64

theorem step13
    (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct) (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflKey].Nodup) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexOf d).magic = MAGIC_DEX ∧ (marketOf m).magic = MAGIC_MARKET ∧
      (headerOf f).magic = MAGIC_PORTFOLIO)
    (linked : (marketOf m).dex = dexKey ∧ (headerOf f).dex = dexKey)
    (live : (marketOf m).status = STATUS_ACTIVE ∨ (marketOf m).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8) (first : firstMatchingLeg f idx (marketOf m).marketId)
    (target : let l := legOf f idx.toNat
      l.active ≠ 0 ∧ l.marketId = (marketOf m).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settled : settledLeg (legOf f idx.toNat) (marketOf m)) (zeroOi : let l := legOf f idx.toNat
      (if l.side = SIDE_LONG then (marketOf m).oiLong
        else (marketOf m).oiShort) = 0)
    (rawFits : let l := legOf f idx.toNat
      l.rawBasis.toNat ≤ (if l.side = SIDE_LONG then (marketOf m).rawBasisLong
        else (marketOf m).rawBasisShort).toNat)
    (legsLeft : 0 < (marketOf m).activeLegs.toNat)
    (mmFits : marginFits (headerOf f).totalMm (legOf f idx.toNat).cachedMm (marketOf m).minMm)
    (imFits : marginFits (headerOf f).totalIm (legOf f idx.toNat).cachedIm (marketOf m).minMm)
    (lockFits : (legOf f idx.toNat).lockedMm.toNat ≤ (headerOf f).totalLockedMm.toNat)
    (capFits : (headerOf f).capital.toNat + (headerOf f).totalLockedMm.toNat < 2 ^ 64) :
    ∃ c2, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c2 ∧
      ChainDataBounded c2 ∧ c2.slot = c.slot ∧ let l := legOf f idx.toNat
      let h := headerOf f
      (∃ d' m' f', c2.accts dexKey = some d' ∧ c2.accts mktKey = some m' ∧ c2.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧ dexOf d' = dexOf
          d ∧
        marketOf m' = { closeM (marketOf m) l.side l.rawBasis with
            activeLegs := (marketOf m).activeLegs - 1 } ∧ headerOf f' =
          { h with totalMm := if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0
                   totalIm := if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0
                   capital := h.capital + l.lockedMm
                   totalLockedMm := h.totalLockedMm - l.lockedMm } ∧
        legOf f' idx.toNat = Core.Kernels.Specs.zeroLeg ∧ (∀ j, j < 8 → j ≠ idx.toNat → legOf f' j = legOf
          f j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → c2.accts key = c.accts key := by
  have hB : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] clearDeadIx :=
    bounds_of_cdb c _ _ hc (by simp [op17Metas]) (by decide)
  obtain ⟨t, hOk, hpost, hrest⟩ := op13_clearDeadLeg_constructive c pid dexKey mktKey pflKey d m f hB distinct hd
    hm hf owner size magic linked live idx idxLt first target settled zeroOi rawFits legsLeft mmFits imFits lockFits
    capFits
  refine ⟨commitTx c (op17Metas dexKey mktKey pflKey) [] t,
    ProgramAgaveTrace.single (agaveStep_of_dispatch_ok hB hOk (fun _ h => by cases h)), ?_, rfl, hpost, hrest⟩
  obtain ⟨d', m', f', hd', hm', hf', _, _, _, sd, sm, sf, _⟩ := hpost
  exact cdb_update3 hc hd hm hf hd' hm' hf' sd sm sf hrest

theorem step16
    (c : Chain) (pid dexKey mktKey : Pubkey) (d m : ChainAcct) (distinct : dexKey ≠ mktKey)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (do' : d.owner = pid) (mo : m.owner = pid)
    (ds : d.data.size = Dex.size.toNat) (ms : m.data.size = Market.size.toNat) (dm : (dexOf d).magic = MAGIC_DEX)
    (mm : (marketOf m).magic = MAGIC_MARKET) (linked : (marketOf m).dex = dexKey)
    (wind : (marketOf m).status = STATUS_WINDDOWN) (ol : (marketOf m).oiLong = 0) (os : (marketOf m).oiShort = 0)
    (rl : (marketOf m).rawBasisLong = 0) (rs : (marketOf m).rawBasisShort = 0) (flat : (marketOf m).activeLegs = 0)
    (pnl : (marketOf m).totalPosPnl ≠ 0) (hc : ChainDataBounded c) :
    ∃ c3, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c3 ∧
      ChainDataBounded c3 ∧ c3.slot = c.slot ∧ (∀ key, key ≠ dexKey → key ≠ mktKey → c3.accts key =
        c.accts key) ∧
      ∃ d' m', c3.accts dexKey = some d' ∧ c3.accts mktKey = some m' ∧ d'.owner = pid ∧ m'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ dexOf d' = dexOf d ∧
        marketOf m' = { marketOf m with
          status := STATUS_RESOLVED
          resolvedNum := min (marketOf m).realizedPool (marketOf m).totalPosPnl
          resolvedDen := (marketOf m).totalPosPnl
          insFronted := 0 }
 := by
  have hB : AgaveTxBounds c (resolveMetas dexKey mktKey) [] resolveIx :=
    bounds_of_cdb c _ _ hc (by simp [resolveMetas]) (by decide)
  obtain ⟨t, hOk, hpost⟩ := op16_resolveMarket_constructive c pid dexKey mktKey d m distinct hd hm do' mo ds ms
    dm mm linked wind ol os rl rs flat pnl hB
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
    (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct) (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflKey].Nodup) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexOf d).magic = MAGIC_DEX ∧ (marketOf m).magic = MAGIC_MARKET ∧
      (headerOf f).magic = MAGIC_PORTFOLIO)
    (linked : (marketOf m).dex = dexKey ∧ (headerOf f).dex = dexKey)
    (resolved : (marketOf m).status = STATUS_RESOLVED) (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : firstMatchingLeg f idx (marketOf m).marketId) (target : let l := legOf f idx.toNat
      l.active ≠ 0 ∧ l.marketId = (marketOf m).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (den : (marketOf m).resolvedDen ≠ 0) (payFits : (legOf f idx.toNat).posPnl.toNat *
        (marketOf m).resolvedNum.toNat / (marketOf m).resolvedDen.toNat < 2 ^ 64)
    (payPool : (legOf f idx.toNat).posPnl.toNat *
        (marketOf m).resolvedNum.toNat / (marketOf m).resolvedDen.toNat ≤ (marketOf m).realizedPool.toNat)
    (payResidual : (legOf f idx.toNat).posPnl.toNat *
        (marketOf m).resolvedNum.toNat / (marketOf m).resolvedDen.toNat ≤ (dexOf d).totalResidual.toNat)
    (capFits : (headerOf f).capital.toNat + (legOf f idx.toNat).posPnl.toNat *
        (marketOf m).resolvedNum.toNat / (marketOf m).resolvedDen.toNat < 2 ^ 64)
    (totalCapFits : (dexOf d).totalCapital.toNat + (legOf f idx.toNat).posPnl.toNat *
        (marketOf m).resolvedNum.toNat / (marketOf m).resolvedDen.toNat < 2 ^ 64)
    (pnlRemains : (legOf f idx.toNat).posPnl.toNat <
      (marketOf m).totalPosPnl.toNat) :
    ∃ c4, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c4 ∧
      ChainDataBounded c4 ∧ c4.slot = c.slot ∧ let pay : UInt64 := UInt64.ofNat ((legOf f idx.toNat).posPnl.toNat *
        (marketOf m).resolvedNum.toNat / (marketOf m).resolvedDen.toNat)
      (∃ d' m' f', c4.accts dexKey = some d' ∧ c4.accts mktKey = some m' ∧ c4.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        dexOf d' = { dexOf d with
          totalResidual := (dexOf d).totalResidual - pay
          totalCapital := (dexOf d).totalCapital + pay } ∧ marketOf m' = { marketOf m with
          realizedPool := (marketOf m).realizedPool - pay
          totalPosPnl := (marketOf m).totalPosPnl - (legOf f idx.toNat).posPnl } ∧ headerOf f' = { headerOf f with
          capital := (headerOf f).capital + pay } ∧ legOf f' idx.toNat = (if (legOf f idx.toNat).lockedMm = 0
            then Core.Kernels.Specs.zeroLeg
            else { legOf f idx.toNat with posPnl := 0 }) ∧ (∀ j, j < 8 → j ≠ idx.toNat → legOf f' j = legOf
              f j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → c4.accts key = c.accts key
 := by
  have hB : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] op17Ix :=
    bounds_of_cdb c _ _ hc (by simp [op17Metas]) (by decide)
  obtain ⟨t, hOk, hpost, hrest⟩ := op17_claimResolved_constructive c pid dexKey mktKey pflKey d m f hB distinct
    hd hm hf owner size magic linked resolved idx idxLt first target den payFits payPool payResidual capFits
    totalCapFits pnlRemains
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

set_option hygiene false in
local macro "withPolicy " step:ident : term =>
  `($step (isOffCurve := isOffCurve) (isProgPda := isProgPda) (allowedSigners := allowedSigners)
    (allowedInboundPdas := allowedInboundPdas) (matcherIxGuard := matcherIxGuard))

section Prefix
variable {isOffCurve : IsOffCurvePda}
  {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop} {matcherIxGuard : ByteArray → Prop}

/-- `StartWindDown → ClearDeadLeg → ResolveMarket` on one portfolio of an empty-OI market. -/
theorem prefixClear (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (hc : ChainDataBounded c) (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexOf d).magic = MAGIC_DEX ∧ (marketOf m).magic = MAGIC_MARKET ∧
      (headerOf f).magic = MAGIC_PORTFOLIO)
    (linked : (marketOf m).dex = dexKey ∧ (headerOf f).dex = dexKey)
    (active : (marketOf m).status = STATUS_ACTIVE)
    (stale : (marketOf m).lastOracleSlot.toNat + (marketOf m).maxStaleness.toNat < c.slot.toNat)
    (idx : UInt64) (idxLt : idx.toNat < 8) (first : firstMatchingLeg f idx (marketOf m).marketId)
    (target : let l := legOf f idx.toNat
      l.active ≠ 0 ∧ l.marketId = (marketOf m).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settled : settledLeg (legOf f idx.toNat) (marketOf m))
    (ol : (marketOf m).oiLong = 0) (os : (marketOf m).oiShort = 0)
    (rbEq : (legOf f idx.toNat).rawBasis = (if (legOf f idx.toNat).side = SIDE_LONG
        then (marketOf m).rawBasisLong else (marketOf m).rawBasisShort))
    (rbOther : (if (legOf f idx.toNat).side = SIDE_LONG
        then (marketOf m).rawBasisShort else (marketOf m).rawBasisLong) = 0)
    (legsOne : (marketOf m).activeLegs = 1) (pnl : (marketOf m).totalPosPnl ≠ 0)
    (mmFits : marginFits (headerOf f).totalMm (legOf f idx.toNat).cachedMm (marketOf m).minMm)
    (imFits : marginFits (headerOf f).totalIm (legOf f idx.toNat).cachedIm (marketOf m).minMm)
    (lockFits : (legOf f idx.toNat).lockedMm.toNat ≤ (headerOf f).totalLockedMm.toNat)
    (capFits : (headerOf f).capital.toNat + (headerOf f).totalLockedMm.toNat < 2 ^ 64) :
    ∃ c3, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c3 ∧
      ChainDataBounded c3 ∧ c3.slot = c.slot ∧
      (∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → c3.accts key = c.accts key) ∧
      ∃ d' m' f', c3.accts dexKey = some d' ∧ c3.accts mktKey = some m' ∧ c3.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        marketOf m' = resolvedM (clearedM (windM (marketOf m))
          (legOf f idx.toNat)) ∧ headerOf f' = clearedH (headerOf f) (legOf f idx.toNat) ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = Core.Kernels.Specs.zeroLeg ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) := by
  have hdm : dexKey ≠ mktKey := fun h => by simp [h] at distinct
  have hdf : dexKey ≠ pflKey := fun h => by simp [h] at distinct
  have hmf : mktKey ≠ pflKey := fun h => by simp [h] at distinct
  -- Op 14
  obtain ⟨c1, tr1, cdb1, sl1, ⟨a1, ha1, o1, s1, r1⟩, fr1⟩ :=
    (withPolicy step14) c mktKey m hc hm owner.2.1 size.2.1 magic.2.1 active stale
  have e1 : marketOf a1 = windM (marketOf m) := r1
  have hd1 : c1.accts dexKey = some d := (fr1 _ hdm).trans hd
  have hf1 : c1.accts pflKey = some f := (fr1 _ hmf.symm).trans hf
  -- Op 13
  obtain ⟨c2, tr2, cdb2, sl2, ⟨d2, m2, f2, hd2, hm2, hf2, od2, om2, of2, sd2, sm2, sf2, rd2, rm2,
      rf2, rz2, ro2⟩, fr2⟩ :=
    (withPolicy step13) c1 pid dexKey mktKey pflKey d a1 f cdb1 distinct hd1 ha1 hf1
      ⟨owner.1, o1, owner.2.2⟩ ⟨size.1, s1, size.2.2⟩
      ⟨magic.1, by rw [e1]; exact magic.2.1, magic.2.2⟩
      ⟨by rw [e1]; exact linked.1, linked.2⟩
      (Or.inr (by rw [e1]; rfl)) idx idxLt (by rw [e1]; exact first) (by rw [e1]; exact target)
      (by rw [e1]; exact settled)
      (by simp only [e1, windM, ol, os, ite_self])
      (by
        rw [e1]
        exact Nat.le_of_eq (congrArg UInt64.toNat rbEq))
      (by
        rw [e1]
        change 0 < (marketOf m).activeLegs.toNat
        rw [legsOne]
        decide)
      (by rw [e1]; exact mmFits) (by rw [e1]; exact imFits) lockFits capFits
  have e2 : marketOf m2 = clearedM (windM (marketOf m)) (legOf f idx.toNat) := by
    rw [rm2, e1]; rfl
  -- Op 16
  obtain ⟨c3, tr3, cdb3, sl3, fr3, d3, m3, hd3, hm3, od3, om3, sd3, sm3, rd3, rm3⟩ :=
    (withPolicy step16) c2 pid dexKey mktKey d2 m2 hdm hd2 hm2 od2 om2
      (sd2.trans size.1) (sm2.trans s1)
      (by rw [rd2]; exact magic.1)
      (by rw [e2, clearedM_magic]; exact magic.2.1)
      (by rw [e2, clearedM_dex]; exact linked.1)
      (by rw [e2, clearedM_status]; rfl)
      (by rw [e2, clearedM_oiLong]; exact ol)
      (by rw [e2, clearedM_oiShort]; exact os)
      (by rw [e2]; exact clearedM_rawBasisLong _ _ rbEq rbOther)
      (by rw [e2]; exact clearedM_rawBasisShort _ _ rbEq rbOther)
      (by rw [e2, clearedM_activeLegs]; change (marketOf m).activeLegs - 1 = 0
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
  · exact rd3.trans rd2
  · rw [rm3, e2]; rfl

/-- Claimable payout of leg `l` against resolved market record `M`. -/
def payOf (l : Leg) (M : Market) : Nat :=
  l.posPnl.toNat * M.resolvedNum.toNat / M.resolvedDen.toNat

/-- `StartWindDown → ResolveMarket → ClaimResolved` on an empty market with a flat claimant leg. -/
theorem prefixClaim (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (hc : ChainDataBounded c) (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexOf d).magic = MAGIC_DEX ∧ (marketOf m).magic = MAGIC_MARKET ∧
      (headerOf f).magic = MAGIC_PORTFOLIO)
    (linked : (marketOf m).dex = dexKey ∧ (headerOf f).dex = dexKey)
    (active : (marketOf m).status = STATUS_ACTIVE)
    (stale : (marketOf m).lastOracleSlot.toNat + (marketOf m).maxStaleness.toNat < c.slot.toNat)
    (ol : (marketOf m).oiLong = 0) (os : (marketOf m).oiShort = 0) (rl : (marketOf m).rawBasisLong = 0)
    (rs : (marketOf m).rawBasisShort = 0) (flat : (marketOf m).activeLegs = 0)
    (pnl : (marketOf m).totalPosPnl ≠ 0) (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : firstMatchingLeg f idx (marketOf m).marketId) (target : let l := legOf f idx.toNat
      l.active ≠ 0 ∧ l.marketId = (marketOf m).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (payFits : payOf (legOf f idx.toNat)
      (resolvedM (windM (marketOf m))) < 2 ^ 64)
    (payPool : payOf (legOf f idx.toNat)
      (resolvedM (windM (marketOf m))) ≤ (marketOf m).realizedPool.toNat)
    (payResidual : payOf (legOf f idx.toNat)
      (resolvedM (windM (marketOf m))) ≤ (dexOf d).totalResidual.toNat)
    (capFits : (headerOf f).capital.toNat + payOf (legOf f idx.toNat)
        (resolvedM (windM (marketOf m))) < 2 ^ 64)
    (totalCapFits : (dexOf d).totalCapital.toNat + payOf (legOf f idx.toNat)
        (resolvedM (windM (marketOf m))) < 2 ^ 64)
    (pnlRemains : (legOf f idx.toNat).posPnl.toNat <
      (marketOf m).totalPosPnl.toNat) :
    ∃ c4, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c4 ∧
      ChainDataBounded c4 ∧ c4.slot = c.slot ∧
      (∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → c4.accts key = c.accts key) ∧
      let l := legOf f idx.toNat
      let M3 := resolvedM (windM (marketOf m))
      let pay : UInt64 := UInt64.ofNat (payOf l M3)
      ∃ d' m' f', c4.accts dexKey = some d' ∧ c4.accts mktKey = some m' ∧ c4.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        dexOf d' = { dexOf d with
          totalResidual := (dexOf d).totalResidual - pay
          totalCapital := (dexOf d).totalCapital + pay } ∧ marketOf m' = { M3 with
          realizedPool := M3.realizedPool - pay
          totalPosPnl := M3.totalPosPnl - l.posPnl } ∧ headerOf f' = { headerOf f with
          capital := (headerOf f).capital + pay } ∧ legOf f' idx.toNat =
          (if l.lockedMm = 0 then Core.Kernels.Specs.zeroLeg else { l with posPnl := 0 }) ∧
        (∀ j, j < 8 → j ≠ idx.toNat → legOf f' j = legOf f j) := by
  have hdm : dexKey ≠ mktKey := fun h => by simp [h] at distinct
  have hdf : dexKey ≠ pflKey := fun h => by simp [h] at distinct
  have hmf : mktKey ≠ pflKey := fun h => by simp [h] at distinct
  obtain ⟨c1, tr1, cdb1, sl1, ⟨a1, ha1, o1, s1, r1⟩, fr1⟩ :=
    (withPolicy step14) c mktKey m hc hm owner.2.1 size.2.1 magic.2.1 active stale
  have e1 : marketOf a1 = windM (marketOf m) := r1
  have hd1 : c1.accts dexKey = some d := (fr1 _ hdm).trans hd
  have hf1 : c1.accts pflKey = some f := (fr1 _ hmf.symm).trans hf
  obtain ⟨c2, tr2, cdb2, sl2, fr2, d2, m2, hd2, hm2, od2, om2, sd2, sm2, rd2, rm2⟩ :=
    (withPolicy step16) c1 pid dexKey mktKey d a1 hdm hd1 ha1 owner.1 o1
      size.1 s1 magic.1 (by rw [e1]; exact magic.2.1) (by rw [e1]; exact linked.1)
      (by rw [e1]; rfl) (by rw [e1]; exact ol) (by rw [e1]; exact os)
      (by rw [e1]; exact rl) (by rw [e1]; exact rs) (by rw [e1]; exact flat)
      (by rw [e1]; exact pnl) cdb1
  have e2 : marketOf m2 = resolvedM (windM (marketOf m)) := by
    rw [rm2, e1]; rfl
  have hf2 : c2.accts pflKey = some f := (fr2 _ hdf.symm hmf.symm).trans hf1
  obtain ⟨c4, tr4, cdb4, sl4, ⟨d4, m4, f4, hd4, hm4, hf4, od4, om4, of4, sd4, sm4, sf4, rd4, rm4,
      rf4, rz4, ro4⟩, fr4⟩ :=
    (withPolicy step17) c2 pid dexKey mktKey pflKey d2 m2 f cdb2 distinct hd2 hm2 hf2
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
    (hc : ChainDataBounded c) (distinct : [dexKey, mktKey, pflA, pflB].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hA : c.accts pflA = some fA) (hB : c.accts pflB = some fB)
    (owner : d.owner = pid ∧ m.owner = pid ∧ fA.owner = pid ∧ fB.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      fA.data.size = portfolioLayout.totalSize.toNat ∧ fB.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexOf d).magic = MAGIC_DEX ∧ (marketOf m).magic = MAGIC_MARKET ∧
      (headerOf fA).magic = MAGIC_PORTFOLIO ∧ (headerOf fB).magic = MAGIC_PORTFOLIO)
    (linked : (marketOf m).dex = dexKey ∧ (headerOf fA).dex = dexKey ∧ (headerOf fB).dex = dexKey)
    (active : (marketOf m).status = STATUS_ACTIVE)
    (stale : (marketOf m).lastOracleSlot.toNat + (marketOf m).maxStaleness.toNat < c.slot.toNat)
    (idxA : UInt64) (idxALt : idxA.toNat < 8) (firstA : firstMatchingLeg fA idxA (marketOf m).marketId)
    (targetA : let l := legOf fA idxA.toNat
      l.active ≠ 0 ∧ l.marketId = (marketOf m).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settledA : settledLeg (legOf fA idxA.toNat) (marketOf m))
    (ol : (marketOf m).oiLong = 0) (os : (marketOf m).oiShort = 0)
    (rbEq : (legOf fA idxA.toNat).rawBasis = (if (legOf fA idxA.toNat).side = SIDE_LONG
        then (marketOf m).rawBasisLong else (marketOf m).rawBasisShort))
    (rbOther : (if (legOf fA idxA.toNat).side = SIDE_LONG
        then (marketOf m).rawBasisShort else (marketOf m).rawBasisLong) = 0)
    (legsOne : (marketOf m).activeLegs = 1) (pnl : (marketOf m).totalPosPnl ≠ 0)
    (mmFits : marginFits (headerOf fA).totalMm (legOf fA idxA.toNat).cachedMm (marketOf m).minMm)
    (imFits : marginFits (headerOf fA).totalIm (legOf fA idxA.toNat).cachedIm (marketOf m).minMm)
    (lockFits : (legOf fA idxA.toNat).lockedMm.toNat ≤ (headerOf fA).totalLockedMm.toNat)
    (capFitsA : (headerOf fA).capital.toNat + (headerOf fA).totalLockedMm.toNat < 2 ^ 64)
    (idxB : UInt64) (idxBLt : idxB.toNat < 8) (firstB : firstMatchingLeg fB idxB (marketOf m).marketId)
    (targetB : let l := legOf fB idxB.toNat
      l.active ≠ 0 ∧ l.marketId = (marketOf m).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (payFits : payOf (legOf fB idxB.toNat)
      (resolvedAfterClear (marketOf m) (legOf fA idxA.toNat)) < 2 ^ 64)
    (payPool : payOf (legOf fB idxB.toNat)
      (resolvedAfterClear (marketOf m) (legOf fA idxA.toNat)) ≤ (marketOf m).realizedPool.toNat)
    (payResidual : payOf (legOf fB idxB.toNat)
      (resolvedAfterClear (marketOf m) (legOf fA idxA.toNat)) ≤ (dexOf d).totalResidual.toNat)
    (capFitsB : (headerOf fB).capital.toNat + payOf (legOf fB idxB.toNat)
        (resolvedAfterClear (marketOf m) (legOf fA idxA.toNat)) < 2 ^ 64)
    (totalCapFits : (dexOf d).totalCapital.toNat + payOf (legOf fB idxB.toNat)
        (resolvedAfterClear (marketOf m) (legOf fA idxA.toNat)) < 2 ^ 64)
    (pnlRemains : (legOf fB idxB.toNat).posPnl.toNat <
      (marketOf m).totalPosPnl.toNat) :
    ∃ c4, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c4 ∧
      ChainDataBounded c4 ∧ c4.slot = c.slot ∧
      (∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflA → key ≠ pflB → c4.accts key = c.accts key) ∧
      let lA := legOf fA idxA.toNat
      let lB := legOf fB idxB.toNat
      let M3 := resolvedAfterClear (marketOf m) lA
      let pay : UInt64 := UInt64.ofNat (payOf lB M3)
      ∃ d' m' a' b', c4.accts dexKey = some d' ∧ c4.accts mktKey = some m' ∧
        c4.accts pflA = some a' ∧ c4.accts pflB = some b' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ a'.owner = pid ∧ b'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        a'.data.size = fA.data.size ∧ b'.data.size = fB.data.size ∧ dexOf d' = { dexOf d with
          totalResidual := (dexOf d).totalResidual - pay
          totalCapital := (dexOf d).totalCapital + pay } ∧ marketOf m' = { M3 with
          realizedPool := M3.realizedPool - pay
          totalPosPnl := M3.totalPosPnl - lB.posPnl } ∧ headerOf a' = clearedH (headerOf fA) lA ∧
        legOf a' idxA.toNat = Core.Kernels.Specs.zeroLeg ∧ (∀ j, j < 8 → j ≠ idxA.toNat →
          legOf a' j = legOf fA j) ∧ headerOf b' = { headerOf fB with
          capital := (headerOf fB).capital + pay } ∧ legOf b' idxB.toNat =
          (if lB.lockedMm = 0 then Core.Kernels.Specs.zeroLeg else { lB with posPnl := 0 }) ∧
        (∀ j, j < 8 → j ≠ idxB.toNat → legOf b' j = legOf fB j) := by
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
    (withPolicy prefixClear) c pid dexKey mktKey pflA d m fA hc distA hd hm hA
      ⟨owner.1, owner.2.1, owner.2.2.1⟩ ⟨size.1, size.2.1, size.2.2.1⟩
      ⟨magic.1, magic.2.1, magic.2.2.1⟩ ⟨linked.1, linked.2.1⟩ active stale idxA idxALt firstA
      targetA settledA ol os rbEq rbOther legsOne pnl mmFits imFits lockFits capFitsA
  change dexOf d3 = dexOf d at rd3
  have e3 : marketOf m3 = resolvedAfterClear (marketOf m) (legOf fA idxA.toNat) :=
    rm3
  have hB3 : c3.accts pflB = some fB := (fr3 _ hdB.symm hmB.symm hAB.symm).trans hB
  -- Op 17 (B)
  obtain ⟨c4, tr4, cdb4, sl4, ⟨d4, m4, b4, hd4, hm4, hb4, od4, om4, ob4, sd4, sm4, sb4, rd4, rm4,
      rb4, rz4, ro4⟩, fr4⟩ :=
    (withPolicy step17) c3 pid dexKey mktKey pflB d3 m3 fB cdb3 distB hd3 hm3 hB3
      ⟨od3, om3, owner.2.2.2⟩ ⟨sd3.trans size.1, sm3.trans size.2.1, size.2.2.2⟩
      ⟨by rw [rd3]; exact magic.1, by rw [e3, resolvedAfterClear_magic]; exact magic.2.1, magic.2.2.2⟩
      ⟨by rw [e3, resolvedAfterClear_dex]; exact linked.1, linked.2.2⟩ (by rw [e3]; rfl) idxB idxBLt
      (by rw [e3, resolvedAfterClear_marketId]; exact firstB)
      (by rw [e3, resolvedAfterClear_marketId]; exact targetB)
      (by rw [e3, resolvedAfterClear_den]; exact pnl)
      (by rw [e3]; exact payFits) (by rw [e3, resolvedAfterClear_realizedPool]; exact payPool)
      (by rw [e3, rd3]; exact payResidual) (by rw [e3]; exact capFitsB)
      (by rw [e3, rd3]; exact totalCapFits) (by rw [e3, resolvedAfterClear_totalPosPnl]; exact pnlRemains)
  have ha4 : c4.accts pflA = some a3 := (fr4 _ hdA.symm hmA.symm hAB).trans ha3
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
  (dexOf d).quoteMint = mintKey ∧
  (dexOf d).vaultPda = vaultKey ∧
  amount.toNat ≤ (dexOf d).vaultBalance.toNat ∧
  (vlt.owner = splTokenProgId ∧ mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId) ∧
  (vlt.data.size = 165 ∧ mnt.data.size = 82 ∧ dst.data.size = 165) ∧
  byteArrayRead mnt.data 45 = 1 ∧
  byteArrayRead mnt.data 44 = (dexOf d).decimals ∧
  byteArrayRead vlt.data 108 = 1 ∧ byteArrayRead dst.data 108 = 1 ∧
  byteArrayReadPubkey vlt.data 0 = mintKey ∧ byteArrayReadPubkey dst.data 0 = mintKey ∧
  byteArrayReadU32 vlt.data 109 = 0 ∧ byteArrayReadU32 dst.data 109 = 0 ∧
  byteArrayReadPubkey vlt.data 32 = vaultKey ∧
  amount.toNat ≤ vlt.splAmount.toNat ∧
  dst.splAmount.toNat + amount.toNat < 2 ^ 64 ∧
  pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey (dexOf d).vaultBump)
    (pubkeyToBytes pid) = pubkeyToBytes vaultKey ∧
  ConcreteIsOffCurvePda vaultKey

private theorem withdrawWithFacts {c : Chain}
    {pid dexKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey}
    {d f dst mnt vlt : ChainAcct} {ix : ByteArray} {amount : UInt64}
    (hc : ChainDataBounded c) (distinct : [dexKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f)
    (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt) (hvlt : c.accts vaultKey = some vlt)
    (owner : d.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexOf d).magic = MAGIC_DEX ∧ (headerOf f).magic = MAGIC_PORTFOLIO)
    (linked : (headerOf f).dex = dexKey ∧ (headerOf f).owner = ownerKey)
    (flat : ∀ j : UInt64, j.toNat < 8 → (legOf f j.toNat).active = 0 ∨ (legOf f j.toNat).side = SIDE_FLAT)
    (capGe : amount.toNat ≤ (headerOf f).capital.toNat)
    (noOv : (headerOf f).capital.toNat - amount.toNat + (headerOf f).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (headerOf f).totalIm.toNat ≤
      (headerOf f).capital.toNat - amount.toNat + (headerOf f).totalLockedMm.toNat)
    (totCapGe : amount.toNat ≤ (dexOf d).totalCapital.toNat)
    (spl : WithdrawSplFacts pid dexKey mintKey vaultKey tokKey d dst mnt vlt ix amount)
    (hSign : allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey) :
    let metas := withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerKey] ix pid) = .ok () t ∧
      ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
        matcherIxGuard c (commitTx c metas [ownerKey] t) [ownerKey] ∧
      WithdrawPost c (commitTx c metas [ownerKey] t) pid dexKey pflKey destKey vaultKey d f dst vlt amount := by
  obtain ⟨⟨ixOp, ixLen, ixSz, ixAmt, amtPos⟩, tokId, dexMint, dexVault, vaultBalGe, splOwn, splSz,
    mintInit, mintDec, vaultSt, destSt, vaultMint, destMint, vaultNN, destNN, vaultAuth,
    splBal, splNoOv, pda, offCurve⟩ := spl
  have bounds : AgaveTxBounds c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey)
      [ownerKey] ix := agaveTxBounds_of_chainDataBounded c _ _ ix hc (by change 7 ≤ MAX_TX_ACCOUNTS; decide) ixSz
  obtain ⟨t, run, step, post⟩ := op7_withdraw_constructive c pid dexKey pflKey ownerKey destKey mintKey
    vaultKey tokKey d f dst mnt vlt ix amount bounds distinct hd hf hdst hmnt hvlt ixOp ixLen ixAmt
    amtPos owner size magic linked tokId dexMint dexVault flat capGe noOv imOk totCapGe vaultBalGe
    splOwn splSz mintInit mintDec vaultSt destSt vaultMint destMint vaultNN destNN vaultAuth
    splBal splNoOv pda offCurve
  exact ⟨t, run, step _ _ _ _ _ hSign, post⟩

theorem constructive_outage_exit_clear_to_withdraw
    (c : Chain) (pid dexKey mktKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (d m f dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64) (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt) (hvlt : c.accts vaultKey = some vlt)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexOf d).magic = MAGIC_DEX ∧ (marketOf m).magic = MAGIC_MARKET ∧
      (headerOf f).magic = MAGIC_PORTFOLIO)
    (linked : (marketOf m).dex = dexKey ∧ (headerOf f).dex = dexKey) (pflOwner : (headerOf f).owner = ownerKey)
    (active : (marketOf m).status = STATUS_ACTIVE)
    (stale : (marketOf m).lastOracleSlot.toNat + (marketOf m).maxStaleness.toNat < c.slot.toNat)
    (idx : UInt64) (idxLt : idx.toNat < 8) (first : firstMatchingLeg f idx (marketOf m).marketId)
    (target : let l := legOf f idx.toNat
      l.active ≠ 0 ∧ l.marketId = (marketOf m).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settled : settledLeg (legOf f idx.toNat) (marketOf m))
    (ol : (marketOf m).oiLong = 0) (os : (marketOf m).oiShort = 0)
    (rbEq : (legOf f idx.toNat).rawBasis = (if (legOf f idx.toNat).side = SIDE_LONG
        then (marketOf m).rawBasisLong else (marketOf m).rawBasisShort))
    (rbOther : (if (legOf f idx.toNat).side = SIDE_LONG
        then (marketOf m).rawBasisShort else (marketOf m).rawBasisLong) = 0)
    (legsOne : (marketOf m).activeLegs = 1) (pnl : (marketOf m).totalPosPnl ≠ 0)
    (mmFits : marginFits (headerOf f).totalMm (legOf f idx.toNat).cachedMm (marketOf m).minMm)
    (imFits : marginFits (headerOf f).totalIm (legOf f idx.toNat).cachedIm (marketOf m).minMm)
    (lockFits : (legOf f idx.toNat).lockedMm.toNat ≤ (headerOf f).totalLockedMm.toNat)
    (capFits : (headerOf f).capital.toNat + (headerOf f).totalLockedMm.toNat < 2 ^ 64)
    (otherFlat : ∀ j : UInt64, j.toNat < 8 → j ≠ idx → (legOf f j.toNat).active = 0 ∨
      (legOf f j.toNat).side = SIDE_FLAT)
    (spl : WithdrawSplFacts pid dexKey mintKey vaultKey tokKey d dst mnt vlt ix amount)
    (hSign : allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey)
    (totCapGe : amount.toNat ≤ (dexOf d).totalCapital.toNat) (capGe : amount.toNat ≤ (clearedH (headerOf f)
      (legOf f idx.toNat)).capital.toNat)
    (noOv : ((clearedH (headerOf f)
        (legOf f idx.toNat)).capital.toNat - amount.toNat) + (clearedH (headerOf f)
        (legOf f idx.toNat)).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (clearedH (headerOf f)
        (legOf f idx.toNat)).totalIm.toNat ≤ ((clearedH (headerOf f)
        (legOf f idx.toNat)).capital.toNat - amount.toNat) + (clearedH (headerOf f)
        (legOf f idx.toNat)).totalLockedMm.toNat) :
    ∃ cPre t, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cPre ∧
      Core.dispatch ACC_MEM_LO (serializeTx cPre
        (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] ix pid) = .ok () t ∧
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c
        (commitTx cPre (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey)
          [ownerKey] t) ∧
      let post := commitTx cPre (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey)
        [ownerKey] t
      ∃ m' d' f' vlt' dst', post.accts mktKey = some m' ∧ post.accts dexKey = some d' ∧
        post.accts pflKey = some f' ∧ post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧
        marketOf m' = resolvedM (clearedM (windM (marketOf m))
          (legOf f idx.toNat)) ∧ (dexOf d').totalCapital = (dexOf d).totalCapital - amount ∧
        (headerOf f').capital = (clearedH (headerOf f)
            (legOf f idx.toNat)).capital - amount ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  have dist3 : [dexKey, mktKey, pflKey].Nodup := distinct.sublist (by simp)
  have dist7 : [dexKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup :=
    distinct.sublist (by simp)
  have ne (k : Pubkey) (hk : k ∈ [ownerKey, destKey, mintKey, vaultKey, tokKey]) :
      k ≠ dexKey ∧ k ≠ mktKey ∧ k ≠ pflKey := by
    have h := (List.nodup_append.mp (show ([dexKey, mktKey, pflKey] ++
      [ownerKey, destKey, mintKey, vaultKey, tokKey]).Nodup from distinct)).2.2
    exact ⟨(h dexKey (by simp) k hk).symm, (h mktKey (by simp) k hk).symm, (h pflKey (by simp) k hk).symm⟩
  obtain ⟨c3, tr3, cdb3, sl3, fr3, d3, m3, f3, hd3, hm3, hf3, od3, om3, of3, sd3, sm3, sf3, rd3, rm3,
      rf3, rz3, ro3⟩ :=
    (withPolicy prefixClear) c pid dexKey mktKey pflKey d m f hc dist3 hd hm hf owner
      size magic linked active stale idx idxLt first target settled ol os rbEq rbOther legsOne pnl
      mmFits imFits lockFits capFits
  change dexOf d3 = dexOf d at rd3
  change legOf f3 idx.toNat = Core.Kernels.Specs.zeroLeg at rz3
  change ∀ j, j < 8 → j ≠ idx.toNat → legOf f3 j = legOf f j at ro3
  have keep {k : Pubkey} {a : ChainAcct} (hk : k ∈ [ownerKey, destKey, mintKey, vaultKey, tokKey])
      (ha : c.accts k = some a) : c3.accts k = some a := by
    obtain ⟨h1, h2, h3⟩ := ne k hk
    exact (fr3 k h1 h2 h3).trans ha
  have spl' : WithdrawSplFacts pid dexKey mintKey vaultKey tokKey d3 dst mnt vlt ix amount := by
    simpa only [WithdrawSplFacts, rd3] using spl
  obtain ⟨t, hOk, step, fr7, post7⟩ := withdrawWithFacts
    (isProgPda := isProgPda) (allowedInboundPdas := allowedInboundPdas) (matcherIxGuard := matcherIxGuard)
    cdb3 dist7 hd3 hf3 (keep (by simp) hdst) (keep (by simp) hmnt) (keep (by simp) hvlt)
    ⟨od3, of3⟩ ⟨sd3.trans size.1, sf3.trans size.2.2⟩
    ⟨by rw [rd3]; exact magic.1, by rw [rf3]; exact magic.2.2⟩
    ⟨by rw [rf3]; exact linked.2, by rw [rf3]; exact pflOwner⟩
    (by
      intro j hj
      by_cases hji : j = idx
      · subst hji; exact Or.inl (by rw [rz3]; rfl)
      · have hne : j.toNat ≠ idx.toNat := fun e => hji (UInt64.toNat_inj.mp e)
        rw [ro3 j.toNat hj hne]; exact otherFlat j hj hji)
    (by rwa [rf3]) (by rwa [rf3]) (by rwa [rf3]) (by rwa [rd3]) spl' hSign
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

private theorem claimFlat {old post : ChainAcct} {idx : UInt64}
    (side : (legOf old idx.toNat).side = SIDE_FLAT)
    (cleared : legOf post idx.toNat = if (legOf old idx.toNat).lockedMm = 0 then Core.Kernels.Specs.zeroLeg
      else { legOf old idx.toNat with posPnl := 0 })
    (untouched : ∀ j, j < 8 → j ≠ idx.toNat → legOf post j = legOf old j)
    (flat : ∀ j : UInt64, j.toNat < 8 → j ≠ idx → (legOf old j.toNat).active = 0 ∨
      (legOf old j.toNat).side = SIDE_FLAT) :
    ∀ j : UInt64, j.toNat < 8 → (legOf post j.toNat).active = 0 ∨ (legOf post j.toNat).side = SIDE_FLAT := by
  intro j hj
  by_cases eq : j = idx
  · subst j
    rw [cleared]
    split
    · exact Or.inl rfl
    · exact Or.inr (leg_side_posPnl_zero _ side)
  · rw [untouched _ hj (fun h => eq (UInt64.toNat_inj.mp h))]
    exact flat j hj eq

theorem constructive_outage_exit_claim_to_withdraw
    (c : Chain) (pid dexKey mktKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (d m f dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64) (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt) (hvlt : c.accts vaultKey = some vlt)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexOf d).magic = MAGIC_DEX ∧ (marketOf m).magic = MAGIC_MARKET ∧
      (headerOf f).magic = MAGIC_PORTFOLIO)
    (linked : (marketOf m).dex = dexKey ∧ (headerOf f).dex = dexKey) (pflOwner : (headerOf f).owner = ownerKey)
    (active : (marketOf m).status = STATUS_ACTIVE)
    (stale : (marketOf m).lastOracleSlot.toNat + (marketOf m).maxStaleness.toNat < c.slot.toNat)
    (ol : (marketOf m).oiLong = 0) (os : (marketOf m).oiShort = 0) (rl : (marketOf m).rawBasisLong = 0)
    (rs : (marketOf m).rawBasisShort = 0) (flat : (marketOf m).activeLegs = 0)
    (pnl : (marketOf m).totalPosPnl ≠ 0) (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : firstMatchingLeg f idx (marketOf m).marketId) (target : let l := legOf f idx.toNat
      l.active ≠ 0 ∧ l.marketId = (marketOf m).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (payFits : payOf (legOf f idx.toNat)
      (resolvedM (windM (marketOf m))) < 2 ^ 64)
    (payPool : payOf (legOf f idx.toNat)
      (resolvedM (windM (marketOf m))) ≤ (marketOf m).realizedPool.toNat)
    (payResidual : payOf (legOf f idx.toNat)
      (resolvedM (windM (marketOf m))) ≤ (dexOf d).totalResidual.toNat)
    (capFits : (headerOf f).capital.toNat + payOf (legOf f idx.toNat)
        (resolvedM (windM (marketOf m))) < 2 ^ 64)
    (totalCapFits : (dexOf d).totalCapital.toNat + payOf (legOf f idx.toNat)
        (resolvedM (windM (marketOf m))) < 2 ^ 64)
    (pnlRemains : (legOf f idx.toNat).posPnl.toNat <
      (marketOf m).totalPosPnl.toNat)
    (otherFlat : ∀ j : UInt64, j.toNat < 8 → j ≠ idx → (legOf f j.toNat).active = 0 ∨
      (legOf f j.toNat).side = SIDE_FLAT)
    (spl : WithdrawSplFacts pid dexKey mintKey vaultKey tokKey d dst mnt vlt ix amount)
    (hSign : allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey)
    (totCapGe : amount.toNat ≤ ((dexOf d).totalCapital + UInt64.ofNat (payOf (legOf f idx.toNat)
        (resolvedM (windM (marketOf m))))).toNat)
    (capGe : amount.toNat ≤ ((headerOf f).capital + UInt64.ofNat (payOf (legOf f idx.toNat)
        (resolvedM (windM (marketOf m))))).toNat)
    (noOv : (((headerOf f).capital + UInt64.ofNat (payOf (legOf f idx.toNat)
          (resolvedM (windM (marketOf m))))).toNat - amount.toNat) + (headerOf f).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (headerOf f).totalIm.toNat ≤ (((headerOf f).capital + UInt64.ofNat (payOf (legOf f idx.toNat)
          (resolvedM (windM (marketOf m))))).toNat - amount.toNat) + (headerOf f).totalLockedMm.toNat) :
    let l := legOf f idx.toNat
    let M3 := resolvedM (windM (marketOf m))
    let pay : UInt64 := UInt64.ofNat (payOf l M3)
    ∃ cPre t, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cPre ∧
      Core.dispatch ACC_MEM_LO (serializeTx cPre
        (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] ix pid) = .ok () t ∧
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c
        (commitTx cPre (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey)
          [ownerKey] t) ∧
      let post := commitTx cPre (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey)
        [ownerKey] t
      ∃ m' d' f' vlt' dst', post.accts mktKey = some m' ∧ post.accts dexKey = some d' ∧
        post.accts pflKey = some f' ∧ post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧
        marketOf m' = { M3 with realizedPool := (M3.realizedPool - pay), totalPosPnl := (M3.totalPosPnl - l.posPnl) }
          ∧
        (dexOf d').totalCapital = ((dexOf d).totalCapital + pay) - amount ∧ (headerOf f').capital =
          ((headerOf f).capital + pay) - amount ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  have dist3 : [dexKey, mktKey, pflKey].Nodup := distinct.sublist (by simp)
  have dist7 : [dexKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup :=
    distinct.sublist (by simp)
  have ne (k : Pubkey) (hk : k ∈ [ownerKey, destKey, mintKey, vaultKey, tokKey]) :
      k ≠ dexKey ∧ k ≠ mktKey ∧ k ≠ pflKey := by
    have h := (List.nodup_append.mp (show ([dexKey, mktKey, pflKey] ++
      [ownerKey, destKey, mintKey, vaultKey, tokKey]).Nodup from distinct)).2.2
    exact ⟨(h dexKey (by simp) k hk).symm, (h mktKey (by simp) k hk).symm, (h pflKey (by simp) k hk).symm⟩
  obtain ⟨c3, tr3, cdb3, sl3, fr3, hc3⟩ :=
    (withPolicy prefixClaim) c pid dexKey mktKey pflKey d m f hc dist3 hd hm hf owner
      size magic linked active stale ol os rl rs flat pnl idx idxLt first target payFits payPool
      payResidual capFits totalCapFits pnlRemains
  obtain ⟨d3, m3, f3, hd3, hm3, hf3, od3, om3, of3, sd3, sm3, sf3, rd3, rm3, rf3, rz3, ro3⟩ := hc3
  have keep {k : Pubkey} {a : ChainAcct} (hk : k ∈ [ownerKey, destKey, mintKey, vaultKey, tokKey])
      (ha : c.accts k = some a) : c3.accts k = some a := by
    obtain ⟨h1, h2, h3⟩ := ne k hk
    exact (fr3 k h1 h2 h3).trans ha
  have spl' : WithdrawSplFacts pid dexKey mintKey vaultKey tokKey d3 dst mnt vlt ix amount := by
    simpa only [WithdrawSplFacts, rd3] using spl
  obtain ⟨t, hOk, step, fr7, post7⟩ := withdrawWithFacts
    (isProgPda := isProgPda) (allowedInboundPdas := allowedInboundPdas) (matcherIxGuard := matcherIxGuard)
    cdb3 dist7 hd3 hf3 (keep (by simp) hdst) (keep (by simp) hmnt) (keep (by simp) hvlt)
    ⟨od3, of3⟩ ⟨sd3.trans size.1, sf3.trans size.2.2⟩
    ⟨by rw [rd3]; exact magic.1, by rw [rf3]; exact magic.2.2⟩
    ⟨by rw [rf3]; exact linked.2, by rw [rf3]; exact pflOwner⟩
    (claimFlat target.2.2.2.1 rz3 ro3 otherFlat)
    (by rwa [rf3]) (by rwa [rf3]) (by rwa [rf3]) (by rwa [rd3]) spl' hSign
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
    (d m fA fB dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64) (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflA, pflB, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hA : c.accts pflA = some fA) (hB : c.accts pflB = some fB)
    (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt) (hvlt : c.accts vaultKey = some vlt)
    (owner : d.owner = pid ∧ m.owner = pid ∧ fA.owner = pid ∧ fB.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      fA.data.size = portfolioLayout.totalSize.toNat ∧ fB.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexOf d).magic = MAGIC_DEX ∧ (marketOf m).magic = MAGIC_MARKET ∧
      (headerOf fA).magic = MAGIC_PORTFOLIO ∧ (headerOf fB).magic = MAGIC_PORTFOLIO)
    (linked : (marketOf m).dex = dexKey ∧ (headerOf fA).dex = dexKey ∧ (headerOf fB).dex = dexKey)
    (active : (marketOf m).status = STATUS_ACTIVE)
    (stale : (marketOf m).lastOracleSlot.toNat + (marketOf m).maxStaleness.toNat < c.slot.toNat)
    (idxA : UInt64) (idxALt : idxA.toNat < 8) (firstA : firstMatchingLeg fA idxA (marketOf m).marketId)
    (targetA : let l := legOf fA idxA.toNat
      l.active ≠ 0 ∧ l.marketId = (marketOf m).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settledA : settledLeg (legOf fA idxA.toNat) (marketOf m))
    (ol : (marketOf m).oiLong = 0) (os : (marketOf m).oiShort = 0)
    (rbEq : (legOf fA idxA.toNat).rawBasis = (if (legOf fA idxA.toNat).side = SIDE_LONG
        then (marketOf m).rawBasisLong else (marketOf m).rawBasisShort))
    (rbOther : (if (legOf fA idxA.toNat).side = SIDE_LONG
        then (marketOf m).rawBasisShort else (marketOf m).rawBasisLong) = 0)
    (legsOne : (marketOf m).activeLegs = 1) (pnl : (marketOf m).totalPosPnl ≠ 0)
    (mmFits : marginFits (headerOf fA).totalMm (legOf fA idxA.toNat).cachedMm (marketOf m).minMm)
    (imFits : marginFits (headerOf fA).totalIm (legOf fA idxA.toNat).cachedIm (marketOf m).minMm)
    (lockFits : (legOf fA idxA.toNat).lockedMm.toNat ≤ (headerOf fA).totalLockedMm.toNat)
    (capFitsA : (headerOf fA).capital.toNat + (headerOf fA).totalLockedMm.toNat < 2 ^ 64)
    (idxB : UInt64) (idxBLt : idxB.toNat < 8) (firstB : firstMatchingLeg fB idxB (marketOf m).marketId)
    (targetB : let l := legOf fB idxB.toNat
      l.active ≠ 0 ∧ l.marketId = (marketOf m).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (payFits : payOf (legOf fB idxB.toNat)
      (resolvedAfterClear (marketOf m) (legOf fA idxA.toNat)) < 2 ^ 64)
    (payPool : payOf (legOf fB idxB.toNat)
      (resolvedAfterClear (marketOf m) (legOf fA idxA.toNat)) ≤ (marketOf m).realizedPool.toNat)
    (payResidual : payOf (legOf fB idxB.toNat)
      (resolvedAfterClear (marketOf m) (legOf fA idxA.toNat)) ≤ (dexOf d).totalResidual.toNat)
    (capFitsB : (headerOf fB).capital.toNat + payOf (legOf fB idxB.toNat)
        (resolvedAfterClear (marketOf m) (legOf fA idxA.toNat)) < 2 ^ 64)
    (totalCapFits : (dexOf d).totalCapital.toNat + payOf (legOf fB idxB.toNat)
        (resolvedAfterClear (marketOf m) (legOf fA idxA.toNat)) < 2 ^ 64)
    (pnlRemains : (legOf fB idxB.toNat).posPnl.toNat <
      (marketOf m).totalPosPnl.toNat)
    (pflOwner : (headerOf fB).owner = ownerKey)
    (otherFlat : ∀ j : UInt64, j.toNat < 8 → j ≠ idxB → (legOf fB j.toNat).active = 0 ∨
      (legOf fB j.toNat).side = SIDE_FLAT)
    (spl : WithdrawSplFacts pid dexKey mintKey vaultKey tokKey d dst mnt vlt ix amount)
    (hSign : allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey)
    (totCapGe : amount.toNat ≤ ((dexOf d).totalCapital + UInt64.ofNat (payOf (legOf fB idxB.toNat)
        (resolvedAfterClear (marketOf m)
          (legOf fA idxA.toNat)))).toNat)
    (capGe : amount.toNat ≤ ((headerOf fB).capital + UInt64.ofNat (payOf (legOf fB idxB.toNat)
        (resolvedAfterClear (marketOf m)
          (legOf fA idxA.toNat)))).toNat)
    (noOv : (((headerOf fB).capital + UInt64.ofNat (payOf (legOf fB idxB.toNat)
          (resolvedAfterClear (marketOf m)
            (legOf fA idxA.toNat)))).toNat - amount.toNat) + (headerOf fB).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (headerOf fB).totalIm.toNat ≤ (((headerOf fB).capital + UInt64.ofNat (payOf (legOf fB idxB.toNat)
          (resolvedAfterClear (marketOf m)
            (legOf fA idxA.toNat)))).toNat - amount.toNat) + (headerOf fB).totalLockedMm.toNat) :
    let lA := legOf fA idxA.toNat
    let lB := legOf fB idxB.toNat
    let M3 := resolvedAfterClear (marketOf m) lA
    let pay : UInt64 := UInt64.ofNat (payOf lB M3)
    ∃ cPre t, AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cPre ∧
      Core.dispatch ACC_MEM_LO (serializeTx cPre
        (withdrawMetas dexKey pflB ownerKey destKey mintKey vaultKey tokKey) [ownerKey] ix pid) = .ok () t ∧
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c
        (commitTx cPre (withdrawMetas dexKey pflB ownerKey destKey mintKey vaultKey tokKey)
          [ownerKey] t) ∧
      let post := commitTx cPre (withdrawMetas dexKey pflB ownerKey destKey mintKey vaultKey tokKey)
        [ownerKey] t
      ∃ m' d' f' vlt' dst' a', post.accts mktKey = some m' ∧ post.accts dexKey = some d' ∧
        post.accts pflB = some f' ∧ post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧
        post.accts pflA = some a' ∧ headerOf a' = clearedH (headerOf fA) lA ∧
        legOf a' idxA.toNat = Core.Kernels.Specs.zeroLeg ∧
        marketOf m' = { M3 with realizedPool := (M3.realizedPool - pay), totalPosPnl := (M3.totalPosPnl - lB.posPnl)
          } ∧
        (dexOf d').totalCapital = ((dexOf d).totalCapital + pay) - amount ∧ (headerOf f').capital =
          ((headerOf fB).capital + pay) - amount ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  have distF : [dexKey, mktKey, pflA, pflB].Nodup := distinct.sublist (by simp)
  have dist7 : [dexKey, pflB, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup :=
    distinct.sublist (by simp)
  have ne (k : Pubkey) (hk : k ∈ [ownerKey, destKey, mintKey, vaultKey, tokKey]) :
      k ≠ dexKey ∧ k ≠ mktKey ∧ k ≠ pflA ∧ k ≠ pflB := by
    have h := (List.nodup_append.mp (show ([dexKey, mktKey, pflA, pflB] ++
      [ownerKey, destKey, mintKey, vaultKey, tokKey]).Nodup from distinct)).2.2
    exact ⟨(h dexKey (by simp) k hk).symm, (h mktKey (by simp) k hk).symm, (h pflA (by simp) k hk).symm, (h pflB
      (by simp) k hk).symm⟩
  obtain ⟨c3, tr3, cdb3, sl3, fr3, hc3⟩ :=
    (withPolicy prefixFull) c pid dexKey mktKey pflA pflB d m fA fB hc distF hd hm hA hB
      owner size magic linked active stale idxA idxALt firstA targetA settledA ol os rbEq rbOther
      legsOne pnl mmFits imFits lockFits capFitsA idxB idxBLt firstB targetB payFits payPool
      payResidual capFitsB totalCapFits pnlRemains
  obtain ⟨d3, m3, a3, b3, hd3, hm3, ha3, hb3, od3, om3, oa3, ob3, sd3, sm3, sa3, sb3, rd3, rm3, ra3,
    za3, oa3', rb3, zb3, ob3'⟩ := hc3
  have keep {k : Pubkey} {a : ChainAcct} (hk : k ∈ [ownerKey, destKey, mintKey, vaultKey, tokKey])
      (ha : c.accts k = some a) : c3.accts k = some a := by
    obtain ⟨h1, h2, h3, h4⟩ := ne k hk
    exact (fr3 k h1 h2 h3 h4).trans ha
  have spl' : WithdrawSplFacts pid dexKey mintKey vaultKey tokKey d3 dst mnt vlt ix amount := by
    simpa only [WithdrawSplFacts, rd3] using spl
  obtain ⟨t, hOk, step, fr7, post7⟩ := withdrawWithFacts
    (isProgPda := isProgPda) (allowedInboundPdas := allowedInboundPdas) (matcherIxGuard := matcherIxGuard)
    cdb3 dist7 hd3 hb3 (keep (by simp) hdst) (keep (by simp) hmnt) (keep (by simp) hvlt)
    ⟨od3, ob3⟩ ⟨sd3.trans size.1, sb3.trans size.2.2.2⟩
    ⟨by rw [rd3]; exact magic.1, by rw [rb3]; exact magic.2.2.2⟩
    ⟨by rw [rb3]; exact linked.2.2, by rw [rb3]; exact pflOwner⟩
    (claimFlat targetB.2.2.2.1 zb3 ob3' otherFlat)
    (by rwa [rb3]) (by rwa [rb3]) (by rwa [rb3]) (by rwa [rd3]) spl' hSign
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
