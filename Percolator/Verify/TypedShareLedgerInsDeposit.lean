import Percolator.Verify.TypedShareLedgerIns
import Percolator.Verify.TypedInsCpiForward

/-! Pre-CPI field and decoded-CPI commit building blocks for insurance deposits. -/

namespace Percolator.Verify.TypedShareLedgerInsDeposit

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerIns
open Percolator.Verify.TypedModuleMathAndIns

private structure DepositLayout (a : InsLiquidityAccounts) : Prop where
  poolSpan : SpanValid a.pool.dataPtr InsPoolOff.size
  receiptSpan : SpanValid a.receipt.dataPtr InsRecOff.size
  separate : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size
  poolKey : SpanValid a.pool.keyPtr 32
  ownerKey : SpanValid a.owner.keyPtr 32
  poolKeySeparate : spansDisjoint a.receipt.dataPtr InsRecOff.size a.pool.keyPtr 32
  ownerKeySeparate : spansDisjoint a.receipt.dataPtr InsRecOff.size a.owner.keyPtr 32

private theorem deposit_bundle_layout {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (nd : ∀ i, b.nonDup i = true)
    {a : InsLiquidityAccounts} (pool : a.pool = b.slotPtr 0) (rec : a.receipt = b.slotPtr 1)
    (owner : a.owner = b.slotPtr 2)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (recSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size) : DepositLayout a := by
  have p := FrameAuto.slot_data_span (b := b) (i := 0) (w := InsPoolOff.size) (nd 0)
    (Nat.le_trans poolSize (Nat.le_add_right _ _))
  have r := FrameAuto.slot_data_span (b := b) (i := 1) (w := InsRecOff.size) (nd 1)
    (Nat.le_trans recSize (Nat.le_add_right _ _))
  have key (i : Fin 10) :
      FrameAuto.WithinSlot b i (AccountView.keyPtr (b.slotPtr i.val)) 32 :=
    FrameAuto.slot_subspan (off := ABI.accKeyOffset) (nd i) (by
      change 8 + 32 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)
  constructor
  · rw [pool]
    exact FrameAuto.slot_spanValid p (nd 0)
  · rw [rec]
    exact FrameAuto.slot_spanValid r (nd 1)
  · rw [pool, rec]
    exact FrameAuto.slots_disjoint p r (by decide) (nd 0) (nd 1)
  · rw [pool]
    exact FrameAuto.slot_spanValid (key 0) (nd 0)
  · rw [owner]
    exact FrameAuto.slot_spanValid (key 2) (nd 2)
  · rw [rec, pool]
    exact FrameAuto.slots_disjoint r (key 0) (by decide) (nd 1) (nd 0)
  · rw [rec, owner]
    exact FrameAuto.slots_disjoint r (key 2) (by decide) (nd 1) (nd 2)

private def DepositInit (a : InsLiquidityAccounts) (priced initialized : SvmState) : Prop :=
  (if priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then do
    SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
    CPI.zeroWords a.receipt.dataPtr 0 (InsRecOff.size >>> 3)
    storeU32 a.receipt.dataPtr InsRecOff.magic MAGIC_INS_RECPT
    pubkeyCopy (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr
    pubkeyCopy (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr
  else do
    SolanaM.require (priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT)
      PErr.invalidMagic
    SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr) IErr.poolMismatch
    SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr) PErr.ownerMismatch)
    priced = .ok () initialized

private def DepositWrites (a : InsLiquidityAccounts) (initialized written : SvmState)
    (minted newTotal : UInt64) (accs : Ptr) : Prop :=
  (do
    let oldShares ← loadU64 a.receipt.dataPtr InsRecOff.shares
    let oldMin ← loadU64 a.receipt.dataPtr InsRecOff.minShares
    let newShares ← checkedAdd64 oldShares minted
    let slot ← InsuranceModule.getClockSlot
    storeU64 a.pool.dataPtr InsPoolOff.totalShares newTotal
    storeU64 a.receipt.dataPtr InsRecOff.shares newShares
    storeU32 a.receipt.dataPtr InsRecOff.lastDepositBucket ((slot >>> 4) &&& 0xFFFFFFFF).toUInt32
    storeU64 a.receipt.dataPtr InsRecOff.lastDepositSlot slot
    storeU64 a.receipt.dataPtr InsRecOff.startSlot slot
    storeU64 a.receipt.dataPtr InsRecOff.minShares
      (if oldShares == 0 then newShares else if oldMin ≤ newShares then oldMin else newShares)
    let accs ← stackAlloc 56
    storeU64 accs 0 a.dex
    storeU64 accs 8 a.market
    storeU64 accs 16 a.owner
    storeU64 accs 24 a.token
    storeU64 accs 32 a.mint
    storeU64 accs 40 a.vault
    storeU64 accs 48 a.tokenProgram
    pure accs) initialized = .ok accs written

private structure DepositFields (a : InsLiquidityAccounts) (initial written : SvmState)
    (minted newTotal : UInt64) : Prop where
  frame : MemStackOr initial written (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
    inSpan a.receipt.dataPtr InsRecOff.size x)
  total : written.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) = newTotal
  shares : (written.readU64 (a.receipt.dataPtr + InsRecOff.shares)).toNat =
    (if initial.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then 0
      else (initial.readU64 (a.receipt.dataPtr + InsRecOff.shares)).toNat) + minted.toNat
  pending : written.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
    (if initial.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then 0
      else initial.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares))
  magic : written.readU32 (a.receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT
  binding : readPubkey written (a.receipt.dataPtr + InsRecOff.pool) = accKey initial a.pool
  step : MathSpecs.StackStep initial written 112
  handler : written.cpiHandler = initial.cpiHandler
  delay : written.readU64 (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) =
    initial.readU64 (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots)

private def DepositPricingRun (amount total nav minted newTotal : UInt64) (s t : SvmState) : Prop :=
  (if total == 0 then do
    SolanaM.require (decide (amount > DEAD_INS_SHARES)) PErr.invalidParams
    let next ← checkedAdd64 nav amount
    pure (amount - DEAD_INS_SHARES, next)
  else do
    SolanaM.require (decide (nav > 0)) IErr.poolWipedOut
    let minted ← Math.mulDiv64 amount total nav
    SolanaM.require (decide (minted > 0)) PErr.invalidParams
    let next ← checkedAdd64 total minted
    pure (minted, next)) s = .ok (minted, newTotal) t

private def DepositPriceEquation (amount total nav minted newTotal : UInt64) : Prop :=
  (total.toNat = 0 ∧ DEAD_INS_SHARES.toNat < amount.toNat ∧
    minted.toNat = amount.toNat - DEAD_INS_SHARES.toNat ∧ newTotal.toNat = nav.toNat + amount.toNat) ∨
  (0 < total.toNat ∧ newTotal.toNat = total.toNat + minted.toNat)

private theorem deposit_pre_cpi_fields {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (nd : ∀ i, b.nonDup i = true)
    {a : InsLiquidityAccounts} (pool : a.pool = b.slotPtr 0) (rec : a.receipt = b.slotPtr 1)
    (owner : a.owner = b.slotPtr 2)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (recSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size)
    {initial navState priced initialized written : SvmState}
    {kind : UInt8} {amount nav minted newTotal : UInt64} {accs : Ptr}
    (room : MathSpecs.StackRoom initial 113)
    (navRun : depositNav kind a.market.dataPtr initial = .ok nav navState)
    (pricing : DepositPricingRun amount (navState.readU64 (a.pool.dataPtr + InsPoolOff.totalShares))
      nav minted newTotal navState priced)
    (init : DepositInit a priced initialized)
    (writes : DepositWrites a initialized written minted newTotal accs) :
    DepositFields a initial written minted newTotal ∧
      DepositPriceEquation amount (navState.readU64 (a.pool.dataPtr + InsPoolOff.totalShares))
        nav minted newTotal := by
  have layout := deposit_bundle_layout b nd pool rec owner poolSize recSize
  obtain ⟨navStep, navFrame, navHandler⟩ := ins_deposit_nav_frame (room.mono (by decide)) navRun
  have navRoom : MathSpecs.StackRoom navState 8 := by
    have lower := navStep.1
    have enough := room.1
    exact ⟨by omega, Nat.le_trans navStep.2 room.2⟩
  obtain ⟨priceStep, priceFrame, priceHandler, priceEquation⟩ := ins_deposit_pricing navRoom pricing
  have before := navFrame.trans_false_left priceFrame
  have pricedRoom : 97 ≤ priced.stackSp.toNat := by
    have lowerNav := navStep.1
    have lowerPrice := priceStep.1
    have enough := room.1
    omega
  have pricedHi := Nat.le_trans priceStep.2 (Nat.le_trans navStep.2 room.2)
  obtain ⟨frame, writeStep, total, shares, pending, magic, binding, delay, _, _, writeHandler⟩ :=
    ins_deposit_init_writes_frame pricedRoom pricedHi layout.poolSpan layout.receiptSpan layout.separate
      layout.poolKey layout.ownerKey layout.poolKeySeparate layout.ownerKeySeparate init writes
  have clean {p size : Ptr} (valid : SpanValid p size) : AccMemUnchanged initial priced p size :=
    before.accMemUnchanged (Nat.le_trans room.2 valid.1) (fun _ _ hit => hit)
  have oldMagic := (clean layout.receiptSpan).readU32 (off := InsRecOff.magic)
    layout.receiptSpan (by decide)
  have oldShares := (clean layout.receiptSpan).readU64 (off := InsRecOff.shares)
    layout.receiptSpan (by decide)
  have oldPending := (clean layout.receiptSpan).readU64 (off := InsRecOff.pendingWithdrawShares)
    layout.receiptSpan (by decide)
  have oldDelay := (clean layout.poolSpan).readU64 (off := InsPoolOff.withdrawDelaySlots)
    layout.poolSpan (by decide)
  have oldKey := (clean layout.poolKey).readPubkey (off := 0) layout.poolKey (by decide)
  simp only [u64_add_0] at oldKey
  refine ⟨⟨(before.to_memStackOr room.2).stack_then frame, total, ?_, ?_, magic, ?_,
    (navStep.trans priceStep).trans writeStep, writeHandler.trans (priceHandler.trans navHandler), ?_⟩,
    priceEquation⟩
  · simpa only [← oldMagic, ← oldShares] using shares
  · simpa only [← oldMagic, ← oldPending] using pending
  · exact binding.trans oldKey.symm
  · exact delay.trans oldDelay.symm

private def DepositReadback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (s t : SvmState) : Prop :=
  let post := commitTx c metas signers t
  insTotalShares post (b.key 0) = (s.readU64 (b.dataPtr 0 + InsPoolOff.totalShares)).toNat ∧
    insSharesOf post (b.key 1) = (s.readU64 (b.dataPtr 1 + InsRecOff.shares)).toNat ∧
    insPendingOf post (b.key 1) = (s.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares)).toNat ∧
    byteArrayReadU32 (post.acctOrEmpty (b.key 1)).data InsRecOff.magic.toNat =
      s.readU32 (b.dataPtr 1 + InsRecOff.magic) ∧
    byteArrayReadPubkey (post.acctOrEmpty (b.key 1)).data InsRecOff.pool.toNat =
      readPubkey s (b.dataPtr 1 + InsRecOff.pool) ∧
    insDelayOf post (b.key 0) = (s.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat

private def DepositCpiFrame {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (pool : Pubkey)
    (call : CpiCallArgs) (s u t : SvmState) : Prop :=
  (∀ j, TxCommitFrame.WritableSlot b j → (b.acct j).owner = progId →
    TxCommitFrame.SlotReadback b t j ∧
      AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∧
  (∀ j (info : CpiAccountInfo), b.nonDup j = true → info ∈ (call.inv u).infos →
    cpiMetaAllowsWrite u.mem (call.inv u) info = true →
    memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true →
    info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val) →
    info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset →
    info.dataPtr = b.dataPtr j.val → info.dataLen = UInt64.ofNat (b.acct j).data.size →
    (b.acct j).owner ≠ progId →
    ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j))

private theorem deposit_post_cpi_commit {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat}
    {dex market owner token mint vault tokenProgram : CpiAccountInfo}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin 10, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (env : CpiAgaveStrict progId u.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call u t)
    (length : (call.inv u).dataLen = 9)
    (opcode : u.mem (call.inv u).dataPtr = 8 ∨ u.mem (call.inv u).dataPtr = 24)
    (infos : (call.inv u).infos = [dex, market, owner, token, mint, vault, tokenProgram])
    (marketSize : MktOff.size ≤ market.dataLen)
    (poolWritable : TxCommitFrame.WritableSlot b 0) (recWritable : TxCommitFrame.WritableSlot b 1)
    (poolOwner : (b.acct 0).owner = progId) (recOwner : (b.acct 1).owner = progId)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (recSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size) :
    DepositReadback b s t ∧ DepositCpiFrame b pool call s u t := by
  have facts := ins_deposit_cpi_commit_frame (pool := pool) b wire frame hi headers mapped
    programWindow direct env ok length opcode infos marketSize
  have owned := facts.1
  obtain ⟨poolRead, poolFrame⟩ := owned 0 poolWritable poolOwner
  obtain ⟨recRead, recFrame⟩ := owned 1 recWritable recOwner
  have narrow (j : Fin 10) (nd : b.nonDup j = true) {size : UInt64}
      (fit : size.toNat ≤ (b.acct j).data.size)
      (same : AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) :
      AccMemUnchanged s t (b.dataPtr j.val) size := by
    have bound := (b.slot_info nd).2.1
    have sizeEq : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size :=
      UInt64.toNat_ofNat_of_lt' (by
        change (b.acct j).data.size < 2 ^ 64
        omega)
    have fit' : size.toNat ≤ (UInt64.ofNat (b.acct j).data.size).toNat := by
      rw [sizeEq]
      exact fit
    intro x hit
    apply same x
    exact ⟨hit.1, Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left fit' _)⟩
  exact ⟨ins_liquidity_commit_readback poolRead recRead poolSize recSize
    (narrow 0 poolWritable.1 poolSize poolFrame) (narrow 1 recWritable.1 recSize recFrame), facts⟩

open CpiInvokeAuto
open Percolator.Verify.TypedInsCpiForward
open WireAuto.CpiBufAuto (inAccMem)

private theorem deposit_cpi_decode {s t : SvmState}
    {program dex market owner token mint vault tokenProgram : AccountView}
    {accs amount : UInt64} {op : UInt8}
    (room : MathSpecs.StackRoom s 560) (nz : (560 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, market, owner, token, mint, vault, tokenProgram], inAccMem a 88)
    (table : s.readU64 (accs + 0) = dex ∧ s.readU64 (accs + 8) = market ∧
      s.readU64 (accs + 16) = owner ∧ s.readU64 (accs + 24) = token ∧
      s.readU64 (accs + 32) = mint ∧ s.readU64 (accs + 40) = vault ∧
      s.readU64 (accs + 48) = tokenProgram)
    (run : cpiDepositInsurance program accs amount op s = .ok () t) :
    let buf := s.stackSp - 560
    let entries := withdrawEntries dex market owner token mint vault tokenProgram
    let views := [dex, market, owner, token, mint, vault, tokenProgram]
    let L := metasFirstLayout buf entries views 0 0
    ∃ u, CpiInvokeSpec s u L.call program ⟨buf + 544, 9⟩ entries views ∧
      SignedCpiCallSpec L.call u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ CpiStaging.CfgKept s u ∧
      u.mem (L.call.inv u).dataPtr = op ∧
      AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t := by
  intro buf entries views L
  have bg : CpiScratchBudget s 560 buf := CpiScratchBudget.of_room room nz
  have fit : L.Fits buf s.stackSp := bg.fits_metasFirst
    (by decide : 40 + 16 * 7 + 56 * 7 ≤ (560 : UInt64).toNat)
    (by
      change 7 ≤ 255
      decide) (by
      change 7 ≤ 255
      decide)
  obtain ⟨s2, sM, sI, u, hOp, hM, hI, hX, wire, scratch, cfg, _, _, _, bytes, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544)
      program op amount bg fit mems rfl rfl rfl (by decide) (by
        change 40 + 16 * 7 ≤ 544
        decide) (by
        change 152 + 56 * 7 ≤ 544
        decide) (by decide)
  unfold cpiDepositInsurance at run
  rw [bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq,
    bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq,
    table.1, table.2.1, table.2.2.1, table.2.2.2.1, table.2.2.2.2.1,
    table.2.2.2.2.2.1, table.2.2.2.2.2.2] at run
  have alloc : stackAlloc 560 s = .ok buf { s with stackSp := buf } := rfl
  obtain ⟨_, _, allocRun, run⟩ := (bind_ok_iff ..).mp run
  rw [alloc] at allocRun
  cases allocRun
  have grouped : (do
      (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) (buf + 544) 9
      let rc ← sysInvokeSignedC buf (buf + 152) 7 0 0
      SolanaM.require (rc == 0) rc) { s with stackSp := buf } = .ok () t := by
    simpa only [L, entries, views, metasFirstLayout, withdrawEntries, writeMetasList,
      writeInfosList, bind_assoc, pure_bind, u64_add_assoc, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using run
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hOp] at before
  cases before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hM] at before
  cases before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hI] at before
  cases before
  obtain ⟨_, _, before, checked⟩ := (bind_ok_iff ..).mp grouped
  rw [hX] at before
  cases before
  have signed : SignedCpiCallSpec L.call u t := signedCall_of_checked (err := id) checked
  have payload := wire.bytes_of_ready_len (n := 9) bytes (by simp [u64ToLeBytes])
  change u.mem (L.call.inv u).dataPtr :: _ = op :: _ at payload
  have byte := (List.cons.inj payload).1
  have low : buf.toNat ≤ s.stackSp.toNat := by
    have := bg.bNat
    omega
  have frame : AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t :=
    ⟨fun x out => (signed.frame.mem x fun h => out (h.imp
      (fun h => Nat.lt_of_lt_of_le (scratch.sp ▸ h) low) id)).trans
        (wire.above x (Nat.le_of_not_gt fun h => out (.inl h))),
      ⟨by omega, Nat.le_trans signed.frame.stack.2 (scratch.sp ▸ low)⟩,
      signed.frame.slotEq.trans scratch.slot⟩
  exact ⟨u, wire, signed, scratch, cfg, byte, frame⟩

private theorem deposit_noncallee_span {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat} {p len : Ptr}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (nd : b.nonDup j = true)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program)
    (notOwned : accOwner s (b.slotPtr j.val) ≠ accKey s program)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (valid : SpanValid p len)
    (inside : ∀ x, inSpan p len x →
      inSlotHeaderOrData (b.slotPtr j.val) (b.acct j).data.size x) :
    AccMemUnchanged s t p len := by
  have slotJ := b.slot_info nd
  have mems (a : AccountView) (ha : a ∈ views) : WireAuto.CpiBufAuto.inAccMem a 88 := by
    obtain ⟨i, ndi, rfl⟩ := mapped a ha
    exact (WireAuto.CpiBufAuto.inAccMem_slot ndi).mono (by
      change 88 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)
  apply wire.preserve_window frame hi (Nat.le_trans hi valid.1) valid.1
    (fun a ha => CpiInvokeAuto.AccWindow.of_inAccMem (mems a ha))
  intro a ha x hx
  obtain ⟨i, ndi, rfl⟩ := mapped a ha
  have slotI := b.slot_info ndi
  have hdrI := b.slot_hdr_info_of_unchanged ndi (headers i ndi)
  have mi := mems (b.slotPtr i.val) ha
  have ai := CpiInvokeAuto.AccWindow.field_addrs mi
  have point := inside x hx
  have j40 : (b.slotPtr j.val + 40).toNat = (b.slotPtr j.val).toNat + 40 := by
    apply u64_add_toNat_noWrap
    change (b.slotPtr j.val).toNat + 40 < 2 ^ 64
    have := slotJ.2.1
    omega
  have j80 : (b.slotPtr j.val + 80).toNat = (b.slotPtr j.val).toNat + 80 := by
    apply u64_add_toNat_noWrap
    change (b.slotPtr j.val).toNat + 80 < 2 ^ 64
    have := slotJ.2.1
    omega
  have jData : (AccountView.dataPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 88 := by
    apply dataPtr_toNat_of_lt
    have := slotJ.2.1
    omega
  have loc : (b.slotPtr j.val).toNat ≤ x.toNat ∧
      x.toNat < (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size := by
    simp only [inSlotHeaderOrData, inSpanNat, j40, j80, jData] at point
    rcases point with h | h | h
    all_goals omega
  have dataBound : (AccountView.dataPtr (b.slotPtr i.val)).toNat +
      (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
    rw [hdrI.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
      have := slotI.2.1
      omega), ai.2.2.2]
    exact slotI.2.1
  right
  by_cases eq : i = j
  · subst i
    have notOwned := wire.not_owned_of_accOwner hi (CpiInvokeAuto.AccWindow.of_inAccMem mi)
      programWindow notOwned
    refine ⟨?_, Or.inl ⟨notOwned, direct⟩⟩
    rw [ai.1]
    simp only [inSlotHeaderOrData, inSpanNat, j40, j80, jData] at point
    rcases point with h | h | h
    all_goals omega
  · have separate := TxCommitFrame.slotDisjoint (b := b) eq ndi nd
    rcases separate with before | after
    · exact CpiInvokeAuto.AccWindow.disjoint_above mi dataBound (by
        rw [ai.2.2.2]
        change (b.slotPtr i.val).toNat + 88 +
          (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat +
            MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat
        rw [hdrI.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
          have := slotI.2.1
          omega)]
        exact Nat.le_trans before loc.1) (cpiModeOf u (call.inv u))
    · exact CpiInvokeAuto.AccWindow.disjoint_below mi (by
        change x.toNat < (b.slotPtr i.val).toNat
        have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        omega) dataBound (cpiModeOf u (call.inv u))

/-- Commit reads back the original owner and size for any caller-owned writable CPI slot. -/
private theorem deposit_noncallee_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (writable : TxCommitFrame.WritableSlot b j)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program)
    (notOwned : accOwner s (b.slotPtr j.val) ≠ accKey s program)
    (direct : cpiModeOf u (call.inv u) = .direct)
    :
    TxCommitFrame.SlotReadback b t j ∧
      AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := by
  have nd := writable.1
  have slot := b.slot_info nd
  have hdr := b.slot_hdr_info_of_unchanged nd (headers j nd)
  have mem : WireAuto.CpiBufAuto.inAccMem (b.slotPtr j.val) 88 :=
    (WireAuto.CpiBufAuto.inAccMem_slot nd).mono (by omega)
  have addrs := CpiInvokeAuto.AccWindow.field_addrs mem
  have sizeNat : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      change (b.acct j).data.size < 2 ^ 64
      have := slot.2.1
      omega)
  have ownedFrame {p len : Ptr} (valid : SpanValid p len)
      (inside : ∀ x, inSpan p len x →
        inSlotHeaderOrData (b.slotPtr j.val) (b.acct j).data.size x) :
      AccMemUnchanged s t p len := deposit_noncallee_span b j wire frame hi nd headers mapped
    programWindow notOwned direct valid inside
  have ownerNat : (b.slotPtr j.val + 40).toNat = (b.slotPtr j.val).toNat + 40 := addrs.2.1
  have lengthNat : (b.slotPtr j.val + 80).toNat = (b.slotPtr j.val).toNat + 80 := by
    simpa only [u64_add_assoc, show ABI.accLamportsOffset + 8 = 80 from rfl] using addrs.2.2.1
  have ownerSpan : SpanValid (b.slotPtr j.val + 40) 32 := by
    unfold SpanValid
    rw [ownerNat]
    constructor
    · exact Nat.le_trans mem.1 (Nat.le_add_right _ _)
    · change (b.slotPtr j.val).toNat + 40 + 32 < 2 ^ 64
      have := slot.2.1
      omega
  have lengthSpan : SpanValid (b.slotPtr j.val + 80) 8 := by
    unfold SpanValid
    rw [lengthNat]
    constructor
    · exact Nat.le_trans mem.1 (Nat.le_add_right _ _)
    · change (b.slotPtr j.val).toNat + 80 + 8 < 2 ^ 64
      have := slot.2.1
      omega
  have ownerFrame := ownedFrame ownerSpan (fun _ hx => Or.inl hx)
  have lengthFrame := ownedFrame lengthSpan (fun _ hx => Or.inr (Or.inl hx))
  have dataFrame := ownedFrame (b.slot_spanValid nd).1 (by
    intro x hx
    right
    right
    change (b.dataPtr j.val).toNat ≤ x.toNat ∧
      x.toNat < (b.dataPtr j.val).toNat + (b.acct j).data.size
    simpa only [inSpan, sizeNat] using hx)
  refine ⟨TxCommitFrame.readback_of_fields writable ?_ ?_, dataFrame⟩
  · have eq := (ownerFrame.readPubkey ownerSpan (off := 0) (by decide)).symm
    simp only [u64_add_0] at eq
    exact eq.trans hdr.2.1
  · have length := (lengthFrame.readU64 lengthSpan (off := 0) (by decide)).symm
    simp only [u64_add_0] at length
    change t.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) =
      s.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) at length
    rw [length, hdr.2.2.1, sizeNat]


private theorem deposit_info_member (s : SvmState) (p : Ptr) (views : List AccountView)
    {a : AccountView} (member : a ∈ views) :
    ∃ q, expectedCpiInfo s q a ∈ expectedCpiInfosList s p views := by
  induction views generalizing p with
  | nil => exact (List.not_mem_nil member).elim
  | cons v vs ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨p, List.mem_cons_self⟩
    · obtain ⟨q, found⟩ := ih (p + 56) tail
      exact ⟨q, List.mem_cons_of_mem _ found⟩

private theorem deposit_readonly_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (j : Fin 10)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program data entries views)
    (signed : SignedCpiCallSpec call u t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (writable : TxCommitFrame.WritableSlot b j)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin 10, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (readonly : ∀ p, expectedCpiInfo s p (b.slotPtr j.val) ∈ (call.inv u).infos →
      cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s p (b.slotPtr j.val)) ≠ true) :
    TxCommitFrame.SlotReadback b t j ∧
      AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := by
  let dirty := ((List.finRange 10).filter (fun i => decide (i ≠ j))).map Fin.val
  have frame := wire.frameSlots signed b (dirty := dirty) hi (by
    intro a ha p wr
    obtain ⟨i, nd, eq⟩ := mapped a ha
    have ne : i ≠ j := by
      intro same
      subst i
      obtain ⟨q, found⟩ := deposit_info_member s call.infosPtr views ha
      rw [← wire.infos] at found
      rw [eq] at found wr
      exact readonly q found wr
    refine ⟨i, ?_, nd, eq, ?_⟩
    · exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ne⟩, rfl⟩
    · rw [eq]
      exact (b.slot_hdr_info_of_unchanged nd (headers i nd)).2.2.1)
  have clean : j.val ∉ dirty := by
    intro member
    obtain ⟨i, member, eq⟩ := List.mem_map.mp member
    exact (of_decide_eq_true (List.mem_filter.mp member).2) (Fin.ext eq)
  obtain ⟨full, bytes⟩ := b.slot_unchanged_of_memStackOr frame writable.1 clean
  have slot := b.slot_info writable.1
  have len : (UInt64.ofNat (88 + (b.acct j).data.size)).toNat = 88 + (b.acct j).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      change 88 + (b.acct j).data.size < 2 ^ 64
      have := slot.2.1
      omega)
  have header : AccMemUnchanged b.sPre t (b.slotPtr j.val) 88 := by
    apply (headers j writable.1).trans
    intro x hit
    apply full x
    simp only [inSpan, len]
    exact ⟨hit.1, Nat.lt_of_lt_of_le hit.2 (by
      change (b.slotPtr j.val).toNat + 88 ≤ (b.slotPtr j.val).toNat + (88 + (b.acct j).data.size)
      omega)⟩
  exact ⟨(TxCommitFrame.readback_of_header writable header).1, bytes⟩

private theorem deposit_slot_effects {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (j : Fin 10)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {k : Nat}
    (wire : CpiInvokeSpec s u call program data entries views)
    (signed : SignedCpiCallSpec call u t)
    (frame : AccountFrameAuto.StepFrame (writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (writable : TxCommitFrame.WritableSlot b j)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin 10, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : AccWindow program)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (facts : DepositCpiFrame b pool call s u t) :
    (TxCommitFrame.SlotReadback b t j ∧
      AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∨
      ((b.acct j).owner ≠ progId ∧ ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j)) := by
  by_cases owned : (b.acct j).owner = progId
  · exact Or.inl (facts.1 j writable owned)
  by_cases foreign : accOwner s (b.slotPtr j.val) ≠ accKey s program
  · exact Or.inl (deposit_noncallee_readback b j wire frame hi writable headers mapped
      programWindow foreign direct)
  by_cases allowed : ∃ p, expectedCpiInfo s p (b.slotPtr j.val) ∈ (call.inv u).infos ∧
      cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s p (b.slotPtr j.val)) = true
  · obtain ⟨p, member, wr⟩ := allowed
    have mem : inAccMem (b.slotPtr j.val) 88 :=
      (WireAuto.CpiBufAuto.inAccMem_slot writable.1).mono (by omega)
    have calleeOwned := wire.owned_of_accOwner hi (AccWindow.of_inAccMem mem)
      programWindow (Classical.not_not.mp foreign)
    exact Or.inr ⟨owned, facts.2 j _ writable.1 member wr calleeOwned rfl rfl rfl
      (b.slot_hdr_info_of_unchanged writable.1 (headers j writable.1)).2.2.1 owned⟩
  · exact Or.inl (deposit_readonly_readback b j wire signed hi writable headers mapped
      (fun p member wr => allowed ⟨p, member, wr⟩))

private theorem deposit_receipt_frame {progId pool k : Pubkey} {c post : Chain}
    (present : ∀ a, c.accts k = some a →
      ∃ b, post.accts k = some b ∧ b.owner = a.owner ∧ b.data = a.data)
    (absent : c.accts k = none → ∀ b, post.accts k = some b → b.data.size = 0) :
    InsRecBound progId pool post k ↔ InsRecBound progId pool c k := by
  constructor
  · rintro ⟨b, hb, bo, bs, bm, bv⟩
    cases old : c.accts k with
    | none =>
      have zero := absent old b hb
      change b.data.size = 136 at bs
      omega
    | some a =>
      obtain ⟨d, hd, owner, data⟩ := present a old
      have eq := Option.some.inj (hb.symm.trans hd)
      subst d
      exact ⟨a, old, owner ▸ bo, data ▸ bs, data ▸ bm, data ▸ bv⟩
  · rintro ⟨a, ha, ao, az, am, av⟩
    obtain ⟨b, hb, bo, bd⟩ := present a ha
    exact ⟨b, hb, bo.trans ao, bd ▸ az, bd ▸ am, bd ▸ av⟩

private theorem deposit_other_accounts {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) {s t : SvmState}
    (nd : ∀ i, b.nonDup i = true)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (before : AgaveAuto.AccountFrame c (commitTx c metas signers s)
      (fun k => k = b.key 0 ∨ k = b.key 1))
    (outside : AgaveAuto.AccountFrame c (commitTx c metas signers t)
      (fun k => ∃ i : Fin 10, k = b.key i))
    (slots : ∀ j, TxCommitFrame.WritableSlot b j →
      (TxCommitFrame.SlotReadback b t j ∧
        AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∨
        ((b.acct j).owner ≠ progId ∧
          ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j))) :
    (∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
      (InsRecBound progId pool (commitTx c metas signers t) k ↔ InsRecBound progId pool c k)) ∧
    (∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some a → a.owner = progId →
      ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
  have perKey (k : Pubkey) (notPool : k ≠ b.key 0) (notRec : k ≠ b.key 1) :
      (InsRecBound progId pool (commitTx c metas signers t) k ↔ InsRecBound progId pool c k) ∧
      (∀ a, c.accts k = some a → a.owner = progId →
        ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
    by_cases writable : metaIsWritable metas k = true
    · by_cases parsed : ∃ j : Fin 10, k = b.key j
      · obtain ⟨j, rfl⟩ := parsed
        rcases slots j ⟨nd j, writable⟩ with ⟨post, bytes⟩ | ⟨foreign, noReceipt⟩
        · have pre := (TxCommitFrame.readback_of_header ⟨nd j, writable⟩ (headers j (nd j))).1
          have sizeNat : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size :=
            UInt64.toNat_ofNat_of_lt' (by
              change (b.acct j).data.size < 2 ^ 64
              have := (b.slot_info (nd j)).2.1
              omega)
          have sameData : ((commitTx c metas signers t).acctOrEmpty (b.key j)).data =
              ((commitTx c metas signers s).acctOrEmpty (b.key j)).data := by
            rw [post.data_eq, pre.data_eq]
            apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
            intro off fit
            rw [readByteArray_size] at fit
            rw [byteArrayRead_readByteArray _ _ _ _ fit, byteArrayRead_readByteArray _ _ _ _ fit]
            apply (bytes _ ?_).symm
            have off64 := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans fit (by
              change (b.acct j).data.size < 2 ^ 64
              have := (b.slot_info (nd j)).2.1
              omega))
            rw [inSpan, sizeNat, u64_add_toNat_noWrap (by
              rw [off64]
              have := post.span_valid.2
              omega), off64]
            omega
          have present (a : ChainAcct) (old : c.accts (b.key j) = some a) :
              ∃ a', (commitTx c metas signers t).accts (b.key j) = some a' ∧
                a'.owner = a.owner ∧ a'.data = a.data := by
            obtain ⟨mid, lookup, owner, data, _⟩ := before.present _ a
              (fun hit => hit.elim notPool notRec) old
            have eq := Option.some.inj (pre.lookup.symm.trans lookup)
            exact ⟨_, post.lookup, post.owner_eq.trans (pre.owner_eq.symm.trans (eq ▸ owner)),
              sameData.trans (eq ▸ data)⟩
          have absent (old : c.accts (b.key j) = none) (a' : ChainAcct)
              (lookup : (commitTx c metas signers t).accts (b.key j) = some a') : a'.data.size = 0 := by
            have eq := Option.some.inj (post.lookup.symm.trans lookup)
            have zero := (before.absent _ (fun hit => hit.elim notPool notRec) old _ pre.lookup).2
            rw [← eq, sameData]
            exact zero
          exact ⟨deposit_receipt_frame present absent, fun a old _ => present a old⟩
        · have noOld : ¬ InsRecBound progId pool c (b.key j) := by
            rintro ⟨a, old, owner, _⟩
            have eq : (b.acct j).owner = a.owner := by
              change (c.acctOrEmpty (b.key j)).owner = a.owner
              rw [AgaveAuto.acctOrEmpty_eq_of_lookup old]
            exact foreign (eq.trans owner)
          refine ⟨iff_of_false noReceipt noOld, ?_⟩
          intro a old owner
          have eq : (b.acct j).owner = a.owner := by
            change (c.acctOrEmpty (b.key j)).owner = a.owner
            rw [AgaveAuto.acctOrEmpty_eq_of_lookup old]
          exact (foreign (eq.trans owner)).elim
      · have present (a : ChainAcct) (old : c.accts k = some a) := outside.present k a parsed old
        exact ⟨deposit_receipt_frame
          (fun a old => by
            obtain ⟨a', lookup, owner, data, _⟩ := present a old
            exact ⟨a', lookup, owner, data⟩)
          (fun old a' lookup => (outside.absent k parsed old a' lookup).2),
          fun a old _ => by
            obtain ⟨a', lookup, owner, data, _⟩ := present a old
            exact ⟨a', lookup, owner, data⟩⟩
    · have same := commitTx_readOnly_eq c metas signers t (Bool.eq_false_iff.mpr writable)
      refine ⟨?_, fun a old _ => ⟨a, same.trans old, rfl, rfl⟩⟩
      change (∃ a, (commitTx c metas signers t).accts k = some a ∧ _) ↔ _
      simp only [same]
      rfl
  exact ⟨fun k hp hr => (perKey k hp hr).1, fun k a hp hr old owner => (perKey k hp hr).2 a old owner⟩

private theorem deposit_zero_linked (base off count : Ptr) {s t : SvmState}
    (run : CPI.zeroWords base off count s = .ok () t) : t.linkedCalleeProgs = s.linkedCalleeProgs := by
  suffices ∀ n o c, c.toNat = n → ∀ s t,
      CPI.zeroWords base o c s = .ok () t → t.linkedCalleeProgs = s.linkedCalleeProgs from
    this count.toNat off count rfl s t run
  intro n
  induction n with
  | zero =>
    intro o c eq s t run
    have zero : c = 0 := UInt64.toNat_inj.mp eq
    subst c
    rw [CPI.zeroWords.eq_def] at run
    simp only [beq_self_eq_true, ↓reduceDIte, pure_ok_iff] at run
    exact run.2 ▸ rfl
  | succ n ih =>
    intro o c eq s t run
    have ne : (c == 0) = false := by
      apply beq_false_of_ne
      intro zero
      rw [zero] at eq
      contradiction
    rw [CPI.zeroWords.eq_def] at run
    simp only [ne, Bool.false_eq_true, ↓reduceDIte] at run
    obtain ⟨_, mid, store, rest⟩ := (bind_ok_iff ..).mp run
    have next : (c - 1).toNat = n := by
      rw [u64_sub_toNat_noWrap (by
        change 1 ≤ c.toNat
        omega)]
      change c.toNat - 1 = n
      omega
    have linked : mid.linkedCalleeProgs = s.linkedCalleeProgs := by
      cases store
      rfl
    exact (ih (o + 8) (c - 1) next mid t rest).trans linked

private theorem deposit_nav_linked {kind : UInt8} {p : Ptr} {s t : SvmState} {nav : UInt64}
    (room : 8 ≤ s.stackSp.toNat)
    (run : depositNav kind p s = .ok nav t) : t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold depositNav at run
  svm_symexec +split run
  all_goals try exact room
  · rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hmulDiv with rfl | rfl
    all_goals rfl
  · subst t
    rfl

private theorem deposit_price_linked {amount total nav minted newTotal : UInt64} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat)
    (run : DepositPricingRun amount total nav minted newTotal s t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold DepositPricingRun at run
  svm_symexec +split run
  all_goals try exact room
  · subst t
    rfl
  · rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hmulDiv with rfl | rfl
    all_goals rfl

private theorem deposit_copy_linked {dst src : Ptr} {s t : SvmState}
    (run : pubkeyCopy dst src s = .ok () t) : t.linkedCalleeProgs = s.linkedCalleeProgs := by
  cases run
  rfl

private theorem deposit_sysclock_linked {p rc : UInt64} {s t : SvmState}
    (run : sysGetClock p s = .ok rc t) : t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold sysGetClock at run
  split at run
  · cases run
    rfl
  · split at run
    · cases run
    · cases run
      rfl

private theorem deposit_init_linked {a : InsLiquidityAccounts} {s t : SvmState}
    (run : DepositInit a s t) : t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold DepositInit at run
  split at run
  · svm_symexec run
    have zero := deposit_zero_linked _ _ _ (by assumption)
    have one := deposit_copy_linked hcopy
    have two := deposit_copy_linked hcopy_1
    have middle : s₂.linkedCalleeProgs = s₁.linkedCalleeProgs := by
      rw [hs₂]
      rfl
    exact two.trans (one.trans (middle.trans zero))
  · svm_symexec run
    subst t
    rfl

private theorem deposit_writes_table {a : InsLiquidityAccounts} {s t : SvmState}
    {minted newTotal : UInt64} {accs : Ptr}
    (poolSpan : SpanValid a.pool.dataPtr InsPoolOff.size)
    (receiptSpan : SpanValid a.receipt.dataPtr InsRecOff.size)
    (separate : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size)
    (room : MathSpecs.StackRoom s 97)
    (run : DepositWrites a s t minted newTotal accs) :
    t.linkedCalleeProgs = s.linkedCalleeProgs ∧
      (t.readU64 (accs + 0) = a.dex ∧ t.readU64 (accs + 8) = a.market ∧
      t.readU64 (accs + 16) = a.owner ∧ t.readU64 (accs + 24) = a.token ∧
      t.readU64 (accs + 32) = a.mint ∧ t.readU64 (accs + 40) = a.vault ∧
      t.readU64 (accs + 48) = a.tokenProgram) ∧
      t.readU32 (a.pool.dataPtr + InsPoolOff.magic) = s.readU32 (a.pool.dataPtr + InsPoolOff.magic) := by
  obtain ⟨roomLo, roomHi⟩ := room
  unfold DepositWrites InsuranceModule.getClockSlot at run
  svm_symexec run using [sysGetClock]
  subst accs
  constructor
  · have clock := deposit_sysclock_linked hclock
    have linked : t.linkedCalleeProgs = s₂.linkedCalleeProgs := by
      rw [hs₁₆, hs₁₅, hs₁₄, hs₁₃, hs₁₂, hs₁₁, hs₁₀, hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃]
      rfl
    exact linked.trans (by simpa only [hs₁, SymExec.withStackSp] using clock)
  · exact ⟨⟨by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close,
      by svm_pres_close, by svm_pres_close, by svm_pres_close⟩, by svm_pres_close⟩

private theorem deposit_market_checked {input : Ptr} {s t : SvmState}
    {a : InsLiquidityAccounts} {kind : UInt8}
    (parsed : a.Parsed input s) (peek : peekPoolKind input s = .ok kind s)
    (run : InsuranceModule.handleDeposit input s = .ok () t) :
    MktOff.size ≤ s.readU64 (a.market + ABI.accDataLenOffset) := by
  unfold InsuranceModule.handleDeposit at run
  obtain ⟨_, _, head, run⟩ := (bind_ok_iff ..).mp run
  rw [peek] at head
  cases head
  unfold InsuranceModule.handleDepositK at run
  svm_symexec run using [InsuranceModule.requireNonDup, checkInsPool]
  have eq := (SvmStep.ok.inj (hparse.symm.trans parsed.1)).1
  have p : pool = a.pool := congrArg (fun r => r.2.1) eq
  obtain ⟨_, _, _, c0, c1, c2, c3, _⟩ := parsed
  rw [p] at hcursor
  have r : receipt = a.receipt := (SvmStep.ok.inj (hcursor.symm.trans c0)).1
  rw [r] at hcursor_1
  have o : owner = a.owner := (SvmStep.ok.inj (hcursor_1.symm.trans c1)).1
  rw [o] at hcursor_2
  have d : dex = a.dex := (SvmStep.ok.inj (hcursor_2.symm.trans c2)).1
  rw [d] at hcursor_3
  have market : mkt = a.market := (SvmStep.ok.inj (hcursor_3.symm.trans c3)).1
  rw [← market]
  split at run
  all_goals
    svm_symexec run using [requireMarketId]
    assumption

private theorem deposit_old_fields {a : InsLiquidityAccounts} {s t : SvmState}
    (run : DepositInit a s t) :
    s.readU32 (a.receipt.dataPtr + InsRecOff.magic) = 0 ∨
      (s.readU32 (a.receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
        readPubkey s (a.receipt.dataPtr + InsRecOff.pool) = accKey s a.pool) := by
  unfold DepositInit at run
  split at run
  · rename_i fresh
    exact Or.inl (by simpa only [beq_iff_eq] using fresh)
  · svm_symexec run
    exact Or.inr ⟨hreq, hreq_1⟩

private theorem deposit_commit_mem (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    {s t : SvmState} (mem : s.mem = t.mem) : commitTx c metas signers s = commitTx c metas signers t := by
  have read (key : Pubkey) (p : Ptr) (exec : Bool) :
      readChainAcctFromSlot s key p exec = readChainAcctFromSlot t key p exec := by
    cases s
    cases t
    dsimp only at mem
    cases mem
    rfl
  have go (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec) (acc : Pubkey → Option ChainAcct) :
      commitAcctsGo metas (txAccSpecs c metas signers) s idx ms ss acc =
        commitAcctsGo metas (txAccSpecs c metas signers) t idx ms ss acc := by
    induction ms generalizing idx ss acc with
    | nil => rfl
    | cons m ms ih =>
      cases ss with
      | nil => rfl
      | cons spec ss =>
        simp only [commitAcctsGo, read]
        exact ih _ _ _
  simp only [commitTx, go]

/-- Exact bootstrap history retains the NAV returned by the actual serialized handler execution.
Rollback, another pool's deposit and later top-ups retain the old dead amount. -/
def InsDepositDeadWitness (progId pool : Pubkey) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler) (dead dead' : Nat) : Prop :=
  dead' = dead ∨ ∃ (a : InsLiquidityAccounts) (kind : UInt8) (nav : UInt64) (navState : SvmState),
    let initial := serializeTxWithCpi c metas signers ix progId hCpi
    InsLiquidityAdmission a ACC_MEM_LO initial ∧
    peekPoolKind ACC_MEM_LO initial = .ok kind initial ∧
    depositNav kind a.market.dataPtr initial = .ok nav navState ∧
    accKey initial a.pool = pool ∧ insTotalShares c pool = 0 ∧ dead' = nav.toNat + DEAD_INS_SHARES.toNat

private theorem deposit_success_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (run : InsuranceModule.handleDeposit ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' (commitTx c metas signers t) ∧
      (dead = 0 ∨ dead' = dead) ∧
      insPendingSum (commitTx c metas signers t) keys' = insPendingSum c keys ∧
      InsDepositDeadWitness progId pool c metas signers ix hCpi dead dead' := by
  generalize initialEq : serializeTxWithCpi c metas signers ix progId hCpi = initial at run
  have initialMem : initial.mem = (serializeTx c metas signers ix progId).mem := by
    rw [← initialEq]
    rfl
  have room : MathSpecs.StackRoom initial 674 := by
    rw [← initialEq]
    exact ⟨by
      change 674 ≤ STACK_MEM_HI.toNat
      decide, Nat.le_refl _⟩
  have initialEnv : CpiAgaveStrict progId initial.cpiHandler := by
    rw [← initialEq]
    exact env
  have initialLinked : initial.linkedCalleeProgs = [] := by
    rw [← initialEq]
    rfl
  obtain ⟨a, admission, kind, _, nav, navState, minted, newTotal, priced, initialized,
    accs, written, final, peek, _, _, navRun, receiptOwner, receiptLength, pricing, _, init, writes,
    cpi, logged⟩ := ins_deposit_split run
  have admissionTx := admission
  rw [← initialEq] at admissionTx
  obtain ⟨b, nd, epool, erec, eowner, edex, emarket, etoken, emint, evault, etokProg, ecore, eprogram⟩ :=
    deposit_bundle bounds admissionTx
  have navSpec := ins_deposit_nav_frame (room.mono (by decide)) navRun
  have navMem := navSpec.2.1.to_memStackOr room.2
  have initialHeader (i : Fin 10) : AccMemUnchanged b.sPre initial (b.slotPtr i.val) 88 :=
    fun x _ => congrFun initialMem.symm x
  have navHeader (i : Fin 10) : AccMemUnchanged b.sPre navState (b.slotPtr i.val) 88 := by
    apply (initialHeader i).trans
    have slot := b.slot_info (nd i)
    exact navMem.accMemUnchanged ⟨Nat.le_trans (by decide) slot.1, by
      change (b.slotPtr i.val).toNat + 88 < 2 ^ 64
      have := slot.2.1
      omega⟩ (fun _ _ hit => hit)
  have hdr (i : Fin 10) := b.slot_hdr_info_of_unchanged (nd i) (navHeader i)
  have sizeNat (i : Fin 10) : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      change (b.acct i).data.size < 2 ^ 64
      have := (b.slot_info (nd i)).2.1
      omega)
  have programSpan : SpanValid b.progIdPtr 32 := by
    have bound := b.disj_progId (nd 0)
    have lower := (b.slot_info (nd 0)).1
    have stackLow : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact ⟨by omega, bound.2⟩
  have programNav : readPubkey navState a.program = progId := by
    rw [eprogram]
    have same := (navMem.accMemUnchanged programSpan (fun _ _ hit => hit)).readPubkey
      (off := 0) programSpan (by decide)
    simp only [u64_add_0] at same
    have prog : readPubkey initial b.progIdPtr = progId := by
      rw [← initialEq]
      change readPubkey b.sPre b.progIdPtr = progId
      exact serializeTx_progId_eq c metas signers ix progId bounds
    exact same.symm.trans prog
  have poolOwner : (b.acct 0).owner = progId := by
    have owner := admission.poolOwner
    have preOwner : accOwner initial a.pool = (b.acct 0).owner := by
      rw [epool]
      exact (b.slot_hdr_info_of_unchanged (nd 0) (initialHeader 0)).2.1
    have pid : readPubkey initial a.program = progId := by
      rw [eprogram, ← initialEq]
      change readPubkey b.sPre b.progIdPtr = progId
      exact serializeTx_progId_eq c metas signers ix progId bounds
    exact preOwner.symm.trans (owner.trans pid)
  have recOwner : (b.acct 1).owner = progId := by
    rw [erec] at receiptOwner
    exact (hdr 1).2.1.symm.trans (receiptOwner.trans programNav)
  have poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size := by
    have bound := UInt64.le_iff_toNat_le.mp admission.poolSize
    rw [epool] at bound
    have head : initial.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 0).data.size :=
      (b.slot_hdr_info_of_unchanged (nd 0) (initialHeader 0)).2.2.1
    rw [head, sizeNat] at bound
    exact bound
  have recSize : (b.acct 1).data.size = InsRecOff.size.toNat := by
    have head : navState.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 1).data.size := (hdr 1).2.2.1
    rw [erec, head] at receiptLength
    exact (sizeNat 1).symm.trans (congrArg UInt64.toNat receiptLength)
  have recFits : InsRecOff.size.toNat ≤ (b.acct 1).data.size := Nat.le_of_eq recSize.symm
  obtain ⟨fields, equation⟩ := deposit_pre_cpi_fields b nd epool erec eowner poolSize recFits
    (room.mono (by decide)) navRun pricing init writes
  have layout := deposit_bundle_layout b nd epool erec eowner poolSize recFits
  have epoolData : a.pool.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr epool
  have erecData : a.receipt.dataPtr = b.dataPtr 1 := congrArg AccountView.dataPtr erec
  have priceRoom : MathSpecs.StackRoom navState 8 := by
    have step := navSpec.1
    have lower := step.1
    have enough := room.1
    exact ⟨by omega, Nat.le_trans step.2 room.2⟩
  have priceSpec := ins_deposit_pricing priceRoom pricing
  have before := navSpec.2.1.trans_false_left priceSpec.2.1
  have pricedRoom : 97 ≤ priced.stackSp.toNat := by
    have lowerNav := navSpec.1.1
    have lowerPrice := priceSpec.1.1
    have enough := room.1
    omega
  have pricedHi := Nat.le_trans priceSpec.1.2 (Nat.le_trans navSpec.1.2 room.2)
  have initSpec := ins_deposit_initialize_frame layout.poolSpan layout.receiptSpan layout.separate
    layout.poolKey layout.ownerKey layout.poolKeySeparate layout.ownerKeySeparate init
  have initializedRoom : MathSpecs.StackRoom initialized 97 := by
    change 97 ≤ initialized.stackSp.toNat ∧ initialized.stackSp.toNat ≤ STACK_MEM_HI.toNat
    rw [initSpec.2.1]
    exact ⟨pricedRoom, pricedHi⟩
  obtain ⟨writeLinked, table, poolMagic⟩ := deposit_writes_table
    layout.poolSpan layout.receiptSpan layout.separate initializedRoom writes
  have unlinked : written.linkedCalleeProgs = [] :=
    writeLinked.trans ((deposit_init_linked init).trans
      ((deposit_price_linked priceRoom.1 pricing).trans
        ((deposit_nav_linked (by
          have := room.1
          omega) navRun).trans initialLinked)))
  have headers (i : Fin 10) (_ : b.nonDup i = true) :
      AccMemUnchanged b.sPre written (b.slotPtr i.val) 88 := by
    have dirtyInitial : MemStackOr initial written (b.inDirtyDataSlots [0, 1]) := by
      apply fields.frame.weaken
      intro x hit
      rw [epool, erec] at hit
      rcases hit with hit | hit
      · exact ⟨0, by simp, nd 0, hit.1, Nat.lt_of_lt_of_le hit.2
          (Nat.add_le_add_left (Nat.le_trans poolSize (Nat.le_add_right _ _)) _)⟩
      · exact ⟨1, by simp, nd 1, hit.1, Nat.lt_of_lt_of_le hit.2
          (Nat.add_le_add_left (Nat.le_trans recFits (Nat.le_add_right _ _)) _)⟩
    have dirty : MemStackOr b.sPre written (b.inDirtyDataSlots [0, 1]) :=
      fun x out => (dirtyInitial x out).trans (congrFun initialMem x)
    exact b.hdr_unchanged_of_inDirtyDataSlots dirty (nd i)
  have mapped : ∀ v ∈ [a.dex, a.market, a.owner, a.token, a.mint, a.vault, a.tokenProgram],
      ∃ i : Fin 10, b.nonDup i = true ∧ v = b.slotPtr i.val := by
    intro v member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, nd 3, edex⟩
    · exact ⟨4, nd 4, emarket⟩
    · exact ⟨2, nd 2, eowner⟩
    · exact ⟨5, nd 5, etoken⟩
    · exact ⟨6, nd 6, emint⟩
    · exact ⟨7, nd 7, evault⟩
    · exact ⟨8, nd 8, etokProg⟩
  have mems v (member : v ∈ [a.dex, a.market, a.owner, a.token, a.mint, a.vault, a.tokenProgram]) :
      inAccMem v 88 := by
    obtain ⟨i, canon, rfl⟩ := mapped v member
    exact (WireAuto.CpiBufAuto.inAccMem_slot canon).mono (by omega)
  have writtenRoom : MathSpecs.StackRoom written 561 := by
    have lower := fields.step.1
    have enough := room.1
    exact ⟨by omega, Nat.le_trans fields.step.2 room.2⟩
  have nz : (560 : UInt64) < written.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
    have := writtenRoom.1
    change 560 < written.stackSp.toNat
    omega)
  obtain ⟨u, wire, signed, _, cfg, op, frame⟩ := deposit_cpi_decode
    (writtenRoom.mono (by decide)) nz mems table cpi
  let L := metasFirstLayout (written.stackSp - 560)
    (withdrawEntries a.dex a.market a.owner a.token a.mint a.vault a.tokenProgram)
    [a.dex, a.market, a.owner, a.token, a.mint, a.vault, a.tokenProgram] 0 0
  have opcode : u.mem (L.call.inv u).dataPtr = 8 ∨ u.mem (L.call.inv u).dataPtr = 24 := by
    rw [op]
    unfold poolDepositOp
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have direct : cpiModeOf u (L.call.inv u) = .direct := by
    simp only [cpiModeOf, cfg.2.2, unlinked, List.contains_nil, Bool.false_eq_true, ite_false]
  have programWindow : AccWindow a.core := by
    rw [ecore]
    exact AccWindow.of_inAccMem ((WireAuto.CpiBufAuto.inAccMem_slot (nd 9)).mono (by
      change 88 ≤ 88 + (b.acct 9).data.size + ABI.maxPermittedDataIncrease.toNat
      omega))
  have marketSize : MktOff.size ≤ written.readU64 (a.market + ABI.accDataLenOffset) := by
    have checked := deposit_market_checked admission.parsed peek run
    have old : initial.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 4).data.size :=
      (b.slot_hdr_info_of_unchanged (nd 4) (initialHeader 4)).2.2.1
    have new : written.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 4).data.size :=
      (b.slot_hdr_info_of_unchanged (nd 4) (headers 4 (nd 4))).2.2.1
    rw [emarket, old] at checked
    rwa [emarket, new]
  have writable (i : Fin 10) (flag : initial.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      TxCommitFrame.WritableSlot b i :=
    ⟨nd i, (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp (by
      change initial.mem _ ≠ 0 at flag
      simpa only [initialMem, TxSlotBundle.sPre] using flag)⟩
  have wp : TxCommitFrame.WritableSlot b 0 := writable 0 (epool ▸ admission.poolWritable)
  have wr : TxCommitFrame.WritableSlot b 1 := writable 1 (erec ▸ admission.receiptWritable)
  obtain ⟨readback, facts⟩ := deposit_post_cpi_commit (pool := pool) b wire frame writtenRoom.2
    headers mapped programWindow direct (wire.handler ▸ fields.handler ▸ initialEnv) signed wire.dataLen
    opcode wire.infos marketSize wp wr poolOwner recOwner poolSize recFits
  have preFrame := ins_deposit_pre_commit_frame (nd 0) (nd 1) poolSize recFits initialMem
    (show MemStackOr initial written (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
      inSpan (b.dataPtr 1) InsRecOff.size x) from by simpa only [epool, erec, TxSlotBundle.dataPtr] using fields.frame)
  have cpiFrame := wire.frameSlots signed b writtenRoom.2 (dirty := List.range 10) (by
    intro v member _ _
    obtain ⟨i, canon, eq⟩ := mapped v member
    exact ⟨i, List.mem_range.mpr i.isLt, canon, eq, by
      rw [eq]
      exact (b.slot_hdr_info_of_unchanged canon (headers i canon)).2.2.1⟩)
  have outside : AgaveAuto.AccountFrame c (commitTx c metas signers final)
      (fun key => ∃ i : Fin 10, key = b.key i) := by
    apply AgaveAuto.accountFrame_of_avoid bounds (pid := progId) (s := initial) initialMem
      (fields.frame.trans cpiFrame)
    apply AgaveAuto.SlotsAvoid.union
    · have avoid := ins_deposit_pre_slots_avoid b (nd 0) (nd 1) poolSize recFits
      intro j hj canon clean x hit dirty
      apply avoid j hj canon (fun eq => clean (eq.elim (fun eq => ⟨0, eq⟩) (fun eq => ⟨1, eq⟩))) x hit
      simpa only [epool, erec, TxSlotBundle.dataPtr] using dirty
    · exact AgaveAuto.SlotsAvoid.of_dirtySlots (fun i _ => ⟨i, rfl⟩)
  obtain ⟨identity, owned⟩ := deposit_other_accounts b nd headers preFrame outside
    (fun j writable => deposit_slot_effects b j wire signed frame writtenRoom.2 writable
      headers mapped programWindow direct facts)
  have loggedMem : t.mem = final.mem := by
    cases logged
    rfl
  have committed := deposit_commit_mem c metas signers loggedMem
  rw [committed]
  have read32 (i : Fin 10) (off : UInt64) (fit : off.toNat + 4 ≤ (b.acct i).data.size) :
      initial.readU32 (b.dataPtr i.val + off) = byteArrayReadU32 (b.acct i).data off.toNat := by
    have same : AccMemUnchanged b.sPre initial (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size) :=
      fun x _ => congrFun initialMem.symm x
    have value := same.readU32 (b.slot_spanValid (nd i)).1 (off := off) (by rwa [sizeNat])
    apply value.symm.trans
    simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
      using serializeTx_slot_readU32 c metas signers ix progId bounds
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (nd i)) off.toNat fit
  have read64 (i : Fin 10) (off : UInt64) (fit : off.toNat + 8 ≤ (b.acct i).data.size) :
      initial.readU64 (b.dataPtr i.val + off) = byteArrayReadU64 (b.acct i).data off.toNat := by
    have same : AccMemUnchanged b.sPre initial (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size) :=
      fun x _ => congrFun initialMem.symm x
    have value := same.readU64 (b.slot_spanValid (nd i)).1 (off := off) (by rwa [sizeNat])
    apply value.symm.trans
    simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
      using serializeTx_slot_readU64 c metas signers ix progId bounds
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (nd i)) off.toNat fit
  have readKey (i : Fin 10) (off : UInt64) (fit : off.toNat + 32 ≤ (b.acct i).data.size) :
      readPubkey initial (b.dataPtr i.val + off) = byteArrayReadPubkey (b.acct i).data off.toNat := by
    have same : AccMemUnchanged b.sPre initial (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size) :=
      fun x _ => congrFun initialMem.symm x
    have value := same.readPubkey (b.slot_spanValid (nd i)).1 (off := off) (by rwa [sizeNat])
    apply value.symm.trans
    simpa only [UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
      using serializeTx_slot_readPubkey c metas signers ix progId bounds
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (nd i)) off.toNat fit
  have clean {p n : Ptr} (span : SpanValid p n) : AccMemUnchanged initial priced p n :=
    before.to_memStackOr room.2 |>.accMemUnchanged span (fun _ _ hit => hit)
  have oldMagic := (clean layout.receiptSpan).readU32 (off := InsRecOff.magic) layout.receiptSpan (by decide)
  have oldBinding := (clean layout.receiptSpan).readPubkey (off := InsRecOff.pool)
    layout.receiptSpan (by decide)
  have oldPoolKey := (clean layout.poolKey).readPubkey (off := 0) layout.poolKey (by decide)
  simp only [u64_add_0] at oldPoolKey
  have keyPool : accKey initial a.pool = b.key 0 := by
    rw [epool]
    exact (b.slot_hdr_info_of_unchanged (nd 0) (initialHeader 0)).1
  have magicRead := read32 1 InsRecOff.magic (Nat.le_trans (by decide) recFits)
  have sharesRead := read64 1 InsRecOff.shares (Nat.le_trans (by decide) recFits)
  have pendingRead := read64 1 InsRecOff.pendingWithdrawShares (Nat.le_trans (by decide) recFits)
  change initial.readU64 (b.dataPtr 1 + InsRecOff.shares) =
    byteArrayReadU64 (b.acct 1).data InsRecOff.shares.toNat at sharesRead
  change initial.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares) =
    byteArrayReadU64 (b.acct 1).data InsRecOff.pendingWithdrawShares.toNat at pendingRead
  have bindingRead := readKey 1 InsRecOff.pool (Nat.le_trans (by decide) recFits)
  have totalRead := read64 0 InsPoolOff.totalShares (Nat.le_trans (by decide) poolSize)
  have delayRead := read64 0 InsPoolOff.withdrawDelaySlots (Nat.le_trans (by decide) poolSize)
  change initial.readU64 (b.dataPtr 0 + InsPoolOff.totalShares) =
    byteArrayReadU64 (b.acct 0).data InsPoolOff.totalShares.toNat at totalRead
  change initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) =
    byteArrayReadU64 (b.acct 0).data InsPoolOff.withdrawDelaySlots.toNat at delayRead
  have oldReceipt := deposit_old_fields init
  simp only [accKey] at oldReceipt keyPool
  rw [← oldMagic, ← oldBinding, ← oldPoolKey, keyPool, erec] at oldReceipt
  change initial.readU32 (b.dataPtr 1 + InsRecOff.magic) = 0 ∨
    (initial.readU32 (b.dataPtr 1 + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey initial (b.dataPtr 1 + InsRecOff.pool) = b.key 0) at oldReceipt
  have magicRead' : initial.readU32 (b.dataPtr 1 + InsRecOff.magic) =
      byteArrayReadU32 (b.acct 1).data InsRecOff.magic.toNat := magicRead
  have bindingRead' : readPubkey initial (b.dataPtr 1 + InsRecOff.pool) =
      byteArrayReadPubkey (b.acct 1).data InsRecOff.pool.toNat := bindingRead
  rw [magicRead', bindingRead'] at oldReceipt
  have magicReadZero : initial.readU32 (b.dataPtr 1 + 0) = byteArrayReadU32 (b.acct 1).data 0 :=
    magicRead'
  have receiptPresent : ∃ old, c.accts (b.key 1) = some old := by
    cases lookup : c.accts (b.key 1) with
    | some old => exact ⟨old, rfl⟩
    | none =>
      have zero : (b.acct 1).data.size = 0 := by
        change (c.acctOrEmpty (b.key 1)).data.size = 0
        simp [Chain.acctOrEmpty, lookup]
      have positive : InsRecOff.size.toNat = 136 := rfl
      omega
  obtain ⟨poolRead, poolFrame⟩ := facts.1 0 wp poolOwner
  obtain ⟨recRead, _⟩ := facts.1 1 wr recOwner
  have poolUnchanged := initSpec.1.accMemUnchanged layout.poolSpan
    (fun _ hit => not_inSpan_of_spansDisjoint (spansDisjoint_symm layout.separate) hit)
  have poolMagicBefore := (clean layout.poolSpan).readU32 (off := InsPoolOff.magic)
    layout.poolSpan (by decide)
  have initializedMagic := poolUnchanged.readU32 (off := InsPoolOff.magic) layout.poolSpan (by decide)
  have writtenMagic : written.readU32 (b.dataPtr 0 + InsPoolOff.magic) = MAGIC_INS_POOL := by
    rw [← epoolData]
    exact poolMagic.trans (initializedMagic.symm.trans (poolMagicBefore.symm.trans admission.poolMagic))
  have poolPostMagic : byteArrayReadU32 ((commitTx c metas signers final).acctOrEmpty (b.key 0)).data 0 =
      MAGIC_INS_POOL := by
    rw [poolRead.data_eq]
    rw [byteArrayReadU32_readByteArray _ _ _ _
      (Nat.le_trans (by decide : 4 ≤ InsPoolOff.size.toNat) poolSize) (by
      have := poolRead.span_valid.2
      omega)]
    have unchanged := poolFrame.readU32 (b.slot_spanValid (nd 0)).1 (off := InsPoolOff.magic) (by
      rw [sizeNat]
      exact Nat.le_trans (by decide) poolSize)
    exact unchanged.symm.trans writtenMagic
  obtain ⟨totalPost, sharesPost, pendingPost, magicPost, bindingPost, delayPost⟩ := readback
  have totalNav : navState.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) =
      initial.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) := by
    exact ((navMem.accMemUnchanged layout.poolSpan (fun _ _ hit => hit)).readU64
      layout.poolSpan (off := InsPoolOff.totalShares) (by decide)).symm
  have result : ∃ keys' dead', InsShareLedgerInv progId pool keys' dead' (commitTx c metas signers final) ∧
      (dead = 0 ∨ dead' = dead) ∧
      insPendingSum (commitTx c metas signers final) keys' = insPendingSum c keys ∧
      dead' = if b.key 0 = pool then
        deadAfterDeposit DEAD_INS_SHARES.toNat (insTotalShares c pool) nav.toNat dead else dead := by
    apply ins_deposit_ledger_cases (target := b.key 0) (rec := b.key 1) (minted := minted.toNat)
      (nav := nav.toNat) (amount := (initial.readU64 (a.ix.ptr + 1)).toNat) inv
    · exact poolSize
    · rw [poolRead.data_size_eq]
      exact poolSize
    · intro tracked
      obtain ⟨old, oldLookup, _, oldSize, _⟩ := inv.poolLive
      have oldAccount : b.acct 0 = old := by
        change c.acctOrEmpty (b.key 0) = old
        rw [tracked, AgaveAuto.acctOrEmpty_eq_of_lookup oldLookup]
      exact ⟨_, poolRead.lookup, poolRead.owner_eq.trans poolOwner,
        poolRead.data_size_eq.trans (congrArg (fun a => a.data.size) oldAccount |>.trans oldSize), poolPostMagic⟩
    · exact recSize
    · rcases oldReceipt with zero | valid
      · exact Or.inl zero
      · obtain ⟨old, oldLookup⟩ := receiptPresent
        have oldAccount : b.acct 1 = old := AgaveAuto.acctOrEmpty_eq_of_lookup oldLookup
        exact Or.inr ⟨old, oldLookup, oldAccount ▸ recOwner, oldAccount ▸ recSize,
          oldAccount ▸ valid.1, oldAccount ▸ valid.2⟩
    · exact ⟨_, recRead.lookup, recRead.owner_eq.trans recOwner, recRead.data_size_eq.trans recSize,
        magicPost.trans (by simpa only [erecData, insReceiptLayout] using fields.magic),
        bindingPost.trans (by simpa only [erecData] using fields.binding.trans keyPool)⟩
    · exact identity
    · exact owned
    · rw [sharesPost]
      have changed := fields.shares
      simpa only [erecData, magicReadZero, sharesRead, beq_iff_eq, insSharesOf, TxSlotBundle.acct,
        InsRecOff.magic, UInt64.reduceToNat] using changed
    · rw [pendingPost]
      have pending := congrArg UInt64.toNat fields.pending
      simpa only [erecData, magicReadZero, pendingRead, beq_iff_eq, apply_ite,
        UInt64.reduceToNat, insPendingOf, TxSlotBundle.acct, InsRecOff.magic] using pending
    · rw [delayPost]
      have delay := congrArg UInt64.toNat fields.delay
      simpa only [epoolData, delayRead, insDelayOf, TxSlotBundle.acct] using delay
    · have totalWritten : written.readU64 (b.dataPtr 0 + InsPoolOff.totalShares) = newTotal := by
        simpa only [epoolData] using fields.total
      rw [totalPost, totalWritten]
      unfold DepositPriceEquation at equation
      rw [totalNav, epoolData, totalRead] at equation
      simpa only [insTotalShares, TxSlotBundle.acct] using equation

  obtain ⟨ks, d, ledger, fixed, queue, exactDead⟩ := result
  refine ⟨ks, d, ledger, fixed, queue, ?_⟩
  by_cases tracked : b.key 0 = pool
  · by_cases first : insTotalShares c pool = 0
    · refine Or.inr ⟨a, kind, nav, navState, ?_⟩
      dsimp only
      rw [initialEq]
      refine ⟨admission, peek, navRun, ?_, first, ?_⟩
      · exact keyPool.trans tracked
      · simpa only [tracked, ite_true, deadAfterDeposit, first, ite_true] using exactDead
    · apply Or.inl
      simpa only [tracked, ite_true, deadAfterDeposit, first, ite_false] using exactDead
  · apply Or.inl
    simpa only [tracked, ite_false] using exactDead

/-- Compiled opcode 1 preserves the complete insurance ledger and aggregate queue.
The bootstrap witness records the actual pre-deposit NAV and exact reserved shares. -/
theorem ins_compiled_deposit_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 1)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys' dead', InsShareLedgerInv progId pool keys' dead'
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) ∧
      (dead = 0 ∨ dead' = dead) ∧
      insPendingSum
        (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) keys' =
        insPendingSum c keys ∧ InsDepositDeadWitness progId pool c metas signers ix hCpi dead dead' := by
  cases handler : InsuranceModule.handleDeposit ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post =>
    rw [ins_compiled_deposit_revert bounds nonempty opcode handler]
    exact ⟨keys, dead, inv, Or.inr rfl, rfl, Or.inl rfl⟩
  | ok result post =>
    cases result
    have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
    have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
    unfold executeChainTxnWithCpi
    dsimp only
    cases dispatched : InsuranceModule.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix progId hCpi) with
    | err error state => exact ⟨keys, dead, inv, Or.inr rfl, rfl, Or.inl rfl⟩
    | ok result state =>
      cases result
      have selected := ins_dispatch_deposit_run parsed read dispatched
      rw [handler] at selected
      cases selected
      exact deposit_success_preserves bounds env handler inv

/-- A compiled first deposit that bootstraps this pool reserves exactly its computed NAV + 1000.
The NAV is certified by the actual handler call on the serialized pre-state. -/
theorem ins_compiled_deposit_bootstrap_exact {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 1)
    (inv : InsShareLedgerInv progId pool keys dead c) (first : insTotalShares c pool = 0)
    (bootstrapped : insTotalShares
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) pool ≠ 0) :
    ∃ (keys' : List Pubkey) (a : InsLiquidityAccounts) (kind : UInt8) (nav : UInt64) (navState : SvmState),
      let initial := serializeTxWithCpi c metas signers ix progId hCpi
      InsShareLedgerInv progId pool keys' (nav.toNat + DEAD_INS_SHARES.toNat)
        (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) ∧
      InsLiquidityAdmission a ACC_MEM_LO initial ∧
      peekPoolKind ACC_MEM_LO initial = .ok kind initial ∧
      depositNav kind a.market.dataPtr initial = .ok nav navState ∧ accKey initial a.pool = pool := by
  obtain ⟨ks, d, ledger, _, _, history⟩ := ins_compiled_deposit_preserves bounds env nonempty opcode inv
  have zero : dead = 0 := by
    have total := inv.totalShares_eq
    omega
  rcases history with equal | bootstrap
  · have phase := ledger.phase
    rw [equal, zero] at phase
    rcases phase with virgin | reserved
    · exact False.elim (bootstrapped virgin.2)
    · have minimum : DEAD_INS_SHARES.toNat = 1000 := by decide
      omega
  · obtain ⟨a, kind, nav, navState, admission, peek, navRun, tracked, _, exactDead⟩ := bootstrap
    rw [exactDead] at ledger
    exact ⟨ks, a, kind, nav, navState, ledger, admission, peek, navRun, tracked⟩

/-- The successful bootstrap formula fixes the exact dead amount, including the pre-deposit NAV.
These are the same serialized price and receipt-sum equations used by the compiled deposit proof. -/
theorem ins_deposit_first_exact_dead {progId pool : Pubkey} {c post : Chain}
    {keys keys' : List Pubkey} {dead dead' nav amount minted : Nat}
    (inv : InsShareLedgerInv progId pool keys dead c)
    (after : InsShareLedgerInv progId pool keys' dead' post)
    (first : insTotalShares c pool = 0)
    (amount_gt : DEAD_INS_SHARES.toNat < amount)
    (mint : minted = amount - DEAD_INS_SHARES.toNat)
    (receiptSum : insSharesSum post keys' = insSharesSum c keys + minted)
    (price : insTotalShares post pool = nav + amount) :
    dead = 0 ∧ dead' = nav + DEAD_INS_SHARES.toNat := by
  have beforeTotal := inv.totalShares_eq
  have afterTotal := after.totalShares_eq
  omega

/-- Zero-NAV bootstrap reserves exactly 1000 shares, rather than merely at least 1000. -/
theorem ins_deposit_zero_nav_readback {dead' nav : Nat}
    (exactDead : dead' = nav + DEAD_INS_SHARES.toNat) (zeroNav : nav = 0) :
    dead' = DEAD_INS_SHARES.toNat ∧ dead' = 1000 := by
  have minimum : DEAD_INS_SHARES.toNat = 1000 := by decide
  omega

/-- A zero-NAV first deposit has exactly DEAD_INS_SHARES = 1000 dead shares. -/
theorem ins_deposit_zero_nav_exact_dead {progId pool : Pubkey} {c post : Chain}
    {keys keys' : List Pubkey} {dead dead' amount minted : Nat}
    (inv : InsShareLedgerInv progId pool keys dead c)
    (after : InsShareLedgerInv progId pool keys' dead' post)
    (first : insTotalShares c pool = 0)
    (amount_gt : DEAD_INS_SHARES.toNat < amount)
    (mint : minted = amount - DEAD_INS_SHARES.toNat)
    (receiptSum : insSharesSum post keys' = insSharesSum c keys + minted)
    (price : insTotalShares post pool = 0 + amount) :
    dead = 0 ∧ dead' = DEAD_INS_SHARES.toNat ∧ dead' = 1000 := by
  obtain ⟨zero, exactDead⟩ := ins_deposit_first_exact_dead inv after first amount_gt mint receiptSum price
  obtain ⟨reserved, thousand⟩ := ins_deposit_zero_nav_readback exactDead rfl
  exact ⟨zero, reserved, thousand⟩

/-- Every compiled deposit after bootstrap keeps the exact dead amount. -/
theorem ins_compiled_deposit_dead_immutable {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 1)
    (inv : InsShareLedgerInv progId pool keys dead c)
    (bootstrapped : dead ≠ 0 ∨ insTotalShares c pool ≠ 0) :
    ∃ keys', InsShareLedgerInv progId pool keys' dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  have nonzero : dead ≠ 0 := by
    rcases bootstrapped with hd | ht
    · exact hd
    · rcases inv.phase with virgin | reserved
      · exact False.elim (ht virgin.2)
      · have minimum : DEAD_INS_SHARES.toNat = 1000 := by decide
        omega
  obtain ⟨ks, d, ledger, fixed, _⟩ := ins_compiled_deposit_preserves bounds env nonempty opcode inv
  rcases fixed with zero | equal
  · exact False.elim (nonzero zero)
  · exact ⟨ks, equal ▸ ledger⟩

end Percolator.Verify.TypedShareLedgerInsDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerInsDeposit."
