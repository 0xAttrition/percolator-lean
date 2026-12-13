import Percolator.Verify.TypedShareLedgerVaultOps

/-!
Deposit accounting and execution building blocks for the compiled vault handler, opcode 2.

The compiled handler-to-commit bridge preserves receipt enumeration, exact share accounting,
and aggregate pending shares under the strict Agave CPI environment. Bootstrap reserves the
actual pre-deposit NAV plus DEAD_PV_SHARES, and every failed handler rolls back atomically.
-/

namespace Percolator.Verify.TypedShareLedgerVaultDeposit

open LeanSVM LeanSVM.Verify Percolator
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto

def depositKeys (rec : Pubkey) (keys : List Pubkey) : List Pubkey :=
  if rec ∈ keys then keys else rec :: keys

/-- Creating or topping up one receipt has the same enumeration update. -/
theorem deposit_receipts {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey}
    (receipts : ReceiptEnumeration vaultReceiptLayout progId pool keys c)
    (created : VaultRecBound progId pool c' rec)
    (others : ∀ k, k ≠ rec → (VaultRecBound progId pool c' k ↔ VaultRecBound progId pool c k)) :
    ReceiptEnumeration vaultReceiptLayout progId pool (depositKeys rec keys) c' := by
  unfold depositKeys
  split
  · rename_i member
    apply receipts.topup
    intro k
    by_cases eq : k = rec
    · subst k
      exact iff_of_true created (receipts.sound rec member)
    · exact others k eq
  · rename_i fresh
    exact receipts.fresh fresh created others


/-- The sum update uses one key list for fresh receipts, top-ups, and virgin deposits. -/
theorem deposit_share_sum {c c' : Chain} {keys : List Pubkey} {rec : Pubkey} {minted : Nat}
    (nodup : keys.Nodup)
    (changed : vaultSharesOf c' rec = (if rec ∈ keys then vaultSharesOf c rec else 0) + minted)
    (others : ∀ k ∈ keys, k ≠ rec → vaultSharesOf c' k = vaultSharesOf c k) :
    vaultSharesSum c' (depositKeys rec keys) = vaultSharesSum c keys + minted := by
  unfold depositKeys
  split
  · rename_i member
    have replace := sumMap_replace nodup member others
    rw [ite_eq_left member] at changed
    change (keys.map (vaultSharesOf c')).sum = (keys.map (vaultSharesOf c)).sum + minted
    omega
  · rename_i fresh
    rw [ite_eq_right fresh, Nat.zero_add] at changed
    have same := sumMap_congr (fun k member => others k member (fun eq => fresh (eq ▸ member)))
    change vaultSharesOf c' rec + (keys.map (vaultSharesOf c')).sum =
      (keys.map (vaultSharesOf c)).sum + minted
    omega

/-- Pending requests survive top-ups and contribute zero on a newly initialized receipt. -/
theorem deposit_pending_sum {c c' : Chain} {keys : List Pubkey} {rec : Pubkey}
    (nodup : keys.Nodup)
    (pending : vaultPendingOf c' rec = if rec ∈ keys then vaultPendingOf c rec else 0)
    (others : ∀ k ∈ keys, k ≠ rec → vaultPendingOf c' k = vaultPendingOf c k) :
    vaultPendingSum c' (depositKeys rec keys) = vaultPendingSum c keys := by
  unfold depositKeys
  split
  · rename_i member
    have replace := sumMap_replace nodup member others
    rw [ite_eq_left member] at pending
    change (keys.map (vaultPendingOf c')).sum = (keys.map (vaultPendingOf c)).sum
    omega
  · rename_i fresh
    rw [ite_eq_right fresh] at pending
    have same := sumMap_congr (fun k member => others k member (fun eq => fresh (eq ▸ member)))
    change vaultPendingOf c' rec + (keys.map (vaultPendingOf c')).sum =
      (keys.map (vaultPendingOf c)).sum
    omega

/-- Deposit readbacks preserve the ledger, including pre-existing zero-share receipts at zero supply. -/
theorem vault_deposit_ledger {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey}
    {dead minted nav amount : Nat}
    (inv : VaultShareLedgerInv progId pool keys dead c)
    (live : isLiveVault progId c' pool)
    (created : VaultRecBound progId pool c' rec)
    (identity : ∀ k, k ≠ rec → (VaultRecBound progId pool c' k ↔ VaultRecBound progId pool c k))
    (changed : vaultSharesOf c' rec = (if rec ∈ keys then vaultSharesOf c rec else 0) + minted)
    (shares : ∀ k ∈ keys, k ≠ rec → vaultSharesOf c' k = vaultSharesOf c k)
    (pending : vaultPendingOf c' rec = if rec ∈ keys then vaultPendingOf c rec else 0)
    (pendingOthers : ∀ k ∈ keys, k ≠ rec → vaultPendingOf c' k = vaultPendingOf c k)
    (pendingTotal : vaultTotalPendingShares c' pool = vaultTotalPendingShares c pool)
    (pricing : (vaultTotalShares c pool = 0 ∧ DEAD_PV_SHARES.toNat < amount ∧
        minted = amount - DEAD_PV_SHARES.toNat ∧ vaultTotalShares c' pool = nav + amount) ∨
      (0 < vaultTotalShares c pool ∧ vaultTotalShares c' pool = vaultTotalShares c pool + minted)) :
    ∃ dead', VaultShareLedgerInv progId pool (depositKeys rec keys) dead' c' ∧
      (dead = 0 ∨ dead' = dead) ∧
      dead' = deadAfterDeposit DEAD_PV_SHARES.toNat (vaultTotalShares c pool) nav dead := by
  have pendingSum := deposit_pending_sum inv.receipts.nodup pending pendingOthers
  have oldSum := inv.totalShares_eq
  have enumeration := deposit_receipts inv.receipts created identity
  have sum := deposit_share_sum inv.receipts.nodup changed shares
  have arithmetic : ∃ dead', vaultTotalShares c' pool =
      vaultSharesSum c' (depositKeys rec keys) + dead' ∧
      DeadPhase DEAD_PV_SHARES.toNat (vaultTotalShares c' pool) dead' ∧
      (dead = 0 ∨ dead' = dead) := by
    rcases pricing with virgin | later
    · have oldSum := inv.totalShares_eq
      have zero : dead = 0 := by omega
      refine ⟨nav + DEAD_PV_SHARES.toNat, ?_, Or.inr (by omega), Or.inl zero⟩
      omega
    · exact ⟨dead, by omega, Or.inr (deadPhase_supply_positive inv.phase later.1), Or.inr rfl⟩
  obtain ⟨dead', total, phase, fixed⟩ := arithmetic
  have exactDead : dead' = deadAfterDeposit DEAD_PV_SHARES.toNat (vaultTotalShares c pool) nav dead := by
    rcases pricing with first | later
    · have initialZero : vaultSharesSum c keys = 0 := by omega
      have postSum : vaultSharesSum c' (depositKeys rec keys) = minted := by omega
      simp only [deadAfterDeposit, first.1, ite_true]
      omega
    · rw [deadAfterDeposit_later (by omega)]
      rcases fixed with zero | equal
      · have minimum := deadPhase_supply_positive inv.phase later.1
        have positive : DEAD_PV_SHARES.toNat = 1000 := by decide
        omega
      · exact equal
  refine ⟨dead', ⟨enumeration, ?_, ?_, live, total, phase, ?_, ?_⟩, fixed, exactDead⟩
  · obtain ⟨a, post, _⟩ := live
    exact ⟨a, post⟩
  · obtain ⟨a, post, owner, _⟩ := live
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup post]
    exact owner
  · rw [pendingTotal, inv.totalPendingShares_eq, pendingSum]
  · intro k member
    by_cases eq : k = rec
    · subst k
      rw [changed, pending]
      by_cases old : rec ∈ keys
      · simp only [ite_eq_left old]
        exact Nat.le_trans (inv.pending_le rec old) (Nat.le_add_right _ _)
      · rw [ite_eq_right old]
        exact Nat.zero_le _
    · have old : k ∈ keys := by
        unfold depositKeys at member
        split at member
        · exact member
        · exact (List.mem_cons.mp member).resolve_left eq
      rw [shares k old eq, pendingOthers k old eq]
      exact inv.pending_le k old

/-- Bootstrap reserves the pre-existing NAV as well as the permanent minimum shares. -/
theorem vault_deposit_first_exact_dead {progId vault : Pubkey} {c post : Chain}
    {keys keys' : List Pubkey} {dead dead' nav amount minted : Nat}
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (after : VaultShareLedgerInv progId vault keys' dead' post)
    (first : vaultTotalShares c vault = 0)
    (amount_gt : DEAD_PV_SHARES.toNat < amount)
    (mint : minted = amount - DEAD_PV_SHARES.toNat)
    (receiptSum : vaultSharesSum post keys' = vaultSharesSum c keys + minted)
    (price : vaultTotalShares post vault = nav + amount) :
    dead = 0 ∧ dead' = nav + DEAD_PV_SHARES.toNat := by
  have beforeTotal := inv.totalShares_eq
  have afterTotal := after.totalShares_eq
  omega

/-- A clean bootstrap has exactly 1000 permanently unowned shares. -/
theorem vault_deposit_zero_nav_exact_dead {dead' nav : Nat}
    (exactDead : dead' = nav + DEAD_PV_SHARES.toNat) (zeroNav : nav = 0) :
    dead' = DEAD_PV_SHARES.toNat ∧ dead' = 1000 := by
  have minimum : DEAD_PV_SHARES.toNat = 1000 := by decide
  omega

/-- The compiled receipt update leaves both queue words exact, including the aggregate word. -/
theorem deposit_apply_fields {rData vData : Ptr} {existing : Bool}
    {curSlot amount minted total : UInt64} {s t : SvmState}
    (receiptSpan : SpanValid rData PvRecOff.size) (vaultSpan : SpanValid vData PvOff.size)
    (separate : spansDisjoint rData PvRecOff.size vData PvOff.size)
    (run : pvApplyDepositReceipt rData vData existing curSlot amount minted total s = .ok () t) :
    MemStackOr s t (fun x => inSpan rData PvRecOff.size x ∨ inSpan vData PvOff.size x) ∧
      (t.readU64 (rData + PvRecOff.shares)).toNat =
        (s.readU64 (rData + PvRecOff.shares)).toNat + minted.toNat ∧
      t.readU64 (vData + PvOff.totalShares) = total ∧
      t.readU64 (rData + PvRecOff.pendingWithdrawShares) =
        s.readU64 (rData + PvRecOff.pendingWithdrawShares) ∧
      t.readU64 (vData + PvOff.totalPendingShares) = s.readU64 (vData + PvOff.totalPendingShares) ∧
      t.readU32 (rData + PvRecOff.magic) = s.readU32 (rData + PvRecOff.magic) ∧
      readPubkey t (rData + PvRecOff.vault) = readPubkey s (rData + PvRecOff.vault) := by
  have effects := Percolator.Verify.TypedVaultAmmRewards.compiled_pv_applyDeposit_effects
    receiptSpan vaultSpan separate run
  unfold pvApplyDepositReceipt at run
  svm_symexec +split run using [accruePvReceipt]
  all_goals
    refine ⟨by svm_pres_close, effects.1, effects.2.2.2.1, ?_, ?_, ?_, ?_⟩
    all_goals svm_pres_close

/-- The pricing program is the two-arm expression in `handleDepositVault`. -/
def depositPricing (vData : Ptr) (amount total nav : UInt64) : SolanaM (UInt64 × UInt64) :=
  if total == 0 then do
    let minDep ← loadU64 vData PvOff.minDeposit
    SolanaM.require (amount >= minDep && amount > DEAD_PV_SHARES) PErr.invalidParams
    let next ← checkedAdd64 nav amount
    pure (amount - DEAD_PV_SHARES, next)
  else do
    SolanaM.require (nav > 0) PErr.nonzeroState
    let minted ← Math.mulDiv64 amount total nav
    SolanaM.require (minted > 0) PErr.invalidParams
    let next ← checkedAdd64 total minted
    pure (minted, next)

/-- Successful pricing exposes exact natural-number equations without wraparound. -/
theorem deposit_pricing_spec {vData : Ptr} {amount total nav minted newTotal : UInt64} {s t : SvmState}
    (room : MathSpecs.StackRoom s 8)
    (run : depositPricing vData amount total nav s = .ok (minted, newTotal) t) :
    MathSpecs.StackStep s t 8 ∧ SymExec.SymFrame (fun _ => False) s t ∧
      t.cpiHandler = s.cpiHandler ∧
      ((total.toNat = 0 ∧ DEAD_PV_SHARES.toNat < amount.toNat ∧
          minted.toNat = amount.toNat - DEAD_PV_SHARES.toNat ∧
          newTotal.toNat = nav.toNat + amount.toNat) ∨
        (0 < total.toNat ∧ 0 < nav.toNat ∧
          minted.toNat = amount.toNat * total.toNat / nav.toNat ∧
          newTotal.toNat = total.toNat + minted.toNat)) := by
  unfold depositPricing at run
  svm_symexec +split run
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret
    subst t
    have positive := UInt64.lt_iff_toNat_lt.mp hreq.2
    exact ⟨.refl _ _, .refl _ _, rfl, Or.inl ⟨congrArg UInt64.toNat hc, positive,
      u64_sub_toNat_noWrap (Nat.le_of_lt positive), u64_add_toNat_noWrap hadd⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret
    have spec := MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ room hmulDiv
    exact ⟨spec.2.2.2.2.1, SymExec.SymFrame.of_mulDiv64 room.1 hmulDiv,
      (MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2,
      Or.inr ⟨Nat.pos_of_ne_zero (fun zero => hc (UInt64.toNat_inj.mp zero)),
        UInt64.lt_iff_toNat_lt.mp hreq, spec.2.1, u64_add_toNat_noWrap hadd⟩⟩

/-- Successful opcode 2 dispatch reaches the deposit handler with the same entry state. -/
theorem vault_dispatch_deposit_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 2) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleDepositVault input s = .ok () t := by
  unfold PercolatorVault.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail

/-- All failed opcode 2 handlers roll back every account, including receipt initialization and CPI. -/
theorem vault_compiled_deposit_revert {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 2)
    (handler : handleDepositVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post) :
    executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = c := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases dispatched : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err code state => rfl
  | ok result state =>
    cases result
    have selected := vault_dispatch_deposit_run parsed read dispatched
    rw [handler] at selected
    cases selected

/-- Exact unsigned seven-account Core collateral-deposit wire. -/
theorem deposit_cpi_decode {s t : SvmState}
    {program dex pfl owner token mint dexVault tokenProgram : AccountView} {accs amount : UInt64}
    (room : MathSpecs.StackRoom s 1208) (nz : (1208 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, pfl, owner, token, mint, dexVault, tokenProgram], inAccMem a 88)
    (table : s.readU64 (accs + 0) = dex ∧ s.readU64 (accs + 8) = pfl ∧
      s.readU64 (accs + 16) = owner ∧ s.readU64 (accs + 24) = token ∧
      s.readU64 (accs + 32) = mint ∧ s.readU64 (accs + 40) = dexVault ∧
      s.readU64 (accs + 48) = tokenProgram)
    (run : cpiVaultTransfer7 program accs IxOp.depositCollateral amount 0 0 0 0 0 s = .ok () t) :
    let buf := s.stackSp - 1208
    let entries := Percolator.Verify.TypedVaultWithdrawCpi.vtEntries dex pfl owner token mint dexVault tokenProgram
    let views := [dex, pfl, owner, token, mint, dexVault, tokenProgram]
    let L : CpiBufLayout := ⟨buf, buf + 40, buf + 280, entries, views, 0, 0⟩
    ∃ u, CpiInvokeSpec s u L.call program ⟨buf + 1120, 9⟩ entries views ∧
      SignedCpiCallSpec L.call u t ∧ CpiScratchFrame buf s.stackSp s u ∧
      CpiStaging.CfgKept s u ∧ u.mem (L.call.inv u).dataPtr = IxOp.depositCollateral ∧
      AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t := by
  intro buf entries views L
  have bg : CpiScratchBudget s 1208 buf := CpiScratchBudget.of_room room nz
  have fit : L.Fits buf s.stackSp := by
    have fits := Percolator.Verify.TypedVaultWithdrawCpi.vt_fits bg dex pfl owner token mint dexVault tokenProgram
    exact ⟨fits.ixBounds, fits.metasBounds, fits.infosBounds, fits.stackLimit,
      fits.disjIxMetas, fits.disjIxInfos, fits.disjMetasInfos, fits.metasCount, fits.viewsCount⟩
  obtain ⟨s2, sM, sI, u, hOp, hM, hI, hX, wire, scratch, cfg, _, _, _, bytes, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 280) (kd := 1120)
      program IxOp.depositCollateral amount bg fit mems rfl rfl rfl (by decide) (by
        change 40 + 16 * 7 ≤ 1120
        decide) (by
        change 280 + 56 * 7 ≤ 1120
        decide) (by decide)
  unfold cpiVaultTransfer7 at run
  have hreq : ∀ (f : Unit → SolanaM Unit) (e : UInt64) (w : SvmState),
      (SolanaM.require ((0 : UInt64) ≤ MAX_LEGS) e >>= f) w = f () w := fun _ _ _ => rfl
  rw [hreq] at run
  rw [Percolator.Verify.TypedVaultWithdrawCpi.bind_loadU64_eq,
    Percolator.Verify.TypedVaultWithdrawCpi.bind_loadU64_eq,
    Percolator.Verify.TypedVaultWithdrawCpi.bind_loadU64_eq,
    Percolator.Verify.TypedVaultWithdrawCpi.bind_loadU64_eq,
    Percolator.Verify.TypedVaultWithdrawCpi.bind_loadU64_eq,
    Percolator.Verify.TypedVaultWithdrawCpi.bind_loadU64_eq,
    Percolator.Verify.TypedVaultWithdrawCpi.bind_loadU64_eq,
    table.1, table.2.1, table.2.2.1, table.2.2.2.1, table.2.2.2.2.1,
    table.2.2.2.2.2.1, table.2.2.2.2.2.2] at run
  simp only [show ¬ ((0 : UInt64) > 0) from by decide,
    show (7 : UInt64) + 0 = 7 from rfl, show ((0 : UInt8) != 0) = false from rfl, Bool.false_eq_true,
    ↓reduceIte] at run
  have alloc : stackAlloc 1208 s = .ok buf { s with stackSp := buf } := rfl
  obtain ⟨_, _, allocRun, run⟩ := (bind_ok_iff ..).mp run
  rw [alloc] at allocRun
  cases allocRun
  have grouped : (do
      (storeU8 (buf + 1120) 0 IxOp.depositCollateral >>= fun _ => storeU64 (buf + 1120) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) (buf + 1120) 9
      let rc ← sysInvokeSignedC buf (buf + 280) 7 0 0
      SolanaM.require (rc == 0) rc) { s with stackSp := buf } = .ok () t := by
    simpa only [L, entries, views, Percolator.Verify.TypedVaultWithdrawCpi.vtEntries, writeMetasList,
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
  change u.mem (L.call.inv u).dataPtr :: _ = IxOp.depositCollateral :: _ at payload
  have low : buf.toNat ≤ s.stackSp.toNat := by
    have := bg.bNat
    omega
  have frame : AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t :=
    ⟨fun x out => (signed.frame.mem x fun h => out (h.imp
      (fun h => Nat.lt_of_lt_of_le (scratch.sp ▸ h) low) id)).trans
        (wire.above x (Nat.le_of_not_gt fun h => out (.inl h))),
      ⟨by omega, Nat.le_trans signed.frame.stack.2 (scratch.sp ▸ low)⟩,
      signed.frame.slotEq.trans scratch.slot⟩
  exact ⟨u, wire, signed, scratch, cfg, (List.cons.inj payload).1, frame⟩

theorem vault_deposit_ledger_cases {progId pool target rec : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead minted nav amount : Nat}
    (inv : VaultShareLedgerInv progId pool keys dead c)
    (oldPoolSize : PvOff.size.toNat ≤ (c.acctOrEmpty target).data.size)
    (poolSize : PvOff.size.toNat ≤ (c'.acctOrEmpty target).data.size)
    (live : target = pool → isLiveVault progId c' target)
    (receiptSize : (c.acctOrEmpty rec).data.size = PvRecOff.size.toNat)
    (oldReceipt : byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 ∨ VaultRecBound progId target c rec)
    (created : VaultRecBound progId target c' rec)
    (identity : ∀ k, k ≠ target → k ≠ rec →
      (VaultRecBound progId pool c' k ↔ VaultRecBound progId pool c k))
    (owned : ∀ k a, k ≠ target → k ≠ rec → c.accts k = some a → a.owner = progId →
      ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (changed : vaultSharesOf c' rec =
      (if byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 then 0 else vaultSharesOf c rec) + minted)
    (pending : vaultPendingOf c' rec =
      if byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 then 0 else vaultPendingOf c rec)
    (pendingTotal : vaultTotalPendingShares c' target = vaultTotalPendingShares c target)
    (pricing : (vaultTotalShares c target = 0 ∧ DEAD_PV_SHARES.toNat < amount ∧
        minted = amount - DEAD_PV_SHARES.toNat ∧ vaultTotalShares c' target = nav + amount) ∨
      (0 < vaultTotalShares c target ∧
        vaultTotalShares c' target = vaultTotalShares c target + minted)) :
    ∃ keys' dead', VaultShareLedgerInv progId pool keys' dead' c' ∧ (dead = 0 ∨ dead' = dead) ∧
      vaultPendingSum c' keys' = vaultPendingSum c keys ∧
      dead' = if target = pool then
        deadAfterDeposit DEAD_PV_SHARES.toNat (vaultTotalShares c pool) nav dead else dead := by
  have oldNotReceipt {bound : Pubkey} : ¬ VaultRecBound progId bound c target := by
    rintro ⟨a, old, _, size, _, _⟩
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, size] at oldPoolSize
    exact (by decide : ¬ PvOff.size.toNat ≤ vaultReceiptLayout.size) oldPoolSize
  have newNotReceipt {bound : Pubkey} : ¬ VaultRecBound progId bound c' target := by
    rintro ⟨a, post, _, size, _, _⟩
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup post, size] at poolSize
    exact (by decide : ¬ PvOff.size.toNat ≤ vaultReceiptLayout.size) poolSize
  have oldBinding {bound : Pubkey} (receipt : VaultRecBound progId bound c rec) : bound = target := by
    obtain ⟨a, old, _, _, magic, binding⟩ := receipt
    rcases oldReceipt with zero | valid
    · rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, magic] at zero
      exact False.elim ((by decide : MAGIC_PVREC ≠ 0) zero)
    · obtain ⟨b, before, _, _, _, targetBinding⟩ := valid
      have eq := Option.some.inj (old.symm.trans before)
      subst b
      exact binding.symm.trans targetBinding
  have newBinding {bound : Pubkey} (receipt : VaultRecBound progId bound c' rec) : bound = target := by
    obtain ⟨a, post, _, _, _, binding⟩ := receipt
    obtain ⟨b, after, _, _, _, targetBinding⟩ := created
    have eq := Option.some.inj (post.symm.trans after)
    subst b
    exact binding.symm.trans targetBinding
  have dataSame {k : Pubkey} (notTarget : k ≠ target) (notRec : k ≠ rec)
      (account : ∃ a, c.accts k = some a ∧ a.owner = progId) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a, old, owner⟩ := account
    obtain ⟨a', post, _, data⟩ := owned k a notTarget notRec old owner
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, AgaveAuto.acctOrEmpty_eq_of_lookup post]
    exact data
  have receiptData {k : Pubkey} (member : k ∈ keys) (notRec : k ≠ rec) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    have receipt := inv.receipts.sound k member
    have notTarget : k ≠ target := by
      intro eq
      exact oldNotReceipt (eq ▸ receipt)
    obtain ⟨a, old, owner, _⟩ := receipt
    exact dataSame notTarget notRec ⟨a, old, owner⟩
  have shares (k : Pubkey) (member : k ∈ keys) (notRec : k ≠ rec) :
      vaultSharesOf c' k = vaultSharesOf c k := congrArg
    (fun data => (byteArrayReadU64 data PvRecOff.shares.toNat).toNat) (receiptData member notRec)
  have queues (k : Pubkey) (member : k ∈ keys) (notRec : k ≠ rec) :
      vaultPendingOf c' k = vaultPendingOf c k := congrArg
    (fun data => (byteArrayReadU64 data PvRecOff.pendingWithdrawShares.toNat).toNat)
    (receiptData member notRec)
  have receipts (k : Pubkey) (notRec : k ≠ rec) :
      VaultRecBound progId pool c' k ↔ VaultRecBound progId pool c k := by
    by_cases eq : k = target
    · subst k
      exact iff_of_false newNotReceipt oldNotReceipt
    · exact identity k eq notRec
  by_cases tracked : target = pool
  · subst target
    have fresh : byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 ↔ rec ∉ keys := by
      constructor
      · intro zero member
        obtain ⟨a, old, _, _, magic, _⟩ := inv.receipts.sound rec member
        rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, magic] at zero
        exact (by decide : MAGIC_PVREC ≠ 0) zero
      · intro absent
        exact oldReceipt.resolve_right (fun receipt => absent (inv.receipts.complete rec receipt))
    have prior : (if byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 then 0 else vaultSharesOf c rec) =
        if rec ∈ keys then vaultSharesOf c rec else 0 := by
      by_cases member : rec ∈ keys
      · rw [ite_eq_right (fun zero => (fresh.mp zero) member), ite_eq_left member]
      · rw [ite_eq_left (fresh.mpr member), ite_eq_right member]
    have queue : (if byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 then 0 else vaultPendingOf c rec) =
        if rec ∈ keys then vaultPendingOf c rec else 0 := by
      by_cases member : rec ∈ keys
      · rw [ite_eq_right (fun zero => (fresh.mp zero) member), ite_eq_left member]
      · rw [ite_eq_left (fresh.mpr member), ite_eq_right member]
    obtain ⟨dead', ledger, fixed, exactDead⟩ := vault_deposit_ledger inv (live rfl) created receipts
      (changed.trans (congrArg (· + minted) prior)) shares (pending.trans queue) queues pendingTotal pricing
    exact ⟨depositKeys rec keys, dead', ledger, fixed,
      deposit_pending_sum inv.receipts.nodup (pending.trans queue) queues, by
        simpa only [ite_true] using exactDead⟩
  · have notRec : pool ≠ rec := by
      intro eq
      obtain ⟨a, old, _, size, _⟩ := inv.vaultLive
      rw [← eq, AgaveAuto.acctOrEmpty_eq_of_lookup old] at receiptSize
      change a.data.size = 304 at size
      change a.data.size = 152 at receiptSize
      omega
    obtain ⟨a, old, owner, size, magic⟩ := inv.vaultLive
    obtain ⟨a', post, ownerEq, dataEq⟩ := owned pool a (Ne.symm tracked) notRec old owner
    have vaultLive : isLiveVault progId c' pool :=
      ⟨a', post, ownerEq.trans owner, dataEq ▸ size, dataEq ▸ magic⟩
    have poolData := dataSame (Ne.symm tracked) notRec ⟨a, old, owner⟩
    have allReceipts (k : Pubkey) : VaultRecBound progId pool c' k ↔ VaultRecBound progId pool c k := by
      by_cases eq : k = rec
      · subst k
        exact iff_of_false (fun receipt => tracked (newBinding receipt).symm)
          (fun receipt => tracked (oldBinding receipt).symm)
      · exact receipts k eq
    have listedNotRec (k : Pubkey) (member : k ∈ keys) : k ≠ rec := by
      intro eq
      subst k
      exact tracked (oldBinding (inv.receipts.sound rec member)).symm
    refine ⟨keys, dead, vault_ledger_of_fields allReceipts vaultLive ?_ ?_
      (fun k member => shares k member (listedNotRec k member))
      (fun k member => queues k member (listedNotRec k member)) inv, Or.inr rfl, ?_⟩
    · exact congrArg (fun data => (byteArrayReadU64 data PvOff.totalShares.toNat).toNat) poolData
    · exact congrArg (fun data => (byteArrayReadU64 data PvOff.totalPendingShares.toNat).toNat) poolData
    · exact ⟨sumMap_congr (fun k member => queues k member (listedNotRec k member)), by
        simp only [tracked, ite_false]⟩

structure DepositAccounts where
  n : UInt64
  vault : AccountView
  receipt : AccountView
  depositor : AccountView
  depositorTok : AccountView
  dex : AccountView
  vaultPfl : AccountView
  mint : AccountView
  dexVault : AccountView
  tokProg : AccountView
  percProg : AccountView
  ix : LeanSVM.ByteSlice
  progId : Ptr

/-- The handler suffix after the pure admission checks, before receipt initialization. -/
def depositBody (a : DepositAccounts) (amount : UInt64) (rMagic : UInt32) : SolanaM Unit := do
  let vData := a.vault.dataPtr
  let rData := a.receipt.dataPtr
  if rMagic == 0 then
    SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
    CPI.zeroWords rData 0 (PvRecOff.size >>> 3)
    storeU32 rData PvRecOff.magic MAGIC_PVREC
    pubkeyCopy (rData + PvRecOff.vault) (AccountView.keyPtr a.vault)
    pubkeyCopy (rData + PvRecOff.owner) (AccountView.keyPtr a.depositor)
  else
    SolanaM.require (rMagic == MAGIC_PVREC) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (rData + PvRecOff.vault) (AccountView.keyPtr a.vault)) VErr.vaultMismatch
    SolanaM.require (← pubkeyEq (rData + PvRecOff.owner) (AccountView.keyPtr a.depositor)) PErr.ownerMismatch

  let minSharesOut ← OracleAmmMatcher.ammOptIxU64 a.ix 17 9
  let curSlot ← PercolatorVault.getClockSlot
  let nMkts ← pvDepositMktCount vData a.vaultPfl a.n
  let mktStart ← if nMkts > 0 then AccountView.nextCursor a.percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr a.percProg)
  storeU64 mCtx 16 nMkts
  let (totCap, navDep) ← loadFreshPvNav vData a.vaultPfl a.percProg mCtx curSlot 1
  pvCheckDepositSpotAligned vData a.vaultPfl a.percProg mCtx
  SolanaM.require (navDep == totCap) PErr.nonzeroState
  let depCap ← loadU64 vData PvOff.depositCap
  let postNav ← checkedAdd64 navDep amount
  if depCap > 0 then SolanaM.require (postNav <= depCap) VErr.capExceeded

  let totSh ← loadU64 vData PvOff.totalShares
  let (mintSh, newTotSh) ← if totSh == 0 then do
      let minDep ← loadU64 vData PvOff.minDeposit
      SolanaM.require (amount >= minDep && amount > DEAD_PV_SHARES) PErr.invalidParams
      let tot ← checkedAdd64 navDep amount
      pure (amount - DEAD_PV_SHARES, tot)
    else do
      SolanaM.require (navDep > 0) PErr.nonzeroState
      let m ← Math.mulDiv64 amount totSh navDep
      SolanaM.require (m > 0) PErr.invalidParams
      let tot ← checkedAdd64 totSh m
      pure (m, tot)

  SolanaM.require (mintSh >= minSharesOut) VErr.minSharesNotMet

  pvApplyDepositReceipt rData vData (rMagic != 0) curSlot amount mintSh newTotSh

  let accs7 ← stackAlloc 56
  storeU64 accs7 0  a.dex
  storeU64 accs7 8  a.vaultPfl
  storeU64 accs7 16 a.depositor
  storeU64 accs7 24 a.depositorTok
  storeU64 accs7 32 a.mint
  storeU64 accs7 40 a.dexVault
  storeU64 accs7 48 a.tokProg
  cpiVaultTransfer7 a.percProg accs7 IxOp.depositCollateral amount 0 0 0

/-- Pure admission facts are all obtained before the first receipt write. -/
structure DepositAdmission (a : DepositAccounts) (input : Ptr) (s : SvmState) : Prop where
  parsed : Input.parseIxOnly input s = .ok (a.n, a.vault, a.ix, a.progId) s
  count : 10 ≤ a.n.toNat
  next0 : AccountView.nextCursor a.vault s = .ok a.receipt s
  next1 : AccountView.nextCursor a.receipt s = .ok a.depositor s
  next2 : AccountView.nextCursor a.depositor s = .ok a.depositorTok s
  next3 : AccountView.nextCursor a.depositorTok s = .ok a.dex s
  next4 : AccountView.nextCursor a.dex s = .ok a.vaultPfl s
  next5 : AccountView.nextCursor a.vaultPfl s = .ok a.mint s
  next6 : AccountView.nextCursor a.mint s = .ok a.dexVault s
  next7 : AccountView.nextCursor a.dexVault s = .ok a.tokProg s
  next8 : AccountView.nextCursor a.tokProg s = .ok a.percProg s
  canonical : ∀ v ∈ [a.vault, a.receipt, a.depositor, a.depositorTok, a.dex,
    a.vaultPfl, a.mint, a.dexVault, a.tokProg, a.percProg], s.readU8 v = ABI.nonDupMarker
  wp : s.readU8 (a.vault + ABI.accIsWritableOffset) ≠ 0
  wr : s.readU8 (a.receipt + ABI.accIsWritableOffset) ≠ 0
  poolOwned : accOwner s a.vault = readPubkey s a.progId
  poolLength : s.readU64 (a.vault + ABI.accDataLenOffset) = PvOff.size
  poolMagic : s.readU32 (a.vault.dataPtr + PvOff.magic) = MAGIC_PVAULT
  recOwned : accOwner s a.receipt = readPubkey s a.progId
  recLength : s.readU64 (a.receipt + ABI.accDataLenOffset) = PvRecOff.size

/-- Decoding the compiled handler reaches the actual initialization and pricing suffix. -/
theorem deposit_handler_split {input : Ptr} {s t : SvmState}
    (run : handleDepositVault input s = .ok () t) :
    ∃ a, DepositAdmission a input s ∧
      depositBody a (s.readU64 (a.ix.ptr + 1)) (s.readU32 (a.receipt.dataPtr + PvRecOff.magic)) s = .ok () t := by
  unfold handleDepositVault at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  refine ⟨⟨n, vault, receipt, depositor, depositorTok, dex, vaultPfl, mint, dexVault, tokProg, percProg,
    ix, progId⟩, ?_, ?_⟩
  · refine ⟨hparse, ?_, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4,
      hcursor_5, hcursor_6, hcursor_7, hcursor_8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact UInt64.le_iff_toNat_le.mp hreq.1
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals assumption
    all_goals assumption
  · exact run

private theorem deposit_scale_pure (a b : UInt64) : PureM (OracleAdapter.scaleU64ToE6 a b) := by
  unfold OracleAdapter.scaleU64ToE6
  exact SvmPeel.PureOp.pureM

private theorem deposit_scale_ceil_pure (a b : UInt64) :
    PureM (OracleAdapter.scaleU64ToE6Ceil a b) := by
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6 a b) :=
    fun a b => ⟨deposit_scale_pure a b⟩
  unfold OracleAdapter.scaleU64ToE6Ceil
  exact SvmPeel.PureOp.pureM

private theorem deposit_div_pure (a b c : UInt64) : PureM (OracleAdapter.divU128By64 a b c) := by
  unfold OracleAdapter.divU128By64
  exact SvmPeel.PureOp.pureM

private theorem deposit_div_ceil_pure (a b c : UInt64) : PureM (OracleAdapter.divU128By64Ceil a b c) := by
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64 a b c) :=
    fun a b c => ⟨deposit_div_pure a b c⟩
  unfold OracleAdapter.divU128By64Ceil
  exact SvmPeel.PureOp.pureM

private theorem deposit_scale128_pure (a b c : UInt64) : PureM (OracleAdapter.scaleU128ToE6 a b c) := by
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6 a b) :=
    fun a b => ⟨deposit_scale_pure a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64 a b c) :=
    fun a b c => ⟨deposit_div_pure a b c⟩
  unfold OracleAdapter.scaleU128ToE6
  exact SvmPeel.PureOp.pureM

private theorem deposit_parse_feed_pure (feed : AccountView) (a b c : Ptr) (ft : UInt8)
    (p q : Bool) (m cs ct : UInt64) :
    PureM (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) := by
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6 a b) :=
    fun a b => ⟨deposit_scale_pure a b⟩
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6Ceil a b) :=
    fun a b => ⟨deposit_scale_ceil_pure a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64 a b c) :=
    fun a b c => ⟨deposit_div_pure a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64Ceil a b c) :=
    fun a b c => ⟨deposit_div_ceil_pure a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.scaleU128ToE6 a b c) :=
    fun a b c => ⟨deposit_scale128_pure a b c⟩
  unfold OracleAdapter.parseOracleFeed
  dsimp only
  repeat'
    first
    | exact SvmPeel.PureOp.pureM
    | refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_
    | refine PureM.ite _ (fun _ => ?_) fun _ => ?_

/-- One live market/feed validation uses only arithmetic scratch on the stack. -/
theorem deposit_pair_stack {vData ammData : Ptr} {perc market feed : AccountView}
    {slot ts : UInt64} {s t : SvmState} {isWithdraw : Bool}
    (room : 8 ≤ s.stackSp.toNat) (_hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 8 := by
  haveI : ∀ d mid i n, SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d mid i n) :=
    fun d mid i n => ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d mid i n⟩
  haveI : ∀ feed a b c ft p q m cs ct,
      SvmPeel.PureOp (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) :=
    fun feed a b c ft p q m cs ct => ⟨deposit_parse_feed_pure feed a b c ft p q m cs ct⟩
  unfold pvDepositPairAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup]
  all_goals
    first
    | exact ⟨hframe, hstack⟩
    | subst t
      exact ⟨.refl _ _, .refl _ _⟩

private theorem deposit_pair_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {vData ammData : Ptr} {perc market feed : AccountView} {slot ts : UInt64} {s t : SvmState} {isWithdraw : Bool}
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw >>= f) s = .ok r t) :
    ∃ u, pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw s = .ok () u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 8 ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have effect := deposit_pair_stack room hi head
  exact ⟨u, head, effect.1, effect.2, tail⟩

/-- Every market/feed pair frames all account memory, including vault and receipt queues. -/
theorem deposit_pairs_stack {vData ammData : Ptr} {perc : AccountView}
    {mc fc rem slot ts : UInt64} {s t : SvmState} {isWithdraw : Bool}
    (room : rem.toNat * 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvDepositPairsLoop vData ammData perc mc fc rem slot ts isWithdraw s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t (rem.toNat * 8) := by
  by_cases active : rem > 0
  · have pos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp active
    have next : (rem - 1).toNat = rem.toNat - 1 := by
      apply u64_sub_toNat_noWrap
      change 1 ≤ rem.toNat
      omega
    unfold pvDepositPairsLoop at run
    simp only [active, ↓reduceDIte] at run
    svm_symexec run using [deposit_pair_step]
    have lower := hstack.1
    have upper := hstack.2
    have tail := deposit_pairs_stack (s := s₁) (by
      rw [next]
      omega) (by omega) run
    refine ⟨?_, ?_⟩
    · exact hframe.trans_same tail.1
    · have lo := tail.2.1
      have hi' := tail.2.2
      rw [next] at lo
      constructor
      · omega
      · omega
  · unfold pvDepositPairsLoop at run
    simp only [active, ↓reduceDIte, pure_ok_iff] at run
    rcases run with ⟨_, rfl⟩
    exact ⟨.refl _ _, .refl _ _⟩
termination_by rem.toNat
decreasing_by omega

theorem deposit_initialize_frame {a : DepositAccounts} {priced initialized : SvmState}
    (poolSpan : SpanValid a.vault.dataPtr PvOff.size)
    (receiptSpan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (separate : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (poolKey : SpanValid a.vault.keyPtr 32)
    (_ownerKey : SpanValid a.depositor.keyPtr 32)
    (poolKeySeparate : spansDisjoint a.receipt.dataPtr PvRecOff.size a.vault.keyPtr 32)
    (ownerKeySeparate : spansDisjoint a.receipt.dataPtr PvRecOff.size a.depositor.keyPtr 32)
    (run : (if priced.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then do
          SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
          CPI.zeroWords a.receipt.dataPtr 0 (PvRecOff.size >>> 3)
          storeU32 a.receipt.dataPtr PvRecOff.magic MAGIC_PVREC
          pubkeyCopy (a.receipt.dataPtr + PvRecOff.vault) a.vault.keyPtr
          pubkeyCopy (a.receipt.dataPtr + PvRecOff.owner) a.depositor.keyPtr
        else do
          SolanaM.require (priced.readU32 (a.receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC)
            PErr.invalidMagic
          SolanaM.require (← pubkeyEq (a.receipt.dataPtr + PvRecOff.vault) a.vault.keyPtr) VErr.vaultMismatch
          SolanaM.require (← pubkeyEq (a.receipt.dataPtr + PvRecOff.owner) a.depositor.keyPtr) PErr.ownerMismatch)
          priced = .ok () initialized) :
    MemStackOr priced initialized (inSpan a.receipt.dataPtr PvRecOff.size) ∧
      initialized.stackSp = priced.stackSp ∧
      initialized.readU64 (a.receipt.dataPtr + PvRecOff.shares) =
        (if priced.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then 0
          else priced.readU64 (a.receipt.dataPtr + PvRecOff.shares)) ∧
      initialized.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
        (if priced.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then 0
          else priced.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)) ∧
      initialized.readU32 (a.receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC ∧
      readPubkey initialized (a.receipt.dataPtr + PvRecOff.vault) = accKey priced a.vault ∧
      initialized.cpiHandler = priced.cpiHandler := by
  split at run
  · rename_i fresh
    svm_symexec run
    have zero := zeroWords_span receiptSpan (by decide) (by assumption)
    have zeroHandler := zeroWords_cpiPres a.receipt.dataPtr 0 (PvRecOff.size >>> 3)
      priced () _ (by assumption)
    have sharesZero := readU64_zero_of_span receiptSpan (off := PvRecOff.shares) (by decide) zero.1
    have pendingZero := readU64_zero_of_span receiptSpan
      (off := PvRecOff.pendingWithdrawShares) (by decide) zero.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · svm_pres_close
    · svm_pres_close
    · simp only [fresh, ite_true]
      rw [← sharesZero]
      svm_pres_close
    · simp only [fresh, ite_true]
      rw [← pendingZero]
      svm_pres_close
    · svm_pres_close
    · svm_pres_close
    · refine Eq.trans ?_ zeroHandler
      svm_pres_close
  · rename_i old
    svm_symexec run
    subst initialized
    exact ⟨MemStackOr.refl _ _, rfl, by simp [old],
      by simp [old], hreq, hreq_1, rfl⟩

private theorem deposit_skip_pure (cur rem : UInt64) : PureM (pvSkipAccounts cur rem) := by
  intro s r t run
  unfold pvSkipAccounts at run
  split at run
  · rename_i active
    obtain ⟨next, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have same := SvmPeel.PureOp.pureM s next u head
    subst u
    exact deposit_skip_pure next (rem - 1) s r t tail
  · exact ((pure_ok_iff ..).mp run).2
termination_by rem.toNat
decreasing_by
  have pos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp (by assumption : rem > 0)
  rw [u64_sub_toNat_noWrap (by
    change 1 ≤ rem.toNat
    omega)]
  change rem.toNat - 1 < rem.toNat
  omega

/-- The open-vault spot gate frames all account bytes, for the serialized account-count bound. -/
theorem deposit_spot_stack {vData mCtx : Ptr} {pfl perc : AccountView} {s t : SvmState} {isWithdraw : Bool}
    (room : 2080 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (count : (s.readU64 (mCtx + 16)).toNat ≤ 255)
    (run : pvCheckDepositSpotAligned vData pfl perc mCtx isWithdraw s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 2080 := by
  haveI : ∀ cur rem, SvmPeel.PureOp (pvSkipAccounts cur rem) :=
    fun cur rem => ⟨deposit_skip_pure cur rem⟩
  unfold pvCheckDepositSpotAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, OracleAdapter.getClockSlotAndTs]
  · have lower := hstack.1
    have upper := hstack.2
    have effect := deposit_pairs_stack (s := s₂) (rem := s.readU64 (mCtx + 16))
      (by omega) (by omega) run
    refine ⟨?_, ?_⟩
    · have pairFrame := effect.1
      svm_pres_close
    · have lo := effect.2.1
      have hi' := effect.2.2
      constructor
      · omega
      · omega
  · subst t
    exact ⟨.refl _ _, .refl _ _⟩

/-- Atomic rollback preserves the complete ledger and exact aggregate pending shares. -/
theorem vault_compiled_deposit_reverted_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 2)
    (handler : handleDepositVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      vaultTotalPendingShares
        (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) vault =
        vaultTotalPendingShares c vault := by
  rw [vault_compiled_deposit_revert bounds nonempty opcode handler]
  exact ⟨inv, rfl⟩

/-- Exact pending sums and the two ledger equations force the stored aggregate to stay unchanged. -/
theorem deposit_total_pending_exact {progId vault : Pubkey} {c post : Chain}
    {keys keys' : List Pubkey} {dead dead' : Nat}
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (after : VaultShareLedgerInv progId vault keys' dead' post)
    (pendingSum : vaultPendingSum post keys' = vaultPendingSum c keys) :
    vaultTotalPendingShares post vault = vaultTotalPendingShares c vault := by
  rw [after.totalPendingShares_eq, pendingSum, inv.totalPendingShares_eq]

private structure DepositLayout (a : DepositAccounts) : Prop where
  poolSpan : SpanValid a.vault.dataPtr PvOff.size
  receiptSpan : SpanValid a.receipt.dataPtr PvRecOff.size
  separate : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size
  poolKey : SpanValid a.vault.keyPtr 32
  ownerKey : SpanValid a.depositor.keyPtr 32
  poolKeySeparate : spansDisjoint a.receipt.dataPtr PvRecOff.size a.vault.keyPtr 32
  ownerKeySeparate : spansDisjoint a.receipt.dataPtr PvRecOff.size a.depositor.keyPtr 32

private structure DepositSlots {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (a : DepositAccounts) : Prop where
  nd : ∀ i, b.nonDup i = true
  pool : a.vault = b.slotPtr 0
  receipt : a.receipt = b.slotPtr 1
  owner : a.depositor = b.slotPtr 2
  token : a.depositorTok = b.slotPtr 3
  dex : a.dex = b.slotPtr 4
  pfl : a.vaultPfl = b.slotPtr 5
  mint : a.mint = b.slotPtr 6
  vault : a.dexVault = b.slotPtr 7
  tokProg : a.tokProg = b.slotPtr 8
  core : a.percProg = b.slotPtr 9
  program : a.progId = b.progIdPtr

theorem deposit_bundle_layout {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (nd : ∀ i, b.nonDup i = true)
    {a : DepositAccounts} (pool : a.vault = b.slotPtr 0) (rec : a.receipt = b.slotPtr 1)
    (owner : a.depositor = b.slotPtr 2)
    (poolSize : PvOff.size.toNat ≤ (b.acct 0).data.size)
    (recSize : PvRecOff.size.toNat ≤ (b.acct 1).data.size) : DepositLayout a := by
  have p := FrameAuto.slot_data_span (b := b) (i := 0) (w := PvOff.size) (nd 0)
    (Nat.le_trans poolSize (Nat.le_add_right _ _))
  have r := FrameAuto.slot_data_span (b := b) (i := 1) (w := PvRecOff.size) (nd 1)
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

theorem deposit_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : DepositAccounts} (bounds : AgaveTxBounds c metas signers ix)
    (admission : DepositAdmission a ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi)) :
    ∃ b : TxSlotBundle c metas signers ix progId 10, DepositSlots b a := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  have parsedEq := (SvmStep.ok.inj (valid.parseIxOnly_valid.symm.trans admission.parsed)).1
  have countEq := congrArg Prod.fst parsedEq
  dsimp only at countEq
  have count : 10 ≤ metas.length := by
    have lower := admission.count
    rw [← countEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at lower
    simpa only [txAccSpecs_length] using lower
  let b : TxSlotBundle c metas signers ix progId 10 := mkCanonBundle bounds count
  have e0 : a.vault = b.slotPtr 0 := (congrArg (fun r => r.2.1) parsedEq).symm
  have ep : a.progId = b.progIdPtr := (congrArg (fun r => r.2.2.2) parsedEq).symm
  obtain ⟨_, _, c0, c1, c2, c3, c4, c5, c6, c7, c8, canonical, _⟩ := admission
  have e1 : a.receipt = b.slotPtr 1 := by
    rw [e0] at c0
    have step := b.nextCursor_at_cpi hCpi (i := 0) (by omega)
    exact (SvmStep.ok.inj (step.symm.trans c0)).1.symm
  have e2 : a.depositor = b.slotPtr 2 := by
    rw [e1] at c1
    have step := b.nextCursor_at_cpi hCpi (i := 1) (by omega)
    exact (SvmStep.ok.inj (step.symm.trans c1)).1.symm
  have e3 : a.depositorTok = b.slotPtr 3 := by
    rw [e2] at c2
    have step := b.nextCursor_at_cpi hCpi (i := 2) (by omega)
    exact (SvmStep.ok.inj (step.symm.trans c2)).1.symm
  have e4 : a.dex = b.slotPtr 4 := by
    rw [e3] at c3
    have step := b.nextCursor_at_cpi hCpi (i := 3) (by omega)
    exact (SvmStep.ok.inj (step.symm.trans c3)).1.symm
  have e5 : a.vaultPfl = b.slotPtr 5 := by
    rw [e4] at c4
    have step := b.nextCursor_at_cpi hCpi (i := 4) (by omega)
    exact (SvmStep.ok.inj (step.symm.trans c4)).1.symm
  have e6 : a.mint = b.slotPtr 6 := by
    rw [e5] at c5
    have step := b.nextCursor_at_cpi hCpi (i := 5) (by omega)
    exact (SvmStep.ok.inj (step.symm.trans c5)).1.symm
  have e7 : a.dexVault = b.slotPtr 7 := by
    rw [e6] at c6
    have step := b.nextCursor_at_cpi hCpi (i := 6) (by omega)
    exact (SvmStep.ok.inj (step.symm.trans c6)).1.symm
  have e8 : a.tokProg = b.slotPtr 8 := by
    rw [e7] at c7
    have step := b.nextCursor_at_cpi hCpi (i := 7) (by omega)
    exact (SvmStep.ok.inj (step.symm.trans c7)).1.symm
  have e9 : a.percProg = b.slotPtr 9 := by
    rw [e8] at c8
    have step := b.nextCursor_at_cpi hCpi (i := 8) (by omega)
    exact (SvmStep.ok.inj (step.symm.trans c8)).1.symm
  refine ⟨b, ?_, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, ep⟩
  intro i
  have member : b.slotPtr i.val ∈ [a.vault, a.receipt, a.depositor, a.depositorTok, a.dex,
      a.vaultPfl, a.mint, a.dexVault, a.tokProg, a.percProg] := by
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 := by omega
    rcases cases with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    all_goals simp only [eq, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
  have marker := (canonical _ member)
  have nd := nonDup_of_marker_on_validInput valid (by
    rw [txAccSpecs_length]
    exact Nat.lt_of_lt_of_le i.isLt count) marker
  simpa only [b, mkCanonBundle, Bool.not_eq_true'] using nd

theorem deposit_pre_slots_avoid {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10)
    (poolCanonical : b.nonDup 0 = true) (receiptCanonical : b.nonDup 1 = true)
    (poolSize : PvOff.size.toNat ≤ (b.acct 0).data.size)
    (receiptSize : PvRecOff.size.toNat ≤ (b.acct 1).data.size) :
    AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.key 0 ∨ k = b.key 1)
      (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨
        inSpan (b.dataPtr 1) PvRecOff.size x) := by
  have avoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.key 0 ∨ k = b.key 1)
      (b.inDirtyDataSlots [0, 1]) := by
    apply AgaveAuto.SlotsAvoid.of_dirtyDataSlots
    intro i member
    have cases : i = 0 ∨ i = 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      exact member.elim (fun eq => Or.inl (Fin.ext eq)) (fun eq => Or.inr (Fin.ext eq))
    rcases cases with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  apply avoid.mono
  intro x hit
  rcases hit with pool | receipt
  · refine ⟨0, by simp, poolCanonical, ?_⟩
    exact ⟨pool.1, Nat.lt_of_lt_of_le pool.2 (Nat.add_le_add_left
      (Nat.le_trans poolSize (Nat.le_add_right _ _)) _)⟩
  · refine ⟨1, by simp, receiptCanonical, ?_⟩
    exact ⟨receipt.1, Nat.lt_of_lt_of_le receipt.2 (Nat.add_le_add_left
      (Nat.le_trans receiptSize (Nat.le_add_right _ _)) _)⟩

/-- Committing the pre-CPI writes frames every other account, including unparsed suffix accounts. -/
theorem deposit_pre_commit_frame {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {b : TxSlotBundle c metas signers ix progId 10} {initial written : SvmState}
    (poolCanonical : b.nonDup 0 = true) (receiptCanonical : b.nonDup 1 = true)
    (poolSize : PvOff.size.toNat ≤ (b.acct 0).data.size)
    (receiptSize : PvRecOff.size.toNat ≤ (b.acct 1).data.size)
    (pre : initial.mem = (serializeTx c metas signers ix progId).mem)
    (frame : MemStackOr initial written (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨
      inSpan (b.dataPtr 1) PvRecOff.size x)) :
    AgaveAuto.AccountFrame c (commitTx c metas signers written)
      (fun k => k = b.key 0 ∨ k = b.key 1) := by
  exact AgaveAuto.accountFrame_of_avoid b.hB pre frame
    (deposit_pre_slots_avoid b poolCanonical receiptCanonical poolSize receiptSize)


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

private theorem deposit_receipt_frame {progId pool k : Pubkey} {c post : Chain}
    (present : ∀ a, c.accts k = some a →
      ∃ b, post.accts k = some b ∧ b.owner = a.owner ∧ b.data = a.data)
    (absent : c.accts k = none → ∀ b, post.accts k = some b → b.data.size = 0) :
    VaultRecBound progId pool post k ↔ VaultRecBound progId pool c k := by
  constructor
  · rintro ⟨b, hb, bo, bs, bm, bv⟩
    cases old : c.accts k with
    | none =>
      have zero := absent old b hb
      change b.data.size = 152 at bs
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
          ¬ VaultRecBound progId pool (commitTx c metas signers t) (b.key j))) :
    (∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
      (VaultRecBound progId pool (commitTx c metas signers t) k ↔ VaultRecBound progId pool c k)) ∧
    (∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some a → a.owner = progId →
      ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
  have perKey (k : Pubkey) (notPool : k ≠ b.key 0) (notRec : k ≠ b.key 1) :
      (VaultRecBound progId pool (commitTx c metas signers t) k ↔ VaultRecBound progId pool c k) ∧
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
        · have noOld : ¬ VaultRecBound progId pool c (b.key j) := by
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


theorem deposit_cpi_commit_zero {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    (nd : b.nonDup j = true)
    (header : AccMemUnchanged b.sPre s (b.slotPtr j.val) 88)
    (env : CpiAgaveStrict progId s.cpiHandler)
    (run : CpiStep call 0 s t)
    (reject : defaultCpiHandler s.mem (call.inv s) = (1, s.mem))
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val)
    (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (foreign : (b.acct j).owner ≠ progId)
    {a : ChainAcct} (lookup : (commitTx c metas signers t).accts (b.key j) = some a)
    (owner : a.owner = progId) : byteArrayReadU32 a.data 0 = 0 := by
  by_cases wr : metaIsWritable metas (b.key j) = true
  · have committed := commitTx_writable_at_slot c metas signers t wr
      (Nat.lt_of_lt_of_le j.isLt b.hLen) rfl (b.hNonDup j nd)
    rw [committed] at lookup
    cases lookup
    have hdr := b.slot_hdr_info_of_unchanged nd header
    have slot := b.slot_info nd
    have dataNat : info.dataLen.toNat = (b.acct j).data.size := by
      rw [dataLen, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by
        have := slot.2.1
        omega)
    have op : info.ownerPtr.toNat = (b.slotPtr j.val).toNat + 40 := by
      rw [ownerPtr]
      exact u64_add_toNat_noWrap (by
        have := slot.2.1
        change _ + 40 < 2 ^ 64
        omega)
    have lp : (info.lamportsPtr + 8).toNat = (b.slotPtr j.val).toNat + 80 := by
      rw [lamportsPtr, u64_add_assoc]
      exact u64_add_toNat_noWrap (by
        have := slot.2.1
        change _ + 80 < 2 ^ 64
        omega)
    have dp : info.dataPtr.toNat = (b.slotPtr j.val).toNat + 88 := by
      rw [dataPtr]
      exact dataPtr_toNat_of_lt (by
        have := slot.2.1
        omega)
    have before : readPubkey s info.ownerPtr ≠ progId := by
      rw [ownerPtr]
      change accOwner s (b.slotPtr j.val) ≠ progId
      rw [hdr.2.1]
      exact foreign
    have after : readPubkey t info.ownerPtr = progId := by
      rw [ownerPtr]
      exact owner
    have zero := vault_external_cpi_assigned_zero env (CpiInvokeAuto.signedCall_of_run run)
      reject member writable owned (by
        rw [op]
        have := slot.2.1
        omega)
      (by
        rw [lp]
        have := slot.2.1
        omega)
      (by
        rw [dp, dataNat]
        exact slot.2.1) before after
    simpa only [readChainAcctFromSlot, dataPtr, lamportsPtr, u64_add_assoc,
      show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl,
      TxSlotBundle.dataPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs] using zero
  · have readOnly := commitTx_readOnly_eq c metas signers t (Bool.eq_false_iff.mpr wr)
    rw [readOnly] at lookup
    have oldForeign : (c.acctOrEmpty (b.key j)).owner ≠ progId := foreign
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup] at oldForeign
    exact (oldForeign owner).elim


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
    ¬ VaultRecBound progId pool (commitTx c metas signers t) (b.key j))

private theorem deposit_cpi_commit_frame {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (env : CpiAgaveStrict progId u.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call u t)
    (length : (call.inv u).dataLen = 9)
    (opcode : u.mem (call.inv u).dataPtr = IxOp.depositCollateral) :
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
      ¬ VaultRecBound progId pool (commitTx c metas signers t) (b.key j)) := by
  have foreign : accKey s program ≠ progId := by
    have noSelf := env.noSelf u.mem (call.inv u) (CpiInvokeAuto.proposal call u) ok.success
    have key := wire.programKey_window programWindow hi
    change readPubkey { mem := u.mem } (call.inv u).progKeyPtr = accKey s program at key
    change readPubkey { mem := u.mem } (call.inv u).progKeyPtr ≠ progId at noSelf
    rwa [key] at noSelf
  constructor
  · intro j writable owned
    apply deposit_noncallee_readback b j wire frame hi writable headers mapped programWindow
      (by rw [(b.slot_hdr_info_of_unchanged writable.1 (headers j writable.1)).2.1, owned]
          exact Ne.symm foreign) direct
  · intro j info nd member writable owned ownerPtr lamportsPtr dataPtr dataLen before
    have header : AccMemUnchanged b.sPre u (b.slotPtr j.val) 88 := by
      intro x hx
      have lower := (b.slot_info nd).1
      exact (headers j nd x hx).trans (wire.above x (Nat.le_trans hi (by
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        exact Nat.le_trans this (Nat.le_trans lower hx.1)))).symm
    rintro ⟨a, lookup, assigned, _, magic, _⟩
    have zero := deposit_cpi_commit_zero b j nd header env ok.run
      (vault_deposit_cpi_default_rejects length opcode) member writable owned
      ownerPtr lamportsPtr dataPtr dataLen before lookup assigned
    change byteArrayReadU32 a.data 0 = MAGIC_PVREC at magic
    rw [zero] at magic
    exact (by decide : (0 : UInt32) ≠ MAGIC_PVREC) magic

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
      ((b.acct j).owner ≠ progId ∧ ¬ VaultRecBound progId pool (commitTx c metas signers t) (b.key j)) := by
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


private theorem deposit_write32_linked (s : SvmState) (p : Ptr) (v : UInt32) :
    (s.writeU32 p v).linkedCalleeProgs = s.linkedCalleeProgs := rfl

private theorem deposit_write64_linked (s : SvmState) (p : Ptr) (v : UInt64) :
    (s.writeU64 p v).linkedCalleeProgs = s.linkedCalleeProgs := rfl

private def DepositCfg (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs

private theorem deposit_mul_config {a b d q : UInt64} {s t : SvmState}
    (run : Math.mulDiv64 a b d s = .ok q t) : DepositCfg s t := by
  rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ run with rfl | rfl
  all_goals exact ⟨rfl, rfl⟩

private theorem deposit_mul_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64 a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64 a b d s = .ok q u ∧ DepositCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨q, u, head, deposit_mul_config head, tail⟩

private theorem deposit_ceil_config {a b d q : UInt64} {s t : SvmState}
    (run : Math.mulDiv64Ceil a b d s = .ok q t) : DepositCfg s t := by
  unfold Math.mulDiv64Ceil at run
  svm_symexec +split run using [deposit_mul_step]
  all_goals simp_all only [DepositCfg, and_self]

private theorem deposit_ceil_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64Ceil a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64Ceil a b d s = .ok q u ∧ DepositCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨q, u, head, deposit_ceil_config head, tail⟩

private theorem deposit_margin_config {eff oi raw mark bps floor q : UInt64} {s t : SvmState}
    (run : pvComputeMarginWithAdlFloor eff oi raw mark bps floor s = .ok q t) : DepositCfg s t := by
  unfold pvComputeMarginWithAdlFloor at run
  svm_symexec +split run using [deposit_ceil_step]
  all_goals simp_all only [DepositCfg, and_self]

private theorem deposit_margin_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {eff oi raw mark bps floor : UInt64} {s t : SvmState}
    (run : (pvComputeMarginWithAdlFloor eff oi raw mark bps floor >>= f) s = .ok r t) :
    ∃ q u, pvComputeMarginWithAdlFloor eff oi raw mark bps floor s = .ok q u ∧
      DepositCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨q, u, head, deposit_margin_config head, tail⟩

private theorem deposit_market_config {mkt lp perc slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (run : verifyLegMarketEntryKLoop mkt lp perc slot rem mode s = .ok () t) : DepositCfg s t := by
  unfold verifyLegMarketEntryKLoop at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, deposit_ceil_step, deposit_margin_step]
  all_goals
    first
    | exact deposit_market_config run
    | cases run
    | simp_all only [DepositCfg, and_self]
termination_by rem.toNat
decreasing_by
  have pos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp (by assumption : rem > 0)
  rw [u64_sub_toNat_noWrap (by
    change 1 ≤ rem.toNat
    omega)]
  change rem.toNat - 1 < rem.toNat
  omega

private theorem deposit_market_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {mkt lp perc slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (run : (verifyLegMarketEntryKLoop mkt lp perc slot rem mode >>= f) s = .ok r t) :
    ∃ u, verifyLegMarketEntryKLoop mkt lp perc slot rem mode s = .ok () u ∧
      DepositCfg s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨u, head, deposit_market_config head, tail⟩

private theorem deposit_scan_config {data ctx slot idx acc q : UInt64} {mode : UInt8} {s t : SvmState}
    (run : scanPvPflPosPnlLoop data ctx slot idx acc mode s = .ok q t) : DepositCfg s t := by
  unfold scanPvPflPosPnlLoop at run
  svm_symexec +split run using [deposit_market_step]
  all_goals
    first
    | subst t
      exact ⟨rfl, rfl⟩
    | have tail := deposit_scan_config run
      simp_all only [DepositCfg, and_self]
termination_by MAX_LEGS.toNat - idx.toNat
decreasing_by
  all_goals
    have less : idx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (by assumption : idx < MAX_LEGS)
    have next : (idx + 1).toNat = idx.toNat + 1 := by
      apply u64_add_toNat_noWrap
      change idx.toNat + 1 < 2 ^ 64
      change idx.toNat < 8 at less
      omega
    rw [next]
    omega

private theorem deposit_scan_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {data ctx slot idx acc : UInt64} {mode : UInt8} {s t : SvmState}
    (run : (scanPvPflPosPnlLoop data ctx slot idx acc mode >>= f) s = .ok r t) :
    ∃ q u, scanPvPflPosPnlLoop data ctx slot idx acc mode s = .ok q u ∧
      DepositCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨q, u, head, deposit_scan_config head, tail⟩

private theorem deposit_nav_config {data ctx slot : UInt64} {pfl perc : AccountView} {mode : UInt8}
    {s t : SvmState} {q : UInt64 × UInt64}
    (run : loadFreshPvNav data pfl perc ctx slot mode s = .ok q t) : DepositCfg s t := by
  unfold loadFreshPvNav at run
  svm_symexec run using [deposit_scan_step]
  assumption

private theorem deposit_pair_config {vData ammData : Ptr} {perc market feed : AccountView}
    {slot ts : UInt64} {s t : SvmState}
    (run : pvDepositPairAligned vData ammData perc market feed slot ts false s = .ok () t) : DepositCfg s t := by
  haveI : ∀ d mid i n, SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d mid i n) :=
    fun d mid i n => ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d mid i n⟩
  haveI : ∀ feed a b c ft p q m cs ct,
      SvmPeel.PureOp (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) :=
    fun feed a b c ft p q m cs ct => ⟨deposit_parse_feed_pure feed a b c ft p q m cs ct⟩
  unfold pvDepositPairAligned at run
  svm_symexec run using [PercolatorVault.requireNonDup, deposit_mul_step]
  assumption

private theorem deposit_pair_config_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {vData ammData : Ptr} {perc market feed : AccountView} {slot ts : UInt64} {s t : SvmState}
    (run : (pvDepositPairAligned vData ammData perc market feed slot ts false >>= f) s = .ok r t) :
    ∃ u, pvDepositPairAligned vData ammData perc market feed slot ts false s = .ok () u ∧
      DepositCfg s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨u, head, deposit_pair_config head, tail⟩

private theorem deposit_pairs_config {vData ammData : Ptr} {perc : AccountView}
    {mc fc rem slot ts : UInt64} {s t : SvmState}
    (run : pvDepositPairsLoop vData ammData perc mc fc rem slot ts false s = .ok () t) : DepositCfg s t := by
  unfold pvDepositPairsLoop at run
  svm_symexec +split run using [deposit_pair_config_step]
  · have tail := deposit_pairs_config run
    simp_all only [DepositCfg, and_self]
  · subst t
    exact ⟨rfl, rfl⟩
termination_by rem.toNat
decreasing_by
  have pos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp (by assumption : rem > 0)
  rw [u64_sub_toNat_noWrap (by
    change 1 ≤ rem.toNat
    omega)]
  change rem.toNat - 1 < rem.toNat
  omega

def depositInit (a : DepositAccounts) (magic : UInt32) : SolanaM Unit := do
  if magic == 0 then
    SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
    CPI.zeroWords a.receipt.dataPtr 0 (PvRecOff.size >>> 3)
    storeU32 a.receipt.dataPtr PvRecOff.magic MAGIC_PVREC
    pubkeyCopy (a.receipt.dataPtr + PvRecOff.vault) a.vault.keyPtr
    pubkeyCopy (a.receipt.dataPtr + PvRecOff.owner) a.depositor.keyPtr
  else
    SolanaM.require (magic == MAGIC_PVREC) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (a.receipt.dataPtr + PvRecOff.vault) a.vault.keyPtr) VErr.vaultMismatch
    SolanaM.require (← pubkeyEq (a.receipt.dataPtr + PvRecOff.owner) a.depositor.keyPtr) PErr.ownerMismatch

def depositPrefix (a : DepositAccounts) (amount : UInt64) : SolanaM (UInt64 × UInt64 × UInt64) := do
  let minOut ← OracleAmmMatcher.ammOptIxU64 a.ix 17 9
  let slot ← PercolatorVault.getClockSlot
  let count ← pvDepositMktCount a.vault.dataPtr a.vaultPfl a.n
  let start ← if count > 0 then AccountView.nextCursor a.percProg else pure 0
  let ctx ← stackAlloc 24
  storeU64 ctx 0 start
  storeU64 ctx 8 a.percProg.keyPtr
  storeU64 ctx 16 count
  let (capital, nav) ← loadFreshPvNav a.vault.dataPtr a.vaultPfl a.percProg ctx slot 1
  pvCheckDepositSpotAligned a.vault.dataPtr a.vaultPfl a.percProg ctx
  SolanaM.require (nav == capital) PErr.nonzeroState
  let cap ← loadU64 a.vault.dataPtr PvOff.depositCap
  let post ← checkedAdd64 nav amount
  if cap > 0 then SolanaM.require (post <= cap) VErr.capExceeded
  pure (minOut, slot, nav)

private def depositTable (a : DepositAccounts) : SolanaM Ptr := do
  let accs ← stackAlloc 56
  storeU64 accs 0 a.dex
  storeU64 accs 8 a.vaultPfl
  storeU64 accs 16 a.depositor
  storeU64 accs 24 a.depositorTok
  storeU64 accs 32 a.mint
  storeU64 accs 40 a.dexVault
  storeU64 accs 48 a.tokProg
  pure accs

private theorem deposit_bind_ite {α β : Type} (p : Prop) [Decidable p]
    (left right : SolanaM α) (f : α → SolanaM β) :
    ((if p then left else right) >>= f) = if p then left >>= f else right >>= f := by
  by_cases h : p
  · simp only [h, ite_true]
  · simp only [h, ite_false]

private theorem deposit_body_split {a : DepositAccounts} {amount : UInt64} {magic : UInt32}
    {s t : SvmState} (run : depositBody a amount magic s = .ok () t) :
    ∃ initialized preState priced written staged minOut slot nav minted total accs,
      depositInit a magic s = .ok () initialized ∧
      depositPrefix a amount initialized = .ok (minOut, slot, nav) preState ∧
      depositPricing a.vault.dataPtr amount (preState.readU64 (a.vault.dataPtr + PvOff.totalShares))
        nav preState = .ok (minted, total) priced ∧
      pvApplyDepositReceipt a.receipt.dataPtr a.vault.dataPtr (magic != 0) slot amount minted total
        priced = .ok () written ∧
      depositTable a written = .ok accs staged ∧
      cpiVaultTransfer7 a.percProg accs IxOp.depositCollateral amount 0 0 0 0 0 staged = .ok () t := by
  have grouped : (do
    depositInit a magic
    let (minOut, slot, nav) ← depositPrefix a amount
    let total ← loadU64 a.vault.dataPtr PvOff.totalShares
    let (minted, total') ← depositPricing a.vault.dataPtr amount total nav
    SolanaM.require (minted >= minOut) VErr.minSharesNotMet
    pvApplyDepositReceipt a.receipt.dataPtr a.vault.dataPtr (magic != 0) slot amount minted total'
    let accs ← depositTable a
    cpiVaultTransfer7 a.percProg accs IxOp.depositCollateral amount 0 0 0 0 0) s = .ok () t := by
    simpa only [depositBody, depositInit, depositPrefix, depositPricing, depositTable,
      bind_assoc, deposit_bind_ite, pure_bind] using run
  clear run
  have run := grouped
  obtain ⟨⟨⟩, initialized, init, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨minOut, slot, nav⟩, preState, pre, run⟩ := (bind_ok_iff ..).mp run
  dsimp only at run
  rw [Percolator.Verify.TypedVaultWithdrawCpi.bind_loadU64_eq] at run
  obtain ⟨⟨minted, total⟩, priced, price, run⟩ := (bind_ok_iff ..).mp run
  dsimp only at run
  svm_symexec run
  obtain ⟨⟨⟩, written, write, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨accs, staged, table, cpi⟩ := (bind_ok_iff ..).mp run
  exact ⟨initialized, preState, priced, written, staged, minOut, slot, nav, minted, total, accs,
    init, pre, price, write, table, cpi⟩

private theorem deposit_clock_config {p rc : UInt64} {s t : SvmState}
    (run : sysGetClock p s = .ok rc t) : DepositCfg s t := by
  unfold sysGetClock at run
  split at run
  · cases run
    exact ⟨rfl, rfl⟩
  · split at run
    · cases run
    · cases run
      exact ⟨rfl, rfl⟩

private theorem deposit_spot_config {vData ctx : Ptr} {pfl perc : AccountView} {s t : SvmState}
    (room : 40 ≤ s.stackSp.toNat)
    (run : pvCheckDepositSpotAligned vData pfl perc ctx false s = .ok () t) : DepositCfg s t := by
  haveI : ∀ cur rem, SvmPeel.PureOp (pvSkipAccounts cur rem) :=
    fun cur rem => ⟨deposit_skip_pure cur rem⟩
  unfold pvCheckDepositSpotAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, OracleAdapter.getClockSlotAndTs]
  all_goals try exact room
  · have tail := deposit_pairs_config run
    have clock := deposit_clock_config hclock
    simpa only [DepositCfg, hs₁, SymExec.withStackSp] using
      And.intro (tail.1.trans clock.1) (tail.2.trans clock.2)
  · subst t
    exact ⟨rfl, rfl⟩

private theorem deposit_nav_full_step {β : Type} {f : (UInt64 × UInt64) → SolanaM β} {r : β}
    {data ctx slot : UInt64} {pfl perc : AccountView} {s t : SvmState}
    (room : 192 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ctxEq : ctx = s.stackSp)
    (run : (loadFreshPvNav data pfl perc ctx slot 1 >>= f) s = .ok r t) :
    ∃ q u, loadFreshPvNav data pfl perc ctx slot 1 s = .ok q u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 192 ∧
      DepositCfg s u ∧ u.readU64 (ctx + 16) = s.readU64 (ctx + 16) ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have effect := vault_nav_stack room hi head
  refine ⟨q, u, head, effect.1, effect.2, deposit_nav_config head, ?_, tail⟩
  apply effect.1.readU64_preserved
  · rw [ctxEq, u64_add_toNat_noWrap (by
      change s.stackSp.toNat + 16 < 2 ^ 64
      have limit : STACK_MEM_HI.toNat + 24 < 2 ^ 64 := by decide
      omega)]
    omega
  · rw [ctxEq, u64_add_toNat_noWrap (by
      change s.stackSp.toNat + 16 < 2 ^ 64
      have limit : STACK_MEM_HI.toNat + 24 < 2 ^ 64 := by decide
      omega)]
    change s.stackSp.toNat + 16 + 8 ≤ 2 ^ 64
    have limit : STACK_MEM_HI.toNat + 24 < 2 ^ 64 := by decide
    omega
  · intro _ _ hit
    exact hit

private theorem deposit_spot_full_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {data ctx : UInt64} {pfl perc : AccountView} {s t : SvmState}
    (room : 2080 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (count : (s.readU64 (ctx + 16)).toNat ≤ 255)
    (run : (pvCheckDepositSpotAligned data pfl perc ctx false >>= f) s = .ok r t) :
    ∃ u, pvCheckDepositSpotAligned data pfl perc ctx false s = .ok () u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 2080 ∧
      DepositCfg s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have effect := deposit_spot_stack room hi count head
  exact ⟨u, head, effect.1, effect.2, deposit_spot_config (by omega) head, tail⟩

theorem deposit_count_bound {data : Ptr} {pfl : AccountView} {n count : UInt64} {s t : SvmState}
    (bound : n.toNat ≤ 255) (enough : 10 ≤ n.toNat)
    (run : pvDepositMktCount data pfl n s = .ok count t) : count.toNat ≤ 255 := by
  unfold pvDepositMktCount at run
  svm_symexec +split run
  · subst count
    rw [u64_sub_toNat_noWrap (by
      change 10 ≤ n.toNat
      exact enough)]
    change n.toNat - 10 ≤ 255
    omega
  · subst count
    have lower := UInt64.le_iff_toNat_le.mp hreq_2.1
    rw [UInt64.toNat_shiftRight, u64_sub_toNat_noWrap (by
      change 11 ≤ n.toNat
      change 13 ≤ n.toNat at lower
      omega)]
    change (n.toNat - 11) / 2 ≤ 255
    omega

private theorem deposit_count_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {data : Ptr} {pfl : AccountView} {n : UInt64} {s t : SvmState}
    (bound : n.toNat ≤ 255) (enough : 10 ≤ n.toNat)
    (run : (pvDepositMktCount data pfl n >>= f) s = .ok r t) :
    ∃ count, count.toNat ≤ 255 ∧ f count s = .ok r t := by
  obtain ⟨count, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have pureOp : PureM (pvDepositMktCount data pfl n) := by
    unfold pvDepositMktCount
    exact SvmPeel.PureOp.pureM
  have pure : u = s := pureOp s count u head
  exact ⟨count, deposit_count_bound bound enough head, pure ▸ tail⟩

private theorem deposit_prefix_spec {a : DepositAccounts} {amount minOut slot nav : UInt64}
    {s t : SvmState} (room : MathSpecs.StackRoom s 2400)
    (bound : a.n.toNat ≤ 255) (enough : 10 ≤ a.n.toNat)
    (run : depositPrefix a amount s = .ok (minOut, slot, nav) t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 2400 ∧ DepositCfg s t := by
  obtain ⟨lo, hi⟩ := room
  unfold depositPrefix at run
  obtain ⟨optional, u, head, run⟩ := (bind_ok_iff ..).mp run
  have pureOp : PureM (OracleAmmMatcher.ammOptIxU64 a.ix 17 9) := by
    unfold OracleAmmMatcher.ammOptIxU64
    exact SvmPeel.PureOp.pureM
  have same := pureOp s optional u head
  subst u
  unfold PercolatorVault.getClockSlot at run
  svm_symexec +split run using [deposit_count_step, deposit_nav_full_step, deposit_spot_full_step]
  all_goals try first | assumption | rfl | omega
  all_goals try (solve | simp_all only [writeU64_stackSp, SymExec.withStackSp])
  all_goals try (solve |
    rw [hloadFreshPvNav_2, show s₆.readU64 (ctx + 16) = count from by svm_pres_close]
    exact hpvDepositMktCount)
  all_goals
    refine ⟨by svm_pres_close, ?_, ?_⟩
    · exact PeelFrameAuto.StackStep.mono hstack (by decide)
    · have clock := deposit_clock_config hclock
      have startCfg : DepositCfg s s₆ := by
        simpa only [DepositCfg, hs₆, hs₅, hs₄, hs₃, hs₁, SymExec.withStackSp,
          writeU64_cpiHandler, deposit_write64_linked] using clock
      exact ⟨hpvCheckDepositSpotAligned_1.1.trans (hloadFreshPvNav_1.1.trans startCfg.1),
        hpvCheckDepositSpotAligned_1.2.trans (hloadFreshPvNav_1.2.trans startCfg.2)⟩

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

private theorem deposit_copy_config {dst src : Ptr} {s t : SvmState}
    (run : pubkeyCopy dst src s = .ok () t) : DepositCfg s t := by
  cases run
  exact ⟨rfl, rfl⟩

private theorem deposit_init_config {a : DepositAccounts} {magic : UInt32} {s t : SvmState}
    (run : depositInit a magic s = .ok () t) : DepositCfg s t := by
  unfold depositInit at run
  split at run
  · svm_symexec run
    have zero := deposit_zero_linked _ _ _ (by assumption)
    have handler := zeroWords_cpiPres a.receipt.dataPtr 0 (PvRecOff.size >>> 3) s () _ (by assumption)
    have one := deposit_copy_config hcopy
    have two := deposit_copy_config hcopy_1
    simp_all only [DepositCfg, writeU32_cpiHandler, deposit_write32_linked, and_self]
  · svm_symexec run
    subst t
    exact ⟨rfl, rfl⟩

private theorem deposit_init_old {a : DepositAccounts} {s t : SvmState}
    (run : depositInit a (s.readU32 (a.receipt.dataPtr + PvRecOff.magic)) s = .ok () t) :
    s.readU32 (a.receipt.dataPtr + PvRecOff.magic) = 0 ∨
      (s.readU32 (a.receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC ∧
        readPubkey s (a.receipt.dataPtr + PvRecOff.vault) = accKey s a.vault) := by
  unfold depositInit at run
  split at run
  · rename_i fresh
    exact Or.inl (by simpa only [beq_iff_eq] using fresh)
  · svm_symexec run
    exact Or.inr ⟨hreq, hreq_1⟩

private theorem deposit_price_config {data : Ptr} {amount total nav minted next : UInt64} {s t : SvmState}
    (run : depositPricing data amount total nav s = .ok (minted, next) t) : DepositCfg s t := by
  unfold depositPricing at run
  svm_symexec +split run using [deposit_mul_step]
  all_goals simp_all only [DepositCfg, and_self]

private theorem deposit_apply_meta {rData vData : Ptr} {existing : Bool}
    {slot amount minted total : UInt64} {s t : SvmState}
    (run : pvApplyDepositReceipt rData vData existing slot amount minted total s = .ok () t) :
    t.stackSp = s.stackSp ∧ DepositCfg s t := by
  unfold pvApplyDepositReceipt at run
  svm_symexec +split run using [accruePvReceipt]
  all_goals simp_all only [DepositCfg, writeU64_stackSp, writeU64_cpiHandler, deposit_write64_linked, and_self]

private theorem deposit_table_spec {a : DepositAccounts} {accs : Ptr} {s t : SvmState}
    (room : MathSpecs.StackRoom s 56)
    (run : depositTable a s = .ok accs t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 56 ∧ DepositCfg s t ∧
      (t.readU64 (accs + 0) = a.dex ∧ t.readU64 (accs + 8) = a.vaultPfl ∧
        t.readU64 (accs + 16) = a.depositor ∧ t.readU64 (accs + 24) = a.depositorTok ∧
        t.readU64 (accs + 32) = a.mint ∧ t.readU64 (accs + 40) = a.dexVault ∧
        t.readU64 (accs + 48) = a.tokProg) := by
  obtain ⟨lo, hi⟩ := room
  unfold depositTable at run
  svm_symexec run
  subst accs
  refine ⟨by svm_pres_close, ?_, ?_, ?_⟩
  · exact hstack
  · simp_all only [SymExec.withStackSp, DepositCfg, writeU64_cpiHandler, deposit_write64_linked, and_self]
  · exact ⟨by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close,
      by svm_pres_close, by svm_pres_close, by svm_pres_close⟩

private structure DepositFields (a : DepositAccounts) (s t : SvmState) (minted total : UInt64) : Prop where
  frame : MemStackOr s t (fun x => inSpan a.vault.dataPtr PvOff.size x ∨
    inSpan a.receipt.dataPtr PvRecOff.size x)
  shares : (t.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat =
    (if s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then 0
      else (s.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat) + minted.toNat
  pending : t.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
    (if s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then 0
      else s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares))
  totalRead : t.readU64 (a.vault.dataPtr + PvOff.totalShares) = total
  pendingTotal : t.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
    s.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)
  magic : t.readU32 (a.receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC
  binding : readPubkey t (a.receipt.dataPtr + PvRecOff.vault) = accKey s a.vault
  vaultMagic : t.readU32 (a.vault.dataPtr + PvOff.magic) = s.readU32 (a.vault.dataPtr + PvOff.magic)

private theorem deposit_apply_magic {rData vData : Ptr} {existing : Bool}
    {slot amount minted total : UInt64} {s t : SvmState}
    (receiptSpan : SpanValid rData PvRecOff.size) (vaultSpan : SpanValid vData PvOff.size)
    (separate : spansDisjoint rData PvRecOff.size vData PvOff.size)
    (run : pvApplyDepositReceipt rData vData existing slot amount minted total s = .ok () t) :
    t.readU32 (vData + PvOff.magic) = s.readU32 (vData + PvOff.magic) := by
  unfold pvApplyDepositReceipt at run
  svm_symexec +split run using [accruePvReceipt]
  all_goals svm_pres_close

private theorem deposit_stack_steps {s initialized preState priced written staged : SvmState}
    (initSp : initialized.stackSp = s.stackSp) (preStep : MathSpecs.StackStep initialized preState 2400)
    (priceStep : MathSpecs.StackStep preState priced 8) (writeSp : written.stackSp = priced.stackSp)
    (tableStep : MathSpecs.StackStep written staged 56) : MathSpecs.StackStep s staged 2464 := by
  have first : MathSpecs.StackStep s preState 2400 := by
    simpa only [MathSpecs.StackStep, initSp] using preStep
  have second : MathSpecs.StackStep s priced 2408 := MathSpecs.StackStep.trans (k1 := 2400) (k2 := 8) first priceStep
  have third : MathSpecs.StackStep s written 2408 := by
    simpa only [MathSpecs.StackStep, writeSp] using second
  exact MathSpecs.StackStep.trans (k1 := 2408) (k2 := 56) third tableStep

private theorem deposit_pre_fields {a : DepositAccounts}
    {s initialized preState priced written staged : SvmState}
    {amount minOut slot nav minted total accs : UInt64}
    (layout : DepositLayout a) (room : MathSpecs.StackRoom s 4000)
    (bound : a.n.toNat ≤ 255) (enough : 10 ≤ a.n.toNat)
    (init : depositInit a (s.readU32 (a.receipt.dataPtr + PvRecOff.magic)) s = .ok () initialized)
    (pre : depositPrefix a amount initialized = .ok (minOut, slot, nav) preState)
    (price : depositPricing a.vault.dataPtr amount (preState.readU64 (a.vault.dataPtr + PvOff.totalShares))
      nav preState = .ok (minted, total) priced)
    (write : pvApplyDepositReceipt a.receipt.dataPtr a.vault.dataPtr
      (s.readU32 (a.receipt.dataPtr + PvRecOff.magic) != 0) slot amount minted total priced = .ok () written)
    (table : depositTable a written = .ok accs staged) :
    DepositFields a s staged minted total ∧ MathSpecs.StackStep s staged 2464 ∧ DepositCfg s staged ∧
      MathSpecs.StackRoom written 56 ∧
      ((s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat = 0 ∧
        DEAD_PV_SHARES.toNat < amount.toNat ∧ minted.toNat = amount.toNat - DEAD_PV_SHARES.toNat ∧
        total.toNat = nav.toNat + amount.toNat ∨
      0 < (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat ∧
        total.toNat = (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat + minted.toNat) := by
  have initSpec := deposit_initialize_frame layout.poolSpan layout.receiptSpan layout.separate layout.poolKey
    layout.ownerKey layout.poolKeySeparate layout.ownerKeySeparate init
  have initSp := initSpec.2.1
  have initHi : initialized.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [initSp]
    exact room.2
  have preSpec := deposit_prefix_spec (by
    constructor
    · rw [initSp]
      have := room.1
      omega
    · exact initHi) bound enough pre
  have priceRoom : MathSpecs.StackRoom preState 8 := by
    have lower := preSpec.2.1.1
    have := room.1
    rw [initSp] at lower
    exact ⟨by omega, Nat.le_trans preSpec.2.1.2 initHi⟩
  have priceSpec := deposit_pricing_spec priceRoom price
  have before := preSpec.1.trans_same priceSpec.2.1
  have clean {p n : Ptr} (span : SpanValid p n) : AccMemUnchanged initialized priced p n :=
    before.accMemUnchanged (Nat.le_trans initHi span.1) (fun _ _ hit => hit)
  have applySpec := deposit_apply_fields layout.receiptSpan layout.poolSpan
    (spansDisjoint_symm layout.separate) write
  have applyMeta := deposit_apply_meta write
  have writtenRoom : MathSpecs.StackRoom written 56 := by
    have lower := preSpec.2.1.1
    have := priceSpec.1.1
    have := room.1
    rw [initSp] at lower
    rw [MathSpecs.StackRoom, applyMeta.1]
    exact ⟨by omega, Nat.le_trans priceSpec.1.2 priceRoom.2⟩
  have tab := deposit_table_spec writtenRoom table
  have stagedClean {p n : Ptr} (span : SpanValid p n) : AccMemUnchanged written staged p n :=
    tab.1.accMemUnchanged (Nat.le_trans writtenRoom.2 span.1) (fun _ _ hit => hit)
  have poolClean := initSpec.1.accMemUnchanged layout.poolSpan
    (fun _ hit => not_inSpan_of_spansDisjoint (spansDisjoint_symm layout.separate) hit)
  have preClean : AccMemUnchanged initialized preState a.vault.dataPtr PvOff.size :=
    preSpec.1.accMemUnchanged (Nat.le_trans initHi layout.poolSpan.1)
    (fun _ _ hit => hit)
  have totalBefore := preClean.readU64 layout.poolSpan (off := PvOff.totalShares) (by decide)
  have totalInit := poolClean.readU64 layout.poolSpan (off := PvOff.totalShares) (by decide)
  have equation := priceSpec.2.2.2
  rw [← totalBefore, ← totalInit] at equation
  have equation' :
      ((s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat = 0 ∧
        DEAD_PV_SHARES.toNat < amount.toNat ∧ minted.toNat = amount.toNat - DEAD_PV_SHARES.toNat ∧
        total.toNat = nav.toNat + amount.toNat ∨
      0 < (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat ∧
        total.toNat = (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat + minted.toNat) := by
    exact equation.imp id (fun later => ⟨later.1, later.2.2.2⟩)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, writtenRoom, equation'⟩
  · have first : MemStackOr s priced (fun x => inSpan a.vault.dataPtr PvOff.size x ∨
        inSpan a.receipt.dataPtr PvRecOff.size x) :=
      (initSpec.1.weaken (fun _ => Or.inr)).then_stack (before.to_memStackOr initHi)
    exact (first.trans_same (applySpec.1.weaken (fun _ hit => hit.symm))).then_stack
      (tab.1.to_memStackOr writtenRoom.2)
  · rw [← (stagedClean layout.receiptSpan).readU64 layout.receiptSpan (off := PvRecOff.shares) (by decide)]
    rw [applySpec.2.1, ← (clean layout.receiptSpan).readU64 layout.receiptSpan
      (off := PvRecOff.shares) (by decide), initSpec.2.2.1]
    simp only [apply_ite, UInt64.toNat_zero]
  · rw [← (stagedClean layout.receiptSpan).readU64 layout.receiptSpan
      (off := PvRecOff.pendingWithdrawShares) (by decide)]
    rw [applySpec.2.2.2.1, ← (clean layout.receiptSpan).readU64 layout.receiptSpan
      (off := PvRecOff.pendingWithdrawShares) (by decide), initSpec.2.2.2.1]
  · exact ((stagedClean layout.poolSpan).readU64 layout.poolSpan
      (off := PvOff.totalShares) (by decide)).symm.trans applySpec.2.2.1
  · rw [← (stagedClean layout.poolSpan).readU64 layout.poolSpan
      (off := PvOff.totalPendingShares) (by decide), applySpec.2.2.2.2.1,
      ← (clean layout.poolSpan).readU64 layout.poolSpan (off := PvOff.totalPendingShares) (by decide),
      ← poolClean.readU64 layout.poolSpan (off := PvOff.totalPendingShares) (by decide)]
  · rw [← (stagedClean layout.receiptSpan).readU32 layout.receiptSpan (off := PvRecOff.magic) (by decide),
      applySpec.2.2.2.2.2.1, ← (clean layout.receiptSpan).readU32 layout.receiptSpan
      (off := PvRecOff.magic) (by decide), initSpec.2.2.2.2.1]
  · rw [← (stagedClean layout.receiptSpan).readPubkey layout.receiptSpan
      (off := PvRecOff.vault) (by decide), applySpec.2.2.2.2.2.2,
      ← (clean layout.receiptSpan).readPubkey layout.receiptSpan (off := PvRecOff.vault) (by decide),
      initSpec.2.2.2.2.2.1]
  · rw [← (stagedClean layout.poolSpan).readU32 layout.poolSpan (off := PvOff.magic) (by decide),
      deposit_apply_magic layout.receiptSpan layout.poolSpan (spansDisjoint_symm layout.separate) write,
      ← (clean layout.poolSpan).readU32 layout.poolSpan (off := PvOff.magic) (by decide),
      ← poolClean.readU32 layout.poolSpan (off := PvOff.magic) (by decide)]
  · exact deposit_stack_steps initSp preSpec.2.1 priceSpec.1 applyMeta.1 tab.2.1
  · have c0 := deposit_init_config init
    have c1 := preSpec.2.2
    have c2 := deposit_price_config price
    have c3 := applyMeta.2
    have c4 := tab.2.2.1
    exact ⟨c4.1.trans (c3.1.trans (c2.1.trans (c1.1.trans c0.1))),
      c4.2.trans (c3.2.trans (c2.2.trans (c1.2.trans c0.2)))⟩

/-- Bootstrap history records the NAV returned by the actual serialized deposit prefix. -/
def VaultDepositDeadWitness (progId vault : Pubkey) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler) (dead dead' : Nat) : Prop :=
  dead' = dead ∨ ∃ (a : DepositAccounts) (initialized preState : SvmState) (minOut slot nav : UInt64),
    let initial := serializeTxWithCpi c metas signers ix progId hCpi
    DepositAdmission a ACC_MEM_LO initial ∧
    depositInit a (initial.readU32 (a.receipt.dataPtr + PvRecOff.magic)) initial = .ok () initialized ∧
    depositPrefix a (initial.readU64 (a.ix.ptr + 1)) initialized = .ok (minOut, slot, nav) preState ∧
    accKey initial a.vault = vault ∧ vaultTotalShares c vault = 0 ∧ dead' = nav.toNat + DEAD_PV_SHARES.toNat

/-- The compiled successful handler commits the exact receipt and vault share equations. -/
private structure DepositBundleFacts {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (a : DepositAccounts) : Prop where
  nd : ∀ i, b.nonDup i = true
  pool : a.vault = b.slotPtr 0
  receipt : a.receipt = b.slotPtr 1
  owner : a.depositor = b.slotPtr 2
  token : a.depositorTok = b.slotPtr 3
  dex : a.dex = b.slotPtr 4
  pfl : a.vaultPfl = b.slotPtr 5
  mint : a.mint = b.slotPtr 6
  vault : a.dexVault = b.slotPtr 7
  tokProg : a.tokProg = b.slotPtr 8
  core : a.percProg = b.slotPtr 9
  program : a.progId = b.progIdPtr
  poolOwner : (b.acct 0).owner = progId
  recOwner : (b.acct 1).owner = progId
  poolSize : (b.acct 0).data.size = PvOff.size.toNat
  recSize : (b.acct 1).data.size = PvRecOff.size.toNat
  countBound : a.n.toNat ≤ 255
  wp : TxCommitFrame.WritableSlot b 0
  wr : TxCommitFrame.WritableSlot b 1

private theorem deposit_serial_header {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (i : Fin 10) {initial : SvmState}
    (nd : b.nonDup i = true) (mem : initial.mem = b.sPre.mem) :
    accKey initial (b.slotPtr i.val) = b.key i ∧ accOwner initial (b.slotPtr i.val) = (b.acct i).owner ∧
      initial.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size := by
  have header : AccMemUnchanged b.sPre initial (b.slotPtr i.val) 88 := fun x _ => congrFun mem.symm x
  have facts := b.slot_hdr_info_of_unchanged nd header
  exact ⟨facts.1, facts.2.1, facts.2.2.1⟩

private theorem deposit_size_nat {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (i : Fin 10) (nd : b.nonDup i = true) :
    (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size := by
  apply UInt64.toNat_ofNat_of_lt'
  change (b.acct i).data.size < 2 ^ 64
  have bound := (b.slot_info nd).2.1
  omega

private theorem deposit_slots_metadata {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {a : DepositAccounts} {initial : SvmState} (b : TxSlotBundle c metas signers ix progId 10)
    (slots : DepositSlots b a) (initialMem : initial.mem = b.sPre.mem)
    (admission : DepositAdmission a ACC_MEM_LO initial) (pid : readPubkey initial a.progId = progId) :
    (b.acct 0).owner = progId ∧ (b.acct 1).owner = progId ∧
      (b.acct 0).data.size = PvOff.size.toNat ∧ (b.acct 1).data.size = PvRecOff.size.toNat ∧
      TxCommitFrame.WritableSlot b 0 ∧ TxCommitFrame.WritableSlot b 1 := by
  have nd := slots.nd
  have epool := slots.pool
  have erec := slots.receipt
  have initialHeader (i : Fin 10) : AccMemUnchanged b.sPre initial (b.slotPtr i.val) 88 :=
    fun x _ => congrFun initialMem.symm x
  have hdr (i : Fin 10) := deposit_serial_header b i (nd i) initialMem
  have sizeNat (i : Fin 10) := deposit_size_nat b i (nd i)
  have wpFlag := admission.wp
  have wrFlag := admission.wr
  have poolOwned := admission.poolOwned
  have poolLength := admission.poolLength
  have recOwned := admission.recOwned
  have recLength := admission.recLength
  have poolOwner : (b.acct 0).owner = progId := by
    rw [epool] at poolOwned
    exact (hdr 0).2.1.symm.trans (poolOwned.trans pid)
  have recOwner : (b.acct 1).owner = progId := by
    rw [erec] at recOwned
    exact (hdr 1).2.1.symm.trans (recOwned.trans pid)
  have poolSize : (b.acct 0).data.size = PvOff.size.toNat := by
    have head : initial.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 0).data.size := (hdr 0).2.2
    rw [epool, head] at poolLength
    exact (sizeNat 0).symm.trans (congrArg UInt64.toNat poolLength)
  have recSize : (b.acct 1).data.size = PvRecOff.size.toNat := by
    have head : initial.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 1).data.size := (hdr 1).2.2
    rw [erec, head] at recLength
    exact (sizeNat 1).symm.trans (congrArg UInt64.toNat recLength)
  have writable (i : Fin 10) (flag : initial.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      TxCommitFrame.WritableSlot b i :=
    ⟨nd i, (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp (by
      change initial.mem _ ≠ 0 at flag
      simpa only [initialMem, TxSlotBundle.sPre] using flag)⟩
  exact ⟨poolOwner, recOwner, poolSize, recSize,
    writable 0 (epool ▸ wpFlag), writable 1 (erec ▸ wrFlag)⟩

private theorem deposit_serial_count {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : DepositAccounts} {initial : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (initialEq : serializeTxWithCpi c metas signers ix progId hCpi = initial)
    (parsed : Input.parseIxOnly ACC_MEM_LO initial = .ok (a.n, a.vault, a.ix, a.progId) initial) :
    a.n.toNat ≤ 255 := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  rw [← initialEq] at parsed
  have eq := congrArg Prod.fst (SvmStep.ok.inj (valid.parseIxOnly_valid.symm.trans parsed)).1
  dsimp only at eq
  rw [← eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64, txAccSpecs_length]
  exact bounds.1

private theorem deposit_serial_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : DepositAccounts} {initial : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (initialEq : serializeTxWithCpi c metas signers ix progId hCpi = initial)
    (admission : DepositAdmission a ACC_MEM_LO initial) :
    ∃ b : TxSlotBundle c metas signers ix progId 10, DepositBundleFacts b a := by
  have admissionTx := admission
  rw [← initialEq] at admissionTx
  obtain ⟨b, slots⟩ := deposit_bundle bounds admissionTx
  have initialMem : initial.mem = b.sPre.mem := by
    rw [← initialEq]
    rfl
  have pid : readPubkey initial a.progId = progId := by
    rw [slots.program, ← initialEq]
    change readPubkey b.sPre b.progIdPtr = progId
    exact serializeTx_progId_eq c metas signers ix progId bounds
  obtain ⟨poolOwner, recOwner, poolSize, recSize, wp, wr⟩ :=
    deposit_slots_metadata b slots initialMem admission pid
  exact ⟨b, slots.nd, slots.pool, slots.receipt, slots.owner, slots.token, slots.dex, slots.pfl,
    slots.mint, slots.vault, slots.tokProg, slots.core, slots.program,
    poolOwner, recOwner, poolSize, recSize, deposit_serial_count bounds initialEq admission.parsed, wp, wr⟩

theorem deposit_success_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (run : handleDepositVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' (commitTx c metas signers t) ∧
      (dead = 0 ∨ dead' = dead) ∧ vaultPendingSum (commitTx c metas signers t) keys' = vaultPendingSum c keys ∧
      VaultDepositDeadWitness progId vault c metas signers ix hCpi dead dead' := by
  generalize initialEq : serializeTxWithCpi c metas signers ix progId hCpi = initial at run
  have initialMem : initial.mem = (serializeTx c metas signers ix progId).mem := by
    rw [← initialEq]
    rfl
  have room : MathSpecs.StackRoom initial 4000 := by
    rw [← initialEq]
    exact ⟨by
      change 4000 ≤ STACK_MEM_HI.toNat
      decide, Nat.le_refl _⟩
  have initialEnv : CpiAgaveStrict progId initial.cpiHandler := by
    rw [← initialEq]
    exact env
  have initialLinked : initial.linkedCalleeProgs = [] := by
    rw [← initialEq]
    rfl
  obtain ⟨a, admission, body⟩ := deposit_handler_split run
  obtain ⟨b, bundle⟩ := deposit_serial_bundle bounds initialEq admission
  have nd := bundle.nd
  have epool := bundle.pool
  have erec := bundle.receipt
  have eowner := bundle.owner
  have etoken := bundle.token
  have edex := bundle.dex
  have epfl := bundle.pfl
  have emint := bundle.mint
  have evault := bundle.vault
  have etokProg := bundle.tokProg
  have ecore := bundle.core
  have poolOwner := bundle.poolOwner
  have recOwner := bundle.recOwner
  have poolSize := bundle.poolSize
  have recSize := bundle.recSize
  have poolFits := Nat.le_of_eq poolSize.symm
  have recFits := Nat.le_of_eq recSize.symm
  have countBound := bundle.countBound
  have enough := admission.count
  have poolMagic := admission.poolMagic
  have wp := bundle.wp
  have wr := bundle.wr
  have initialHeader (i : Fin 10) : AccMemUnchanged b.sPre initial (b.slotPtr i.val) 88 :=
    fun x _ => congrFun initialMem.symm x
  have hdr (i : Fin 10) := deposit_serial_header b i (nd i) initialMem
  have sizeNat (i : Fin 10) := deposit_size_nat b i (nd i)
  obtain ⟨initialized, preState, priced, written, staged, minOut, slot, nav, minted, total, accs,
    init, pre, price, write, tableRun, cpi⟩ := deposit_body_split body
  have layout := deposit_bundle_layout b nd epool erec eowner poolFits recFits
  obtain ⟨fields, step, cfg, tableRoom, equation⟩ := deposit_pre_fields layout room countBound enough
    init pre price write tableRun
  have epoolData : a.vault.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr epool
  have erecData : a.receipt.dataPtr = b.dataPtr 1 := congrArg AccountView.dataPtr erec
  have dirtyInitial : MemStackOr initial staged (b.inDirtyDataSlots [0, 1]) := by
    apply fields.frame.weaken
    intro x hit
    rw [epool, erec] at hit
    rcases hit with hit | hit
    · exact ⟨0, by simp, nd 0, hit.1, Nat.lt_of_lt_of_le hit.2
        (Nat.add_le_add_left (Nat.le_trans poolFits (Nat.le_add_right _ _)) _)⟩
    · exact ⟨1, by simp, nd 1, hit.1, Nat.lt_of_lt_of_le hit.2
        (Nat.add_le_add_left (Nat.le_trans recFits (Nat.le_add_right _ _)) _)⟩
  have headers (i : Fin 10) (_ : b.nonDup i = true) :
      AccMemUnchanged b.sPre staged (b.slotPtr i.val) 88 := by
    have dirty : MemStackOr b.sPre staged (b.inDirtyDataSlots [0, 1]) :=
      fun x out => (dirtyInitial x out).trans (congrFun initialMem x)
    exact b.hdr_unchanged_of_inDirtyDataSlots dirty (nd i)
  have mapped : ∀ v ∈ [a.dex, a.vaultPfl, a.depositor, a.depositorTok, a.mint, a.dexVault, a.tokProg],
      ∃ i : Fin 10, b.nonDup i = true ∧ v = b.slotPtr i.val := by
    intro v member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4, nd 4, edex⟩
    · exact ⟨5, nd 5, epfl⟩
    · exact ⟨2, nd 2, eowner⟩
    · exact ⟨3, nd 3, etoken⟩
    · exact ⟨6, nd 6, emint⟩
    · exact ⟨7, nd 7, evault⟩
    · exact ⟨8, nd 8, etokProg⟩
  have mems v (member : v ∈ [a.dex, a.vaultPfl, a.depositor, a.depositorTok, a.mint, a.dexVault, a.tokProg]) :
      inAccMem v 88 := by
    obtain ⟨i, canon, rfl⟩ := mapped v member
    exact (WireAuto.CpiBufAuto.inAccMem_slot canon).mono (by omega)
  have stagedRoom : MathSpecs.StackRoom staged 1209 := by
    have lower := step.1
    have enough := room.1
    exact ⟨by omega, Nat.le_trans step.2 room.2⟩
  have table := (deposit_table_spec tableRoom tableRun).2.2.2
  have nz : (1208 : UInt64) < staged.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
    have := stagedRoom.1
    change 1208 < staged.stackSp.toNat
    omega)
  obtain ⟨u, wire, signed, _, wireCfg, op, frame⟩ := deposit_cpi_decode
    (stagedRoom.mono (by decide)) nz mems table cpi
  let entries := Percolator.Verify.TypedVaultWithdrawCpi.vtEntries
    a.dex a.vaultPfl a.depositor a.depositorTok a.mint a.dexVault a.tokProg
  let L : CpiBufLayout := ⟨staged.stackSp - 1208, staged.stackSp - 1208 + 40,
    staged.stackSp - 1208 + 280, entries,
    [a.dex, a.vaultPfl, a.depositor, a.depositorTok, a.mint, a.dexVault, a.tokProg], 0, 0⟩
  have direct : cpiModeOf u (L.call.inv u) = .direct := by
    simp only [cpiModeOf, wireCfg.2.2, cfg.2, initialLinked, List.contains_nil, Bool.false_eq_true, ite_false]
  have programWindow : AccWindow a.percProg := by
    rw [ecore]
    exact AccWindow.of_inAccMem ((WireAuto.CpiBufAuto.inAccMem_slot (nd 9)).mono (by
      change 88 ≤ 88 + (b.acct 9).data.size + ABI.maxPermittedDataIncrease.toNat
      omega))
  have facts := deposit_cpi_commit_frame (pool := vault) b wire frame stagedRoom.2 headers mapped
    programWindow direct (wire.handler ▸ cfg.1 ▸ initialEnv) signed wire.dataLen op
  have preFrame := deposit_pre_commit_frame (nd 0) (nd 1) poolFits recFits initialMem
    (show MemStackOr initial staged (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨
      inSpan (b.dataPtr 1) PvRecOff.size x) from by
        simpa only [epool, erec, TxSlotBundle.dataPtr] using fields.frame)
  have cpiFrame := wire.frameSlots signed b stagedRoom.2 (dirty := List.range 10) (by
    intro v member _ _
    obtain ⟨i, canon, eq⟩ := mapped v member
    exact ⟨i, List.mem_range.mpr i.isLt, canon, eq, by
      rw [eq]
      exact (b.slot_hdr_info_of_unchanged canon (headers i canon)).2.2.1⟩)
  have outside : AgaveAuto.AccountFrame c (commitTx c metas signers t)
      (fun key => ∃ i : Fin 10, key = b.key i) := by
    apply AgaveAuto.accountFrame_of_avoid bounds (pid := progId) (s := initial) initialMem
      (fields.frame.trans cpiFrame)
    apply AgaveAuto.SlotsAvoid.union
    · have avoid := deposit_pre_slots_avoid b (nd 0) (nd 1) poolFits recFits
      intro j hj canon clean x hit dirty
      apply avoid j hj canon (fun eq => clean (eq.elim (fun eq => ⟨0, eq⟩) (fun eq => ⟨1, eq⟩))) x hit
      simpa only [epool, erec, TxSlotBundle.dataPtr] using dirty
    · exact AgaveAuto.SlotsAvoid.of_dirtySlots (fun i _ => ⟨i, rfl⟩)
  obtain ⟨identity, owned⟩ := deposit_other_accounts b nd headers preFrame outside
    (fun j writable => deposit_slot_effects b j wire signed frame stagedRoom.2 writable
      headers mapped programWindow direct facts)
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
  have post64 (i : Fin 10) (w : TxCommitFrame.WritableSlot b i) (owner : (b.acct i).owner = progId)
      (off : UInt64) (fit : off.toNat + 8 ≤ (b.acct i).data.size) :
      byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty (b.key i)).data off.toNat =
        staged.readU64 (b.dataPtr i.val + off) := by
    obtain ⟨post, bytes⟩ := facts.1 i w owner
    rw [post.data_eq, byteArrayReadU64_readByteArray _ _ _ _ fit (by
      have := post.span_valid.2
      omega)]
    simp only [UInt64.ofNat_toNat]
    exact (bytes.readU64 (b.slot_spanValid (nd i)).1 (off := off) (by rwa [sizeNat])).symm
  have post32 (i : Fin 10) (w : TxCommitFrame.WritableSlot b i) (owner : (b.acct i).owner = progId)
      (off : UInt64) (fit : off.toNat + 4 ≤ (b.acct i).data.size) :
      byteArrayReadU32 ((commitTx c metas signers t).acctOrEmpty (b.key i)).data off.toNat =
        staged.readU32 (b.dataPtr i.val + off) := by
    obtain ⟨post, bytes⟩ := facts.1 i w owner
    rw [post.data_eq, byteArrayReadU32_readByteArray _ _ _ _ fit (by
      have := post.span_valid.2
      omega)]
    simp only [UInt64.ofNat_toNat]
    exact (bytes.readU32 (b.slot_spanValid (nd i)).1 (off := off) (by rwa [sizeNat])).symm
  have postKey (off : UInt64) (fit : off.toNat + 32 ≤ (b.acct 1).data.size) :
      byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty (b.key 1)).data off.toNat =
        readPubkey staged (b.dataPtr 1 + off) := by
    obtain ⟨post, bytes⟩ := facts.1 1 wr recOwner
    rw [post.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _ fit (by
      have := post.span_valid.2
      omega)]
    simp only [UInt64.ofNat_toNat]
    exact (bytes.readPubkey (b.slot_spanValid (nd 1)).1 (off := off) (by rwa [sizeNat])).symm
  have keyPool : accKey initial a.vault = b.key 0 := by
    rw [epool]
    exact (hdr 0).1
  have magicRead := read32 1 PvRecOff.magic (Nat.le_trans (by decide) recFits)
  change initial.readU32 (b.dataPtr 1 + PvRecOff.magic) =
    byteArrayReadU32 (b.acct 1).data PvRecOff.magic.toNat at magicRead
  have magicReadZero : initial.readU32 (b.dataPtr 1 + 0) = byteArrayReadU32 (b.acct 1).data 0 := magicRead
  have sharesRead := read64 1 PvRecOff.shares (Nat.le_trans (by decide) recFits)
  change initial.readU64 (b.dataPtr 1 + PvRecOff.shares) =
    byteArrayReadU64 (b.acct 1).data PvRecOff.shares.toNat at sharesRead
  have pendingRead := read64 1 PvRecOff.pendingWithdrawShares (Nat.le_trans (by decide) recFits)
  change initial.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) =
    byteArrayReadU64 (b.acct 1).data PvRecOff.pendingWithdrawShares.toNat at pendingRead
  have bindingRead := readKey 1 PvRecOff.vault (Nat.le_trans (by decide) recFits)
  change readPubkey initial (b.dataPtr 1 + PvRecOff.vault) =
    byteArrayReadPubkey (b.acct 1).data PvRecOff.vault.toNat at bindingRead
  have totalRead := read64 0 PvOff.totalShares (Nat.le_trans (by decide) poolFits)
  change initial.readU64 (b.dataPtr 0 + PvOff.totalShares) =
    byteArrayReadU64 (b.acct 0).data PvOff.totalShares.toNat at totalRead
  have queueRead := read64 0 PvOff.totalPendingShares (Nat.le_trans (by decide) poolFits)
  change initial.readU64 (b.dataPtr 0 + PvOff.totalPendingShares) =
    byteArrayReadU64 (b.acct 0).data PvOff.totalPendingShares.toNat at queueRead
  have oldReceipt := deposit_init_old init
  rw [erecData, keyPool, magicRead, bindingRead] at oldReceipt
  have receiptPresent : ∃ old, c.accts (b.key 1) = some old := by
    cases lookup : c.accts (b.key 1) with
    | some old => exact ⟨old, rfl⟩
    | none =>
      have zero : (b.acct 1).data.size = 0 := by
        change (c.acctOrEmpty (b.key 1)).data.size = 0
        simp [Chain.acctOrEmpty, lookup]
      change (b.acct 1).data.size = 152 at recSize
      omega
  obtain ⟨poolRead, _⟩ := facts.1 0 wp poolOwner
  obtain ⟨recRead, _⟩ := facts.1 1 wr recOwner
  have result : ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' (commitTx c metas signers t) ∧
      (dead = 0 ∨ dead' = dead) ∧ vaultPendingSum (commitTx c metas signers t) keys' = vaultPendingSum c keys ∧
      dead' = if b.key 0 = vault then
        deadAfterDeposit DEAD_PV_SHARES.toNat (vaultTotalShares c vault) nav.toNat dead else dead := by
    apply vault_deposit_ledger_cases (target := b.key 0) (rec := b.key 1) (minted := minted.toNat)
      (nav := nav.toNat) (amount := (initial.readU64 (a.ix.ptr + 1)).toNat) inv
    · exact poolFits
    · rw [poolRead.data_size_eq]
      exact poolFits
    · intro tracked
      refine ⟨_, poolRead.lookup, poolRead.owner_eq.trans poolOwner,
        poolRead.data_size_eq.trans poolSize, ?_⟩
      change byteArrayReadU32 ((commitTx c metas signers t).acctOrEmpty (b.key 0)).data
        PvOff.magic.toNat = MAGIC_PVAULT
      rw [post32 0 wp poolOwner PvOff.magic (Nat.le_trans (by decide) poolFits)]
      exact (by simpa only [epoolData, Fin.val_zero, Fin.val_one] using fields.vaultMagic.trans poolMagic)
    · exact recSize
    · rcases oldReceipt with zero | valid
      · exact Or.inl zero
      · obtain ⟨old, oldLookup⟩ := receiptPresent
        have oldAccount : b.acct 1 = old := AgaveAuto.acctOrEmpty_eq_of_lookup oldLookup
        exact Or.inr ⟨old, oldLookup, oldAccount ▸ recOwner, oldAccount ▸ recSize,
          oldAccount ▸ valid.1, oldAccount ▸ valid.2⟩
    · refine ⟨_, recRead.lookup, recRead.owner_eq.trans recOwner, recRead.data_size_eq.trans recSize, ?_, ?_⟩
      · change byteArrayReadU32 ((commitTx c metas signers t).acctOrEmpty (b.key 1)).data
          PvRecOff.magic.toNat = MAGIC_PVREC
        rw [post32 1 wr recOwner PvRecOff.magic (Nat.le_trans (by decide) recFits)]
        simpa only [erecData, Fin.val_zero, Fin.val_one] using fields.magic
      · change byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty (b.key 1)).data
          PvRecOff.vault.toNat = b.key 0
        rw [postKey PvRecOff.vault (Nat.le_trans (by decide) recFits)]
        simpa only [erecData, Fin.val_zero, Fin.val_one] using fields.binding.trans keyPool
    · exact identity
    · exact owned
    · unfold vaultSharesOf
      rw [post64 1 wr recOwner PvRecOff.shares (Nat.le_trans (by decide) recFits)]
      simpa only [erecData, magicReadZero, Fin.val_zero, Fin.val_one, sharesRead, beq_iff_eq, TxSlotBundle.acct,
        PvRecOff.magic, UInt64.reduceToNat] using fields.shares
    · unfold vaultPendingOf
      rw [post64 1 wr recOwner PvRecOff.pendingWithdrawShares (Nat.le_trans (by decide) recFits)]
      simpa only [erecData, magicReadZero, Fin.val_zero, Fin.val_one, pendingRead, beq_iff_eq,
        apply_ite, UInt64.toNat_zero,
        TxSlotBundle.acct, PvRecOff.magic, UInt64.reduceToNat] using congrArg UInt64.toNat fields.pending
    · unfold vaultTotalPendingShares
      rw [post64 0 wp poolOwner PvOff.totalPendingShares (Nat.le_trans (by decide) poolFits)]
      simpa only [epoolData, queueRead, Fin.val_zero, Fin.val_one, TxSlotBundle.acct]
        using congrArg UInt64.toNat fields.pendingTotal
    · unfold vaultTotalShares
      rw [post64 0 wp poolOwner PvOff.totalShares (Nat.le_trans (by decide) poolFits)]
      have totalWritten : staged.readU64 (b.dataPtr 0 + PvOff.totalShares) = total := by
        simpa only [epoolData, Fin.val_zero, Fin.val_one] using fields.totalRead
      simp only [Fin.val_zero] at *
      rw [totalWritten]
      simpa only [epoolData, totalRead, TxSlotBundle.acct] using equation
  obtain ⟨ks, d, ledger, fixed, queue, exactDead⟩ := result
  refine ⟨ks, d, ledger, fixed, queue, ?_⟩
  by_cases tracked : b.key 0 = vault
  · by_cases first : vaultTotalShares c vault = 0
    · refine Or.inr ⟨a, initialized, preState, minOut, slot, nav, ?_⟩
      dsimp only
      rw [initialEq]
      refine ⟨?_, init, pre, keyPool.trans tracked, first, ?_⟩
      · exact admission
      simpa only [tracked, ite_true, deadAfterDeposit, first, ite_true] using exactDead
    · apply Or.inl
      simpa only [tracked, ite_true, deadAfterDeposit, first, ite_false] using exactDead
  · apply Or.inl
    simpa only [tracked, ite_false] using exactDead

/-- Compiled opcode 2 preserves the vault ledger, the pending sum, and the exact bootstrap reserve. -/
theorem vault_compiled_deposit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      (dead = 0 ∨ dead' = dead) ∧
      vaultPendingSum (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) keys' =
        vaultPendingSum c keys ∧ VaultDepositDeadWitness progId vault c metas signers ix hCpi dead dead' := by
  cases handler : handleDepositVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post =>
    rw [vault_compiled_deposit_revert bounds nonempty opcode handler]
    exact ⟨keys, dead, inv, Or.inr rfl, rfl, Or.inl rfl⟩
  | ok result post =>
    cases result
    have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
    have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
    unfold executeChainTxnWithCpi
    dsimp only
    cases dispatched : PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix progId hCpi) with
    | err error state => exact ⟨keys, dead, inv, Or.inr rfl, rfl, Or.inl rfl⟩
    | ok result state =>
      cases result
      have selected := vault_dispatch_deposit_run parsed read dispatched
      rw [handler] at selected
      cases selected
      exact deposit_success_preserves bounds env handler inv

/-- Successful bootstrap reserves its actual pre-deposit NAV plus DEAD_PV_SHARES. -/
theorem vault_compiled_deposit_bootstrap_exact {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (inv : VaultShareLedgerInv progId vault keys dead c) (first : vaultTotalShares c vault = 0)
    (bootstrapped : vaultTotalShares
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) vault ≠ 0) :
    ∃ (keys' : List Pubkey) (a : DepositAccounts) (initialized preState : SvmState) (minOut slot nav : UInt64),
      let initial := serializeTxWithCpi c metas signers ix progId hCpi
      VaultShareLedgerInv progId vault keys' (nav.toNat + DEAD_PV_SHARES.toNat)
        (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      DepositAdmission a ACC_MEM_LO initial ∧
      depositInit a (initial.readU32 (a.receipt.dataPtr + PvRecOff.magic)) initial = .ok () initialized ∧
      depositPrefix a (initial.readU64 (a.ix.ptr + 1)) initialized = .ok (minOut, slot, nav) preState ∧
      accKey initial a.vault = vault := by
  obtain ⟨ks, d, ledger, _, _, history⟩ := vault_compiled_deposit_preserves bounds env nonempty opcode inv
  have zero : dead = 0 := by
    have total := inv.totalShares_eq
    omega
  rcases history with equal | bootstrap
  · have phase := ledger.phase
    rw [equal, zero] at phase
    rcases phase with virgin | reserved
    · exact False.elim (bootstrapped virgin.2)
    · have minimum : DEAD_PV_SHARES.toNat = 1000 := by decide
      omega
  · obtain ⟨a, initialized, preState, minOut, slot, nav, admission, init, pre, tracked, _, exactDead⟩ := bootstrap
    rw [exactDead] at ledger
    exact ⟨ks, a, initialized, preState, minOut, slot, nav, ledger, admission, init, pre, tracked⟩

/-- The compiled bootstrap witness gives the exact reserve, and exactly 1000 at zero NAV. -/
theorem vault_compiled_deposit_bootstrap_dead_shares {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (inv : VaultShareLedgerInv progId vault keys dead c) (first : vaultTotalShares c vault = 0)
    (bootstrapped : vaultTotalShares
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) vault ≠ 0) :
    ∃ (keys' : List Pubkey) (dead' : Nat) (a : DepositAccounts) (initialized preState : SvmState)
        (minOut slot nav : UInt64),
      let initial := serializeTxWithCpi c metas signers ix progId hCpi
      VaultShareLedgerInv progId vault keys' dead'
        (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      dead' = nav.toNat + DEAD_PV_SHARES.toNat ∧ (nav = 0 → dead' = 1000) ∧
      DepositAdmission a ACC_MEM_LO initial ∧
      depositInit a (initial.readU32 (a.receipt.dataPtr + PvRecOff.magic)) initial = .ok () initialized ∧
      depositPrefix a (initial.readU64 (a.ix.ptr + 1)) initialized = .ok (minOut, slot, nav) preState ∧
      accKey initial a.vault = vault := by
  obtain ⟨ks, a, initialized, preState, minOut, slot, nav, ledger, admission, init, pre, tracked⟩ :=
    vault_compiled_deposit_bootstrap_exact bounds env nonempty opcode inv first bootstrapped
  refine ⟨ks, nav.toNat + DEAD_PV_SHARES.toNat, a, initialized, preState, minOut, slot, nav,
    ledger, rfl, ?_, admission, init, pre, tracked⟩
  intro zero
  rw [zero]
  decide

/-- The aggregate pending-share word is unchanged by every compiled deposit, including rollback. -/
theorem vault_compiled_deposit_pending_unchanged {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    vaultTotalPendingShares
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) vault =
        vaultTotalPendingShares c vault := by
  obtain ⟨_, _, after, _, pending, _⟩ := vault_compiled_deposit_preserves bounds env nonempty opcode inv
  exact deposit_total_pending_exact inv after pending

/-- Once bootstrapped, compiled deposits preserve the exact dead-share amount. -/
theorem vault_compiled_deposit_dead_immutable {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (inv : VaultShareLedgerInv progId vault keys dead c) (bootstrapped : dead ≠ 0) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  obtain ⟨ks, d, ledger, fixed, _⟩ := vault_compiled_deposit_preserves bounds env nonempty opcode inv
  rcases fixed with zero | equal
  · exact False.elim (bootstrapped zero)
  · exact ⟨ks, equal ▸ ledger⟩

end Percolator.Verify.TypedShareLedgerVaultDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerVaultDeposit."
