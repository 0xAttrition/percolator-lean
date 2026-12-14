import Percolator.Verify.TypedVaultQueueNiDeposit
import Percolator.Verify.TypedVaultQueueNiReadback
import LeanSVM.Verify.Hygiene

/-!
# Commit-Level 10-Account Op 2 (`DepositVault`) Bridge

Derives `SlotReadback`, `MAGIC_PVAULT`, and `MAGIC_PORTFOLIO` directly from
`before_transfer_frame`, `deposit_tail_byte_outside`, `readback_of_header`,
`readback_of_fields`, and `vault_deposit_dispatch_ratio_mono` on 10-account
`DepositVault` transactions (matching compiled `handleDepositVault`'s `n ≥ 10`).
-/

namespace Percolator.Verify.TypedVaultQueueNiDepositCommit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CpiInvokeAuto
open Percolator PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultDepositNavPost
open Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiDeposit
open Percolator.Verify.TypedVaultQueueNiReadback

private theorem deposit_trace_slots {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas sg ix progId 10)
    (T : DepositPricingTrace ACC_MEM_LO (serializeTxWithCpi c metas sg ix progId hCpi)) :
    T.vault = b.slotPtr 0 ∧ T.receipt = b.slotPtr 1 ∧ T.depositor = b.slotPtr 2 ∧
    T.token = b.slotPtr 3 ∧ T.dex = b.slotPtr 4 ∧ T.pfl = b.slotPtr 5 ∧
    T.mint = b.slotPtr 6 ∧ T.dexVault = b.slotPtr 7 ∧ T.tokProg = b.slotPtr 8 ∧
    T.perc = b.slotPtr 9 := by
  have valid := b.hB.valid_input_withCpi progId hCpi
  have hLen : 10 ≤ b.specs.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen
  have hP := valid.parseIxOnly_valid
  rw [T.parse] at hP
  have s0 : T.vault = b.slotPtr 0 := congrArg (fun r => r.2.1) (SvmStep.ok.inj hP).1
  have step (k : Nat) (hk : k < b.specs.length) {u v : AccountView}
      (hu : u = b.slotPtr k)
      (hc : AccountView.nextCursor u (serializeTxWithCpi c metas sg ix progId hCpi) =
        .ok v (serializeTxWithCpi c metas sg ix progId hCpi)) : v = b.slotPtr (k + 1) := by
    rw [hu] at hc
    change AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) _ = _ at hc
    rw [valid.nextCursor_at hk] at hc
    exact (SvmStep.ok.inj hc).1.symm
  have s1 := step 0 (by omega) s0 T.cursor
  have s2 := step 1 (by omega) s1 T.cursor1
  have s3 := step 2 (by omega) s2 T.cursor2
  have s4 := step 3 (by omega) s3 T.cursor3
  have s5 := step 4 (by omega) s4 T.cursor4
  have s6 := step 5 (by omega) s5 T.cursor5
  have s7 := step 6 (by omega) s6 T.cursor6
  have s8 := step 7 (by omega) s7 T.cursor7
  have s9 := step 8 (by omega) s8 T.cursor8
  exact ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩

private theorem deposit_pre_agree {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas sg ix progId 10}
    {T : DepositPricingTrace ACC_MEM_LO (serializeTxWithCpi c metas sg ix progId hCpi)}
    {sPost : SvmState} (hNd : ∀ i : Fin 10, b.nonDup i = true)
    (e0 : T.vault = b.slotPtr 0) (e1 : T.receipt = b.slotPtr 1)
    (layout : DepositReadLayout (serializeTxWithCpi c metas sg ix progId hCpi)
      T.vault T.receipt T.pfl)
    (beforeRoom : MathSpecs.StackRoom (serializeTxWithCpi c metas sg ix progId hCpi) 216)
    (hPreFr : SymExec.SymFrame (fun x => inSpan T.receipt.dataPtr PvRecOff.size x ∨
      inSpan (T.vault.dataPtr + PvOff.totalShares) 8 x ∨
      inSpan (T.vault.dataPtr + PvOff.totalDeposited) 8 x)
      (serializeTxWithCpi c metas sg ix progId hCpi) sPost)
    (j : Fin 10) (hj1 : j ≠ 1) {w : Nat} (hw : j = 0 → w ≤ 92) (hwO : j ≠ 0 → w ≤ 88) {x : Ptr}
    (hx : (b.slotPtr j.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val).toNat + w) :
    sPost.mem x = b.sPre.mem x := by
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLoJ := (b.slot_info (hNd j)).1
  have hHi0 := (b.slot_info (hNd 0)).2.1
  have hHi1 := (b.slot_info (hNd 1)).2.1
  have hD1 := slotDisjoint (b := b) (i := j) (j := 1) hj1 (hNd j) (hNd 1)
  dsimp only [Fin.val_zero, Fin.val_one] at hHi0 hHi1
  unfold SlotDisjoint at hD1
  dsimp only [Fin.val_one] at hD1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
  have hDP0 : T.vault.dataPtr.toNat = (b.slotPtr 0).toNat + 88 := by
    rw [e0]
    exact dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hDP1 : T.receipt.dataPtr.toNat = (b.slotPtr 1).toNat + 88 := by
    rw [e1]
    exact dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
  have hF0 := layout.vaultValid.field_noWrap (by decide : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat)
  have hFD := layout.vaultValid.field_noWrap (by decide : PvOff.totalDeposited.toNat + 8 ≤ PvOff.size.toNat)
  exact hPreFr.mem x (fun h => h.elim (fun hSp => by
    have := beforeRoom.2
    omega) fun hW => by
    rcases hW with hR | hS | hD
    · unfold inSpan at hR
      change _ ≤ _ ∧ _ < _ + 152 at hR
      by_cases hj0 : j = 0
      · have := hw hj0
        omega
      · have := hwO hj0
        omega
    · unfold inSpan at hS
      rw [hF0.1] at hS
      change _ + 152 ≤ _ ∧ _ < _ + 152 + 8 at hS
      by_cases hj0 : j = 0
      · subst hj0
        dsimp only [Fin.val_zero] at hx
        have := hw rfl
        omega
      · have hD0 := slotDisjoint (b := b) (i := j) (j := 0) hj0 (hNd j) (hNd 0)
        unfold SlotDisjoint at hD0
        dsimp only [Fin.val_zero] at hD0
        have := hwO hj0
        omega
    · unfold inSpan at hD
      rw [hFD.1] at hD
      change _ + 272 ≤ _ ∧ _ < _ + 272 + 8 at hD
      by_cases hj0 : j = 0
      · subst hj0
        dsimp only [Fin.val_zero] at hx
        have := hw rfl
        omega
      · have hD0 := slotDisjoint (b := b) (i := j) (j := 0) hj0 (hNd j) (hNd 0)
        unfold SlotDisjoint at hD0
        dsimp only [Fin.val_zero] at hD0
        have := hwO hj0
        omega)

/-- Packaged 10-account Op 2 (`DepositVault`) execution witness (ZERO assumed post-state
readbacks or magic values — `SlotReadback` for slots 0 & 5, `MAGIC_PVAULT`, and
`MAGIC_PORTFOLIO` are all derived directly from compiled execution + `commitTx`). -/
def VaultDepositCommitSpec (vaultProgId percProgId vault vaultPfl : Pubkey) (c : Chain)
    (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler)
    (post : SvmState) : Prop :=
  let s0 := serializeTxWithCpi c metas sg ix vaultProgId hCpi
  ∃ (b : TxSlotBundle c metas sg ix vaultProgId 10) (T : DepositPricingTrace ACC_MEM_LO s0)
    (sPre sPost : SvmState) (minted : UInt64) (mkts : List AccountView),
    (∀ i : Fin 10, b.nonDup i = true) ∧
    b.key 0 = vault ∧ b.key 5 = vaultPfl ∧ b.key 9 = percProgId ∧
    WritableSlot b 0 ∧ WritableSlot b 5 ∧
    s0.readU8 (T.ix.ptr + 0) = 2 ∧ DepositReadLayout s0 T.vault T.receipt T.pfl ∧
    T.nMkts.toNat ≤ 8 ∧ 8 ≤ T.aligned.stackSp.toNat ∧
    T.aligned.readU64 (T.vault.dataPtr + PvOff.totalShares) ≠ 0 ∧
    Math.mulDiv64 (s0.readU64 (T.ix.ptr + 1))
      (T.aligned.readU64 (T.vault.dataPtr + PvOff.totalShares)) T.nav T.aligned = .ok minted sPre ∧
    pvApplyDepositReceipt T.receipt.dataPtr T.vault.dataPtr
      (s0.readU32 (T.receipt.dataPtr + PvRecOff.magic) != 0) T.slot
      (s0.readU64 (T.ix.ptr + 1)) minted
      (s0.readU64 (T.vault.dataPtr + PvOff.totalShares) + minted) sPre = .ok () sPost ∧
    DepositSupplyLayout sPost T.vault.dataPtr
      [T.dex, T.pfl, T.depositor, T.token, T.mint, T.dexVault, T.tokProg] ∧
    (∀ table u,
      SymExec.SymFrame (fun _ => False) sPost table → MathSpecs.StackStep sPost table 56 →
      SplTransport.TailMeta sPost table → CpiStaging.CfgKept sPost table →
      CpiStaging.CfgKept table u →
      let L := depositLayout (table.stackSp - 1208)
        T.dex T.pfl T.depositor T.token T.mint T.dexVault T.tokProg
      memReadBytes u.mem (L.call.inv u).dataPtr 9 =
        [IxOp.depositCollateral] ++ u64ToLeBytes (s0.readU64 (T.ix.ptr + 1)) →
      CpiInvokeSpec table u L.call T.perc ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views →
      cpiPrivilegesValid u.mem (L.call.inv u) = true →
      ∃ _I : LinkedCoreDepositInputs table u L T.perc T.pfl (s0.readU64 (T.ix.ptr + 1)),
        Nonempty (PortfolioCommitGeometry u.mem (L.call.inv u) T.pfl) ∧
        PortfolioHeaderGeometry u.mem (L.call.inv u) T.pfl (accKey table T.perc)) ∧
    DepositNavGeometry T sPost mkts ∧ NavScanInputs s0 T.vault.dataPtr T.pfl T.perc mkts T.slot ∧
    MathSpecs.StackRoom s0 216 ∧ MathSpecs.StackRoom post 216 ∧
    Percolator.Verify.TypedVaultWithdrawFull.TrailCursors
      (Percolator.Verify.TypedVaultWithdrawFull.trailStartOf mkts) mkts s0 ∧
    T.nav.toNat = vaultNavNat s0 T.pfl ∧
    T.nav.toNat + (s0.readU64 (T.ix.ptr + 1)).toNat < 2 ^ 64

/-- Compiled 10-account Op 2 (`DepositVault`) commit-level liveness and NAV-per-share
monotonicity with all post-state readbacks and magics derived from `commitTx`. -/
theorem vault_deposit_commit_preserves {vaultProgId percProgId vault vaultPfl : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (live : VaultLive vaultProgId percProgId vault vaultPfl c)
    (hSpec : ∀ post, PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix vaultProgId hCpi) = .ok () post →
      VaultDepositCommitSpec vaultProgId percProgId vault vaultPfl c metas sg ix hCpi post) :
    let c' := executeChainTxnWithCpi c vaultProgId PercolatorVault.dispatch metas sg ix hCpi
    VaultLive vaultProgId percProgId vault vaultPfl c' ∧
      vaultCapNav c vaultPfl * vaultTotalShares c' vault ≤
        vaultCapNav c' vaultPfl * vaultTotalShares c vault := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix vaultProgId hCpi) with
  | err _ _ => exact ⟨live, Nat.le_refl _⟩
  | ok res post =>
    cases res
    obtain ⟨b, T, sPre, sPost, minted, mkts, hNd, key0, key5, key9, hw0, hw5, op, layout,
      count, room, shares, mul, applyRun, supplyLayout, linked, geometry, scan, beforeRoom,
      afterRoom, cursors, nav, fit⟩ := hSpec post run
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := deposit_trace_slots b T
    have hDep := vault_deposit_dispatch_ratio_mono T op run layout count room shares mul applyRun
      supplyLayout linked geometry scan beforeRoom afterRoom cursors nav fit
    have hPreFr := before_transfer_frame T layout count room mul applyRun
    have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hOutCpi (k : Fin 10) (hk : k = 0 ∨ k = 9) {w : Nat} (hwFit : w ≤ 88 + (b.acct k).data.size)
        {x : Ptr} (hx : (b.slotPtr k.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr k.val).toNat + w) :
        post.mem x = sPost.mem x := by
      have hLoK := (b.slot_info (hNd k)).1
      refine deposit_tail_byte_outside supplyLayout (by omega) ?_ hDep.2.2.2.2.2.2
      rintro ⟨a, ha, hLoA, hHiA⟩
      have hIdx : ∃ j : Fin 10, j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 9 ∧ a = b.slotPtr j.val := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, by decide, by decide, by decide, e4⟩
        · exact ⟨5, by decide, by decide, by decide, e5⟩
        · exact ⟨2, by decide, by decide, by decide, e2⟩
        · exact ⟨3, by decide, by decide, by decide, e3⟩
        · exact ⟨6, by decide, by decide, by decide, e6⟩
        · exact ⟨7, by decide, by decide, by decide, e7⟩
        · exact ⟨8, by decide, by decide, by decide, e8⟩
      obtain ⟨j, hj0, hj1, hj9, rfl⟩ := hIdx
      have hHiJ := (b.slot_info (hNd j)).2.1
      have hLenJ : sPost.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) =
          UInt64.ofNat (b.acct j).data.size := by
        have h80 : (b.slotPtr j.val + ABI.accDataLenOffset).toNat = (b.slotPtr j.val).toNat + 80 :=
          u64_add_toNat_noWrap (by change _ + 80 < 2 ^ 64
                                   omega)
        have hEq : sPost.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) =
            b.sPre.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) :=
          readU64_eq_of_memEqRange (by omega)
            (fun y hy => deposit_pre_agree hNd e0 e1 layout beforeRoom hPreFr j hj1
              (fun h => absurd h hj0) (fun _ => Nat.le_refl 88) (by
                unfold inSpan at hy
                change _ ≤ _ ∧ _ < _ + 8 at hy
                omega))
        exact hEq.trans (b.slot_info (hNd j)).2.2.2.2.2.2.1
      have hLenNat : (sPost.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat =
          (b.acct j).data.size := by
        rw [hLenJ, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by change (b.acct j).data.size < 2 ^ 64
                                                             omega)]
      have hDPJ : (AccountView.dataPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 88 :=
        dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
      have hNe : k ≠ j := by
        rcases hk with rfl | rfl
        · exact hj0.symm
        · exact hj9.symm
      have hDisj := slotDisjoint (b := b) (i := k) (j := j) hNe (hNd k) (hNd j)
      unfold SlotDisjoint at hDisj
      have hP1 : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
      have hP2 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := by decide
      omega
    obtain ⟨a0, ha0, _, hSz0, _⟩ := live.1
    obtain ⟨a5, ha5, hOwn5Pre, hSz5, _⟩ := live.2.1
    have hAcct0 : b.acct 0 = a0 := by
      simp only [TxSlotBundle.acct, key0, AgaveAuto.acctOrEmpty_eq_of_lookup ha0]
    have hAcct5 : b.acct 5 = a5 := by
      simp only [TxSlotBundle.acct, key5, AgaveAuto.acctOrEmpty_eq_of_lookup ha5]
    have hHdr0Post : AccMemUnchanged b.sPre post (b.slotPtr 0) 92 := fun x hx => by
      change (b.slotPtr 0).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 92 at hx
      exact ((hOutCpi 0 (Or.inl rfl) (w := 92) (by rw [hAcct0, hSz0]
                                                   decide) hx).trans
        (deposit_pre_agree hNd e0 e1 layout beforeRoom hPreFr 0 (by decide)
          (fun _ => Nat.le_refl 92) (fun h => absurd rfl h) hx)).symm
    obtain ⟨hRb0, hMag0⟩ := slot_readback_and_magic_of_unchanged92 hw0 key0 live.1 hHdr0Post
    have hHdr9Post : AccMemUnchanged b.sPre post (b.slotPtr 9) 88 := fun x hx => by
      change (b.slotPtr 9).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 9).toNat + 88 at hx
      exact ((hOutCpi 9 (Or.inr rfl) (w := 88) (by omega) hx).trans
        (deposit_pre_agree hNd e0 e1 layout beforeRoom hPreFr 9 (by decide)
          (fun h => absurd h (by decide)) (fun _ => Nat.le_refl 88) hx)).symm
    have hKey9Post : accKey post (b.slotPtr 9) = percProgId :=
      ((b.slot_hdr_info_of_unchanged (hNd 9) hHdr9Post).1).trans key9
    have hSp (i : Fin 10) : SpanValid (b.slotPtr i.val) 88 :=
      ⟨by have := (b.slot_info (hNd i)).1
          omega,
       by have := (b.slot_info (hNd i)).2.1
          change _ + 88 < 2 ^ 64
          omega⟩
    have e5' : T.pfl = b.slotPtr (5 : Fin 10).val := e5
    have e9' : T.perc = b.slotPtr (9 : Fin 10).val := e9
    have hRb5 : SlotReadback b post 5 := readback_of_fields hw5
      (by rw [hAcct5, hOwn5Pre, ← hKey9Post, ← e5', ← e9]
          exact hDep.2.2.2.2.2.1 (e5' ▸ hSp 5) (e9' ▸ hSp 9))
      (by rw [hAcct5, hSz5, ← e5', hDep.2.2.2.2.1 (e5' ▸ hSp 5)])
    have hV := slotReadback_isLiveVault hRb0 key0 live.1 hMag0
    have hP := slotReadback_isLiveVaultPfl hRb5 key5 live.2.1 (by
      change post.readU32 (AccountView.dataPtr (b.slotPtr (5 : Fin 10).val)) = MAGIC_PORTFOLIO
      rw [← e5']
      exact hDep.2.2.2.1)
    have hPreS := bundle_pre_vaultTotalShares (hCpi := hCpi) b 0 (hNd 0) key0 live.1
    have hPreN := bundle_pre_vaultCapNav (hCpi := hCpi) b 5 (hNd 5) key5 live.2.1
    have hTvD : T.vault.dataPtr = b.dataPtr (0 : Fin 10).val := congrArg AccountView.dataPtr e0
    refine ⟨⟨hV.1, hP.1, ?_⟩, ?_⟩
    · rw [hV.2, ← hTvD]
      exact hDep.2.1
    · rw [hV.2, hP.2, ← hPreS, ← hPreN, ← hTvD, ← e5']
      exact hDep.2.2.1

#print axioms vault_deposit_commit_preserves

end Percolator.Verify.TypedVaultQueueNiDepositCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiDepositCommit."
