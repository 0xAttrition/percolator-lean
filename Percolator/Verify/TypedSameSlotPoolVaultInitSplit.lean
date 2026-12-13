import Percolator.Verify.TypedSameSlotPoolVaultPres

/-!
Pure handler split, initialization-fill frame, and CPI configuration helpers
for `PercolatorVault` Op 0 (`InitVault`) for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolVaultInitSplit

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep Percolator
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit

def initFill (vault dex vaultPfl vaultFeeTok percProg allowedMatcherProg : AccountView)
    (pdaBump nAllowed8 : UInt8) (lockupSlots depositCap minDeposit withdrawDelaySlots : UInt64)
    (markets : Ptr) : SolanaM Unit := do
  let nAllowed := nAllowed8.toUInt64
  let vData := AccountView.dataPtr vault
  zeroWords vData 0 (PvOff.size >>> 3)
  storeU32 vData PvOff.magic MAGIC_PVAULT
  storeU8  vData PvOff.pdaBump pdaBump
  storeU8  vData PvOff.allowedCount nAllowed8
  pubkeyCopy (vData + PvOff.percProg)           (AccountView.keyPtr percProg)
  pubkeyCopy (vData + PvOff.dex)                (AccountView.keyPtr dex)
  pubkeyCopy (vData + PvOff.vaultPortfolio)     (AccountView.keyPtr vaultPfl)
  pubkeyCopy (vData + PvOff.vaultFeeTok)        (AccountView.keyPtr vaultFeeTok)
  pubkeyCopy (vData + PvOff.allowedMatcherProg) (AccountView.keyPtr allowedMatcherProg)
  storeU64 vData PvOff.lockupSlots lockupSlots
  storeU64 vData PvOff.depositCap  depositCap
  storeU64 vData PvOff.minDeposit  minDeposit
  storeU64 vData PvOff.withdrawDelaySlots withdrawDelaySlots
  copyPvMarketsLoop (vData + PvOff.allowedMarkets) markets 0 nAllowed

private theorem opt_pure (ix : LeanSVM.ByteSlice) (need off : UInt64) :
    PureM (OracleAmmMatcher.ammOptIxU64 ix need off) := by
  unfold OracleAmmMatcher.ammOptIxU64
  exact PureM.ite _ (fun _ => PureM.loadU64 _ _) (fun _ => PureM.pure _)

theorem init_split {input : Ptr} {s t : SvmState}
    (run : handleInitVault input s = .ok () t) :
    ∃ (vault payer dex pfl auth fee core matcher : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
      (delay : UInt64) (u : SvmState),
      Input.parseStrict8 input PErr.aliasedAccounts s =
        .ok (vault, payer, dex, pfl, auth, fee, core, matcher, ix, pid) s ∧
      s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size ∧
      s.readU32 vault.dataPtr = 0 ∧
      (s.readU8 (ix.ptr + 2)).toUInt64 ≤ MAX_LEGS ∧
      initFill vault dex pfl fee core matcher (s.readU8 (ix.ptr + 1)) (s.readU8 (ix.ptr + 2))
        (s.readU64 (ix.ptr + 4)) (s.readU64 (ix.ptr + 12)) (s.readU64 (ix.ptr + 20)) delay
        (ix.ptr + 28) s = .ok () u ∧
      cpiInitPvPortfolio core dex pfl auth vault.keyPtr (s.readU8 (ix.ptr + 1)) u = .ok () t := by
  unfold handleInitVault at run
  svm_symexec run
  obtain ⟨delay, _, run⟩ := (do_bind_pure_ok_iff (opt_pure _ _ _) ..).mp run
  unfold checkSplTokenOwnerPtr at run
  svm_peel_ext_all run
  have joined : (initFill vault dex vaultPfl vaultFeeTok percProg allowedMatcherProg
    (s.readU8 (ix.ptr + 1)) (s.readU8 (ix.ptr + 2)) (s.readU64 (ix.ptr + 4))
    (s.readU64 (ix.ptr + 12)) (s.readU64 (ix.ptr + 20)) delay (ix.ptr + 28) >>= fun _ =>
      cpiInitPvPortfolio percProg dex vaultPfl vaultAuthPda vault.keyPtr
        (s.readU8 (ix.ptr + 1))) s = .ok () t := by
    simpa only [initFill, bind_assoc] using run
  obtain ⟨⟨⟩, u, fill, cpi⟩ := (bind_ok_iff ..).mp joined
  exact ⟨vault, _payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg,
    ix, progId, delay, u, hparse, hreq_4, by simpa only [u64_add_0] using hreq_5,
    hreq_6.1.2, fill, cpi⟩

private theorem copy_frame (d src : Ptr) (i n : UInt64) (bound : n ≤ MAX_LEGS)
    (valid : SpanValid d 64) : ∀ s t,
    copyPvMarketsLoop d src i n s = .ok () t →
    MemStackOr s t (inSpan d 64) ∧ t.stackSp = s.stackSp ∧
      t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  induction i using copyPvMarketsLoop.induct (count := n) with
  | case1 i hi ih =>
      intro s t run
      rw [copyPvMarketsLoop, dite_eq_left hi] at run
      svm_symexec run
      have index : i.toNat < 8 := by
        have := UInt64.lt_iff_toNat_lt.mp hi
        have := UInt64.le_iff_toNat_le.mp bound
        change n.toNat ≤ 8 at this
        omega
      have mul : (i * 8).toNat = i.toNat * 8 := by
        rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      have storeFrame : MemStackOr s s₁ (inSpan d 64) := by svm_pres_close
      obtain ⟨frame, stack, handler, linked⟩ := ih _ _ run
      refine ⟨storeFrame.trans_same frame, stack.trans (by rw [hs₁]
                                                           rfl),
        handler.trans (by rw [hs₁]
                          rfl), linked.trans (by rw [hs₁]
                                                 rfl)⟩
  | case2 i hi =>
      intro s t run
      rw [copyPvMarketsLoop, dite_eq_right hi] at run
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
      exact ⟨MemStackOr.refl _ _, rfl, rfl, rfl⟩

private theorem zeroWords_linked (base off count : Ptr) {s t : SvmState}
    (run : CPI.zeroWords base off count s = .ok () t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs := by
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
      have ne : (c == 0) = false := beq_false_of_ne (fun hz => by rw [hz] at eq
                                                                  contradiction)
      rw [CPI.zeroWords.eq_def] at run
      simp only [ne, Bool.false_eq_true, ↓reduceDIte] at run
      obtain ⟨_, mid, store, rest⟩ := (bind_ok_iff ..).mp run
      have next : (c - 1).toNat = n := by
        rw [u64_sub_toNat_noWrap (by change 1 ≤ c.toNat
                                     omega)]
        change c.toNat - 1 = n
        omega
      have linked : mid.linkedCalleeProgs = s.linkedCalleeProgs := by
        cases store
        rfl
      exact (ih (o + 8) (c - 1) next mid t rest).trans linked

private theorem copy_meta {dst src : Ptr} {s t : SvmState}
    (run : pubkeyCopy dst src s = .ok () t) :
    t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold pubkeyCopy at run
  svm_symexec run
  rw [hs₄, hs₃, hs₂, hs₁]
  exact ⟨rfl, rfl⟩

theorem init_fill_frame
    {vault dex pfl fee core matcher : AccountView} {bump count : UInt8}
    {lockup cap minimum delay : UInt64} {markets : Ptr} {s t : SvmState}
    (valid : SpanValid vault.dataPtr PvOff.size) (bound : count.toUInt64 ≤ MAX_LEGS)
    (run : initFill vault dex pfl fee core matcher bump count lockup cap minimum delay markets s =
      .ok () t) :
    MemStackOr s t (inSpan vault.dataPtr PvOff.size) ∧
      t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold initFill at run
  svm_symexec run
  obtain ⟨copyFrame, stack, handler, linked⟩ := copy_frame _ _ _ _ bound
    (valid.subspan (off := PvOff.allowedMarkets) (by decide)) _ _ run
  have fillFrame : MemStackOr s s₁₃ (inSpan vault.dataPtr PvOff.size) := by svm_pres_close
  have copyWide := copyFrame.weaken fun _ h => valid.inSpan_sub (by decide) h
  refine ⟨fillFrame.trans_same copyWide, ?_, ?_, ?_⟩
  · exact stack.trans (UInt64.toNat_inj.mp (by have := hstack.1
                                               have := hstack.2
                                               omega))
  · have z := (zeroWords_metaPres _ _ _).cpiHandler hzero
    have before : s₁₃.cpiHandler = s.cpiHandler := by
      simp only [hs₁₃, hs₁₂, hs₁₁, hs₁₀, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16,
        SvmState.writeU8]
      rw [(copy_meta hcopy_4).1, (copy_meta hcopy_3).1, (copy_meta hcopy_2).1,
        (copy_meta hcopy_1).1, (copy_meta hcopy).1]
      simpa only [hs₄, hs₃, hs₂, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8] using z
    exact handler.trans before
  · have z := zeroWords_linked _ _ _ hzero
    have before : s₁₃.linkedCalleeProgs = s.linkedCalleeProgs := by
      simp only [hs₁₃, hs₁₂, hs₁₁, hs₁₀, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16,
        SvmState.writeU8]
      rw [(copy_meta hcopy_4).2, (copy_meta hcopy_3).2, (copy_meta hcopy_2).2,
        (copy_meta hcopy_1).2, (copy_meta hcopy).2]
      simpa only [hs₄, hs₃, hs₂, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8] using z
    exact linked.trans before

theorem init_cpi_config (core dex pfl auth : AccountView) (vk : Ptr) (bump : UInt8) :
    TakeoverConfig (cpiInitPvPortfolio core dex pfl auth vk bump) := by
  unfold cpiInitPvPortfolio
  refine TakeoverConfig.bind (TakeoverConfig.alloc _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store8 _ _ _) (fun _ => ?_)
  iterate 3
    refine TakeoverConfig.bind (TakeoverConfig.write_meta _ _ _ _) (fun _ => ?_)
  iterate 3
    refine TakeoverConfig.bind (TakeoverConfig.info _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
  exact TakeoverConfig.pureM SvmPeel.PureOp.pureM

theorem default_one_byte_rejects {mem : Ptr → UInt8} {inv : CpiInvocation}
    (short : inv.dataLen = 1) : defaultCpiHandler mem inv = (1, mem) := by
  unfold defaultCpiHandler
  extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer opSys _ _
    opSpl
  cases isSystem
  · simp -zeta only [Bool.false_eq_true, ↓reduceIte]
    cases isSplTokenV1
    · rfl
    · simp -zeta only [↓reduceIte, short, UInt64.reduceLT]
      repeat' split
      all_goals rfl
  · simp -zeta only [↓reduceIte, short, UInt64.reduceLT]

end Percolator.Verify.TypedSameSlotPoolVaultInitSplit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolVaultInitSplit."

#print axioms Percolator.Verify.TypedSameSlotPoolVaultInitSplit.init_split
#print axioms Percolator.Verify.TypedSameSlotPoolVaultInitSplit.init_fill_frame
#print axioms Percolator.Verify.TypedSameSlotPoolVaultInitSplit.init_cpi_config
