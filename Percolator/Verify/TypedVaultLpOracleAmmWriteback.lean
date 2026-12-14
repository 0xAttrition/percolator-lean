import Percolator.Verify.TypedVaultLpOracleAmmFront

/-!
End-to-end compiled `OracleAmmMatcher.handleOracleAmmQuote` CPI writeback into
`Core.handleTradeWithMatcher`'s `settlePre` state (Issue #131, Astra 6.3 Finding #5).

Uses `handleTradeWithMatcher_factor`, `matcherFront_wire`, `sysInvokeSignedC_ok0_elim`,
`cpiAddrWritable_of_owned_data`, `validateMatcherHeader_pure`, and `matcherBackSetup_above_stack_mem`
to **derive** both the executed `handleOracleAmmQuote` post-state `tQuote` and its exact 32-byte
response writeback into `settlePre` — zero assumed `hAgree` or CPI-window hypotheses.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpOracleAmmWriteback

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.TradeAndLiqOps Percolator.OracleAmmMatcher
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedVaultLpOracleAmmWire Percolator.Verify.TypedVaultLpOracleAmmFront

/-- CPI handler executing compiled `OracleAmmMatcher.handleOracleAmmQuote` on caller memory,
returning `(0, tQuote.mem)` iff the compiled quote handler succeeds. -/
def oracleAmmCpiHandler (ammInput : Ptr) (seed : SvmState)
    (mem : Ptr → UInt8) (_inv : CpiInvocation) : UInt64 × (Ptr → UInt8) :=
  match handleOracleAmmQuote ammInput { seed with mem := mem } with
  | .ok () t => (0, t.mem)
  | .err e _ => (if e == 0 then 1 else e, mem)

private theorem memEq32_refl_local (mem : Ptr → UInt8) (p : Ptr) : memEq32 mem p p = true := by
  unfold memEq32
  simp only [beq_self_eq_true, Bool.and_self]

private theorem cpiMeta0_allowsWrite {mem : Ptr → UInt8} {inv : CpiInvocation}
    {info0 : CpiAccountInfo} {restI : List CpiAccountInfo}
    {isSg0 : Bool} {restM : List CpiAccountMeta}
    (hPriv : cpiPrivilegesValid mem inv = true)
    (hSeeds : inv.seedsLen = 0)
    (hML : inv.metasLen = 1 ∨ inv.metasLen = 3)
    (hMP : inv.metasPtr ≠ 0)
    (hInfos : inv.infos = info0 :: restI)
    (hMetas : decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat =
      { pubkeyPtr := info0.keyPtr, isWritable := true, isSigner := isSg0 } :: restM) :
    cpiMetaAllowsWrite mem inv info0 = true := by
  have hS0 : (inv.seedsLen > MAX_CPI_SIGNERS || (inv.seedsLen != 0 && inv.seedsPtr == 0)) = false := by
    rw [hSeeds]
    have hGt : decide ((0 : UInt64) > MAX_CPI_SIGNERS) = false := by decide
    simp only [hGt, bne_self_eq_false, Bool.false_and, Bool.or_self]
  have hMNe0 : (inv.metasLen == 0) = false := by
    rcases hML with h1 | h3
    · rw [h1]
      decide
    · rw [h3]
      decide
  have hML255 : (inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0)) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
      hMP, not_false_eq_true, or_true, and_true]
    rcases hML with h1 | h3
    · rw [h1]
      decide
    · rw [h3]
      decide
  have hOrigW : (cpiCallerPrivileges inv.callerSlotPrivileges mem info0).2 = true := by
    unfold cpiPrivilegesValid at hPriv
    simp only [hS0, hML255, hMNe0, Bool.false_eq_true, ↓reduceIte, hMetas, List.all_cons,
      Bool.and_eq_true] at hPriv
    have hFind : inv.infos.find? (fun info => memEq32 mem info.keyPtr info0.keyPtr) = some info0 := by
      rw [hInfos]
      simp only [List.find?, memEq32_refl_local]
    have hHead := hPriv.1
    rw [hFind] at hHead
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hHead
    exact hHead.1
  unfold cpiMetaAllowsWrite
  simp only [hOrigW, Bool.not_true, hMNe0, beq_false_of_ne hMP, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hMetas, List.any_cons, Bool.true_and,
    memEq32_refl_local, Bool.true_or]

/-- Real CPI writeback theorem for Core Op 23 + compiled `OracleAmmMatcher.handleOracleAmmQuote`:
derives the executed `handleOracleAmmQuote` post-state `tQuote` AND its exact 32-byte response
writeback into `settlePre` directly from `sysInvokeSignedC` — zero assumed `hAgree`! -/
theorem oracleMatcherCpi_writeback32 {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {ammInput : Ptr} {sSeed post : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hLen : 6 ≤ metas.length)
    (hLen5Max : ((mkCanonBundle (progId := pid) hB hLen).acct 5).data.size ≤
      MAX_ACCOUNT_DATA_LEN.toNat)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix pid
        (oracleAmmCpiHandler ammInput sSeed)) = .ok () post) :
    let bC := mkCanonBundle (progId := pid) hB hLen
    ∃ (f : MatcherFront) (sM sC settlePre tQuote : SvmState),
      matcherFront ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix pid
          (oracleAmmCpiHandler ammInput sSeed)) = .ok f sM ∧
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      handleOracleAmmQuote ammInput { sSeed with mem := sM.mem } = .ok () tQuote ∧
      matcherBackSetup f sC = .ok () settlePre ∧
      settleMatcherOffersLoop (bC.dataPtr 0) (bC.dataPtr 1) (bC.dataPtr 3) f.ctxBuf 0 settlePre =
        .ok () post ∧
      f.k = (TxBuilderAuto.byteArrayReadU8 ix 1).toUInt64 ∧
      1 ≤ f.k.toNat ∧ f.k.toNat ≤ 8 ∧
      settlePre.readU64 (f.ctxBuf + 16) = bC.dataPtr 5 ∧
      settlePre.readU64 (f.ctxBuf + 24) = f.k ∧
      ∀ off : UInt64, off.toNat < 32 →
        settlePre.readU8 (bC.dataPtr 5 + off) = tQuote.readU8 (bC.dataPtr 5 + off) := by
  rw [handleTradeWithMatcher_factor] at hRun
  obtain ⟨f, sM, hFront, hRun1⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rc, sC, hSys, hRun2⟩ := (bind_ok_iff ..).mp hRun1
  obtain ⟨_, sReq, hReq, hRun3⟩ := (bind_ok_iff ..).mp hRun2
  obtain ⟨hRc0, hEqReq⟩ := (require_ok_iff ..).mp hReq
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcEq
  rw [hEqReq] at hRun3
  obtain ⟨_, sV, hVal, hRun4⟩ := (bind_ok_iff ..).mp hRun3
  have hVEq := validateMatcherHeader_pure hVal
  rw [hVEq] at hRun4
  obtain ⟨_, settlePre, hBack, hLoop⟩ := (bind_ok_iff ..).mp hRun4
  obtain ⟨hCpiM, hSp80, hSpHi, hCtxHi, hFd, hFt, hFlp, hFmc, hFk, hKLo, hKHi, _,
    hW1, hW21, hWTag, hProg, hMptr, hMlen, hM0Key, hM0W, hI0Key, hI0Len, hI0Data, hI0Own,
    hSz32, hOwn32, hD5NW, hD5Abv⟩ := matcherFront_wire hB hLen hFront
  obtain ⟨_, _, hPriv, proposedMem, hHandler, hSpC, _, _, _, hMemC, _, _⟩ :=
    sysInvokeSignedC_ok0_elim f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM sC hSys
  rw [hCpiM] at hHandler
  have hQuote : ∃ tQuote, handleOracleAmmQuote ammInput { sSeed with mem := sM.mem } = .ok () tQuote ∧
      proposedMem = tQuote.mem := by
    unfold oracleAmmCpiHandler at hHandler
    cases hQ : handleOracleAmmQuote ammInput { sSeed with mem := sM.mem } with
    | ok u tQuote =>
      cases u
      rw [hQ] at hHandler
      exact ⟨tQuote, rfl, (Prod.mk.inj hHandler).2.symm⟩
    | err e tErr =>
      rw [hQ] at hHandler
      have hE0 : (if e == 0 then 1 else e) = 0 := (Prod.mk.inj hHandler).1
      split at hE0
      · exact absurd hE0 (by decide)
      · rename_i hNe
        exact absurd (beq_iff_eq.mpr hE0) hNe
  obtain ⟨tQuote, hAmmRun, rfl⟩ := hQuote
  have hBackW := matcherBackSetup_above_stack_mem (hSpC ▸ hSp80) (hSpC ▸ hSpHi) hCtxHi hBack
  let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
    sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
  let info0 : CpiAccountInfo :=
    { infoPtr := f.wire.2.1,
      keyPtr := AccountView.keyPtr ((mkCanonBundle (progId := pid) hB hLen).slotPtr 5),
      lamportsPtr := memReadU64 sM.mem (f.wire.2.1 + 8),
      dataLen := UInt64.ofNat ((mkCanonBundle (progId := pid) hB hLen).acct 5).data.size,
      dataPtr := (mkCanonBundle (progId := pid) hB hLen).dataPtr 5,
      ownerPtr := AccountView.ownerPtr ((mkCanonBundle (progId := pid) hB hLen).slotPtr 5),
      isSigner := sM.mem (f.wire.2.1 + 48) != 0,
      isWritable := sM.mem (f.wire.2.1 + 49) != 0 }
  have hInfosEq : ∃ restI, inv.infos = info0 :: restI := by
    rcases hWTag with h1 | h3
    · refine ⟨decodeCpiInfos sM.mem (f.wire.2.1 + 56) 0, ?_⟩
      simp only [inv, decodeCpiInvocation, h1, UInt64.reduceToNat, decodeCpiInfos,
        memReadU64_eq_readU64, hI0Key, hI0Len, hI0Data, hI0Own, info0]
    · refine ⟨decodeCpiInfos sM.mem (f.wire.2.1 + 56) 2, ?_⟩
      simp only [inv, decodeCpiInvocation, h3, UInt64.reduceToNat, decodeCpiInfos,
        memReadU64_eq_readU64, hI0Key, hI0Len, hI0Data, hI0Own, info0]
  obtain ⟨restI, hInfosEq⟩ := hInfosEq
  have hMP : inv.metasPtr = f.wire.1 + 40 := by
    simp only [inv, decodeCpiInvocation, memReadU64_eq_readU64, hMptr]
  have hML : inv.metasLen = f.wire.2.2 := by
    simp only [inv, decodeCpiInvocation, memReadU64_eq_readU64, hMlen]
  have hMetasEq : ∃ restM, decodeCpiMetas sM.mem inv.metasPtr inv.metasLen.toNat =
      { pubkeyPtr := info0.keyPtr, isWritable := true,
        isSigner := sM.mem (f.wire.1 + 40 + 9) != 0 } :: restM := by
    rw [hMP, hML]
    rcases hWTag with h1 | h3
    · refine ⟨decodeCpiMetas sM.mem (f.wire.1 + 40 + 16) 0, ?_⟩
      simp only [h1, UInt64.reduceToNat, decodeCpiMetas, memReadU64_eq_readU64, hM0Key, hM0W, info0]
      rfl
    · refine ⟨decodeCpiMetas sM.mem (f.wire.1 + 40 + 16) 2, ?_⟩
      simp only [h3, UInt64.reduceToNat, decodeCpiMetas, memReadU64_eq_readU64, hM0Key, hM0W, info0]
      rfl
  obtain ⟨restM, hMetasEq⟩ := hMetasEq
  have hMPNe0 : inv.metasPtr ≠ 0 := by
    rw [hMP, hW1]
    intro hZ
    have h1 := congrArg UInt64.toNat hZ
    have hHiCap : STACK_MEM_HI.toNat + 40 < 2 ^ 64 := by decide
    have hAdd : (sM.stackSp + 40).toNat = sM.stackSp.toNat + 40 := by
      rw [u64_add_toNat_noWrap (by simp only [UInt64.reduceToNat]
                                   omega)]
      rfl
    rw [hAdd] at h1
    simp only [UInt64.reduceToNat] at h1
    omega
  have hAllows := cpiMeta0_allowsWrite hPriv rfl (hML ▸ hWTag) hMPNe0 hInfosEq hMetasEq
  have hWrite32 : ∀ off : UInt64, off.toNat < 32 →
      settlePre.readU8 ((mkCanonBundle (progId := pid) hB hLen).dataPtr 5 + off) =
        tQuote.readU8 ((mkCanonBundle (progId := pid) hB hLen).dataPtr 5 + off) := by
    intro off hOff
    have hAddNat : ((mkCanonBundle (progId := pid) hB hLen).dataPtr 5 + off).toNat =
        ((mkCanonBundle (progId := pid) hB hLen).dataPtr 5).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hBackEq : settlePre.mem ((mkCanonBundle (progId := pid) hB hLen).dataPtr 5 + off) =
        sC.mem ((mkCanonBundle (progId := pid) hB hLen).dataPtr 5 + off) :=
      hBackW.1 _ (by omega)
    have hMaxLt : MAX_ACCOUNT_DATA_LEN.toNat < 2 ^ 64 := MAX_ACCOUNT_DATA_LEN.toNat_lt
    have hLenMaxU : info0.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
      change UInt64.ofNat ((mkCanonBundle (progId := pid) hB hLen).acct 5).data.size ≤
        MAX_ACCOUNT_DATA_LEN
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hLen5Max
    have hNWLen : info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
      have h1 := UInt64.le_iff_toNat_le.mp hLenMaxU
      have h2 : MAX_ACCOUNT_DATA_LEN.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by decide
      omega
    have hIn : ((mkCanonBundle (progId := pid) hB hLen).dataPtr 5 + off) - info0.dataPtr <
        info0.dataLen := by
      have hSub : ((mkCanonBundle (progId := pid) hB hLen).dataPtr 5 + off) -
          (mkCanonBundle (progId := pid) hB hLen).dataPtr 5 = off := by
        apply UInt64.toNat_inj.mp
        rw [u64_sub_toNat_noWrap (by rw [hAddNat]
                                     omega), hAddNat]
        omega
      change ((mkCanonBundle (progId := pid) hB hLen).dataPtr 5 + off) -
          (mkCanonBundle (progId := pid) hB hLen).dataPtr 5 <
          UInt64.ofNat ((mkCanonBundle (progId := pid) hB hLen).acct 5).data.size
      rw [hSub]
      apply UInt64.lt_iff_toNat_lt.mpr
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
    have hDir := cpiAddrWritable_of_owned_data sM.mem tQuote.mem inv info0
      ((mkCanonBundle (progId := pid) hB hLen).dataPtr 5 + off)
      (by rw [hInfosEq]
          exact List.Mem.head _) hAllows (by
        have hPK : inv.progKeyPtr = AccountView.keyPtr ((mkCanonBundle (progId := pid) hB hLen).slotPtr 4) := by
          simp only [inv, decodeCpiInvocation, memReadU64_eq_readU64, hProg]
        simpa only [info0, hPK] using hOwn32) hNWLen hLenMaxU hIn
    have hMod := cpiAddrWritable_mono_mode sM.mem tQuote.mem inv
      ((mkCanonBundle (progId := pid) hB hLen).dataPtr 5 + off) (cpiModeOf sM inv) hDir
    change settlePre.mem _ = tQuote.mem _
    rw [hBackEq, hMemC _, hMod]
    rfl
  exact ⟨f, sM, sC, settlePre, tQuote, hFront, hSys, hAmmRun, hBack,
    hFd ▸ hFt ▸ hFlp ▸ hLoop, hFk, hKLo, hKHi, hBackW.2.1.trans hFmc, hBackW.2.2, hWrite32⟩

/-- Lift byte-wise 32-byte response equality to `readU32`. -/
theorem resp32_readU32 {dCore dQuote : Ptr} {sC tM : SvmState}
    (h : ∀ off : UInt64, off.toNat < 32 → sC.readU8 (dCore + off) = tM.readU8 (dQuote + off))
    (off : UInt64) (hOff : off.toNat + 4 ≤ 32) :
    sC.readU32 (dCore + off) = tM.readU32 (dQuote + off) := by
  have byte (i : UInt64) (hi : i.toNat < 4) : sC.mem (dCore + off + i) = tM.mem (dQuote + off + i) := by
    have hSum : (off + i).toNat < 32 := by
      rw [u64_add_toNat_noWrap (by omega)]
      omega
    simpa only [SvmState.readU8, u64_add_assoc] using h (off + i) hSum
  have h0 := byte 0 (by decide)
  simp only [u64_add_0] at h0
  simp only [SvmState.readU32, h0, byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)]

/-- Lift byte-wise 32-byte response equality to `readU64`. -/
theorem resp32_readU64 {dCore dQuote : Ptr} {sC tM : SvmState}
    (h : ∀ off : UInt64, off.toNat < 32 → sC.readU8 (dCore + off) = tM.readU8 (dQuote + off))
    (off : UInt64) (hOff : off.toNat + 8 ≤ 32) :
    sC.readU64 (dCore + off) = tM.readU64 (dQuote + off) := by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hLo := resp32_readU32 h off (by omega)
  have hHi := resp32_readU32 h (off + 4) (by
    rw [u64_add_toNat_noWrap (by omega), h4]
    omega)
  unfold SvmState.readU64
  rw [hLo, u64_add_assoc, u64_add_assoc, hHi]

#print axioms oracleMatcherCpi_writeback32
#print axioms resp32_readU32
#print axioms resp32_readU64

end Percolator.Verify.TypedVaultLpOracleAmmWriteback

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOracleAmmWriteback."
