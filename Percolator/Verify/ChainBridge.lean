/-
  Percolator.Verify.ChainBridge
  **Account-Database `ChainStep` / `ChainTrace` Bridge — ZERO `hTargetCommit`, ALL 24 Opcodes Discharged!**:

  Closes Re-check 4 Item (d) (`/tmp/perc.md`) by COMPLETELY discharging `hTargetCommit` on
  `LeanSVM.Verify`'s persistent Account-Database `Chain` / `serializeTx` / `commitTx` /
  `ChainStep` / `ChainTrace` model across ALL 24 compiled opcodes of `Percolator.Program.dispatch`
  under Agave's real `defaultCpiHandler` (with ZERO assumed CPI laws!):
    1. `chainTargetTx_runtime_laws_derived`:
       Derives `stackFrameOk`, `cpiHandler = defaultCpiHandler`, `ValidSerializedInput`,
       `signerRule` (`serializeTx_isSigner_iff`), and `pdaOffCurve` (`offCurve_not_in_signers`)
       directly from `serializeTx` + `tcb.vaultPdaIsOffCurve`.
    2. `defaultCpiHandler_splTransferChecked_derived`, `defaultCpiHandler_initDex_derived`,
       and `cpiCallMatcher_foreign_isolation_derived`:
       Derives SPL Token v1 `TransferChecked`, `InitializeAccount3`, and unconditional foreign
       CPI isolation directly from `LeanSVM.Verify`.
    3. `op23_defaultCpi_fails`:
       Proves `Program.handleTradeCpi` rejects under `defaultCpiHandler` via
       `ChainCpi.defaultCpi_cpiCallMatcher_fails_of_op23`.
    4. `targetTx_preserves_chain_invariants`:
       **ALL 24 COMPILED OPCODES (`0..23` + `≥ 24`)** of `Program.dispatch` on
       `serializeTx c metas signers ix df.percProgId` → `commitTx c metas signers sPost`
       preserve `ChainWatchInv` (T1 conservation + SPL vault backing, T3 idle non-signer
       capital monotonicity, T4 market `maxFrontBps = 0` per-share NAV monotonicity, T4
       non-signer `InsReceipt` exact share-count preservation, and `rewardBps ≤ 10000`)!
    5. `PercolatorAgaveStep` & `PercolatorAgavePosSharesTrace` (embedding directly into
       `PercolatorChainStep` / `PercolatorChainTrace` via `.toChainStep` / `.toChainTrace`)
       and `percolator_chainTrace_preserves_t1_t3_t4` with **ZERO `hTargetCommit`** and
       **ZERO assumed CPI laws**!

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.T4InsTrace
import Percolator.Verify.T4InsReceiptTrace
import Percolator.Verify.ChainTargetOp12

namespace Percolator.Verify.ChainBridge

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.ChainCpi
open Percolator.Verify.ChainCommit
open Percolator.Verify.ChainTargetPure
open Percolator.Verify.ChainTargetSpl
open Percolator.Verify.ChainTargetSpl2
open Percolator.Verify.ChainTargetOp12

/-! ===========================================================================
    SECTION 1: SPECIALIZED `PercolatorChainStep` & `PercolatorChainTrace`
    =========================================================================== -/

/-- Account-Database `ChainStep` executing the ACTUAL compiled `Percolator.Program.dispatch`
    with unforgeable per-tx `serializeTx` signers, Agave ownership + non-decreasing external
    lamport credits, and SPL Token v1 external authority rules. -/
abbrev PercolatorChainStep (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners : Pubkey → Prop) : Chain → Chain → Prop :=
  ChainStep df.percProgId Program.dispatch tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners

/-- Multi-transaction Account-Database `ChainTrace` for `Percolator.Program.dispatch`. -/
abbrev PercolatorChainTrace (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners : Pubkey → Prop) : Chain → Chain → Prop :=
  ChainTrace df.percProgId Program.dispatch tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners

/-! ===========================================================================
    SECTION 2: DERIVED PER-TX & CPI RUNTIME LAWS (RETIRING `PercTxStep` ASSUMPTIONS!)
    =========================================================================== -/

/-- **DERIVED PER-TX RUNTIME LAWS (`chainTargetTx_runtime_laws_derived`)**:
    For ANY `ChainStep.targetTx` serialized by `serializeTx`, ALL FIVE per-tx runtime invariants
    previously assumed as fields of `PercTxStep` are **PROVED THEOREMS**:
      1. `stackFrameOk`: `32768 ≤ sPre.stackSp.toNat ∧ sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat`,
      2. `cpiHandler = defaultCpiHandler` and `txDataAllocated = 0`,
      3. `ValidSerializedInput sPre ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size)`,
      4. `signerRule`: non-dup slot `k` has `isSigner ≠ 0 ↔ metas[k].key ∈ signers` (unforgeable!),
      5. `pdaOffCurve`: `df.vaultPdaKey ∉ signers` (pure Ed25519 off-curve separation!). -/
theorem chainTargetTx_runtime_laws_derived
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop}
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
    (hMaxAccs : metas.length ≤ 255)
    (hDataSmall : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hNoWrap : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 < 2 ^ 64) :
    let sPre := serializeTx c metas signers ix df.percProgId
    (32768 ≤ sPre.stackSp.toNat ∧ sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
    (sPre.cpiHandler = defaultCpiHandler ∧ sPre.txDataAllocated = 0) ∧
    ValidSerializedInput sPre ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) ∧
    (∀ (k : Nat) (hk : k < metas.length),
      ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false →
      (sPre.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + ABI.accIsSignerOffset) ≠ 0 ↔
        (metas[k]'hk).key ∈ signers)) ∧
    (df.vaultPdaKey ∉ signers) := by
  have hReset := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hStackLo : 32768 ≤ STACK_MEM_HI.toNat := by decide
  refine ⟨⟨by rw [hReset.1]; exact hStackLo, by rw [hReset.1]; exact Nat.le_refl _⟩,
    ⟨hReset.2.2.1, hReset.2.1⟩,
    serializeTx_valid_input c metas signers ix df.percProgId hMaxAccs hDataSmall hNoWrap,
    fun k hk hnd => serializeTx_isSigner_iff c metas signers ix df.percProgId hMaxAccs hDataSmall hNoWrap hk hnd,
    offCurve_not_in_signers tcb.vaultPdaIsOffCurve (fun k hk => (hSign k hk).2)⟩

/-- **DERIVED SPL TOKEN v1 `TransferChecked` LAW (`defaultCpiHandler_splTransferChecked_derived`)**:
    Derives SPL Token v1 conservation, non-native balance transitions, authorization, and exact
    byte-level frame directly from `LeanSVM.Verify.defaultCpiHandler_splTransferChecked_ok`. -/
theorem defaultCpiHandler_splTransferChecked_derived
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv)
    (hLen : inv.dataLen ≥ 10)
    (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    cpiCalleeIsWritable mem inv 0 src = true ∧
    cpiCalleeIsWritable mem inv 2 dst = true ∧
    cpiCalleeIsSigner mem inv 3 auth = true ∧
    src.dataLen = 165 ∧ dst.dataLen = 165 ∧
    mem (src.dataPtr + 108) = 1 ∧ mem (dst.dataPtr + 108) = 1 ∧
    amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memEq32 mem src.keyPtr dst.keyPtr = false →
      memReadU32 mem (src.dataPtr + 109) = 0 →
      spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8 →
      (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64 →
      (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 →
      (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
      memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
      memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
      ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
        mem' x = mem x) := by
  have h := defaultCpiHandler_splTransferChecked_ok mem mem' inv src mint dst auth rest hProg hLen hOp hInfos hOk
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **DERIVED `InitDex` CPI LAWS (`defaultCpiHandler_initDex_derived`)**:
    Derives System `Transfer`/`Allocate`/`Assign` and SPL Token v1 `InitializeAccount3`
    (including dirty-buffer zeroing `[+72..165)` and exact `amount = 0, delegate = 0, state = 1`)
    directly from `LeanSVM.Verify` (retiring `InitDexCpiRuntimeLaw`!). -/
theorem defaultCpiHandler_initDex_derived
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (acc mint : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv)
    (hLen : inv.dataLen ≥ 33)
    (hOp : mem inv.dataPtr = 18)
    (hInfos : inv.infos = acc :: mint :: rest)
    (hOk : defaultCpiHandler mem inv = (0, mem'))
    (hNW : acc.dataPtr.toNat + 165 ≤ 2 ^ 64) :
    mem (acc.dataPtr + 108) = 0 ∧
    mem' (acc.dataPtr + 108) = 1 ∧
    memReadU64 mem' (acc.dataPtr + 64) = 0 ∧
    memReadU32 mem' (acc.dataPtr + 72) = 0 ∧
    memReadU32 mem' (acc.dataPtr + 109) = 0 ∧
    (∀ x, ¬ inSpanNat acc.dataPtr 165 x → mem' x = mem x) := by
  have h := defaultCpiHandler_splInitializeAccount3_ok mem mem' inv acc mint rest hProg hLen hOp hInfos hOk
  have hSub := h.2.2.2.2.2.2.2.2 hNW
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, hSub.1, hSub.2.1, hSub.2.2.1, hSub.2.2.2.2.2.2⟩

/-- **UNCONDITIONAL MATCHER / CPI FOREIGN-ACCOUNT ISOLATION (`cpiCallMatcher_foreign_isolation_derived`)**:
    Quantified over ALL `s.cpiHandler` (even completely adversarial external matchers!), proves
    that `sysInvokeSignedC` preserves caller `stackSp`/`slot`/`cpiHandler`, every caller stack
    byte `< STACK_MEM_HI`, AND every byte of every foreign-owned or read-only account! -/
theorem cpiCallMatcher_foreign_isolation_derived
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s') :
    s'.stackSp = s.stackSp ∧
    s'.slot = s.slot ∧
    s'.cpiHandler = s.cpiHandler ∧
    (∀ x : UInt64,
      (∀ info ∈ (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
                  s.callerProgramId s.txDataAllocated).infos,
        cpiMetaAllowsWrite s.mem
          (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
            s.callerProgramId s.txDataAllocated) info = true →
        ¬ (x - info.lamportsPtr < 8) ∧
        (memEq32 s.mem info.ownerPtr
          (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
            s.callerProgramId s.txDataAllocated).progKeyPtr = false ∨
         (info.dataLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE ∧
          ¬ (x - info.ownerPtr < 32) ∧
          ¬ (x - (info.infoPtr + 16) < 8) ∧
          ¬ (x - (info.lamportsPtr + 8) < 8) ∧
          ¬ (x - info.dataPtr < info.dataLen + MAX_PERMITTED_DATA_INCREASE)))) →
      s'.mem x = s.mem x) := by
  have hMeta := sysInvokeSignedC_preserves_caller_meta ixPtr infosPtr infosLen seedsPtr seedsLen s s' rc hstep
  exact ⟨hMeta.1, hMeta.2.1, hMeta.2.2.2.2.2.2.2.2,
    fun x hx => sysInvokeSignedC_preserves_foreign_account_data ixPtr infosPtr infosLen seedsPtr seedsLen s s' rc hstep x hx⟩

/-! ===========================================================================
    SECTION 3: OP 23 (`handleTradeCpi`) REJECTION UNDER `defaultCpiHandler`
    =========================================================================== -/

private theorem checkDistinctMarketIdLoop_pure :
    ∀ (n : Nat) (mktArr mid j cnt : UInt64) (s s' : SvmState),
      cnt.toNat - j.toNat ≤ n →
      Program.checkDistinctMarketIdLoop mktArr mid j cnt s = .ok () s' → s' = s
  | 0, mktArr, mid, j, cnt, s, s', hle, h => by
    unfold Program.checkDistinctMarketIdLoop at h
    split at h
    · next hlt => have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    · cases h; rfl
  | n + 1, mktArr, mid, j, cnt, s, s', hle, h => by
    unfold Program.checkDistinctMarketIdLoop at h
    split at h
    · next hlt =>
      have hltN := UInt64.lt_iff_toNat_lt.mp hlt
      obtain ⟨_, s1, h1, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h1; subst s1
      obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h2; subst s2
      obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.require_ok_elim h3; subst s3
      have hj1 : (j + 1).toNat = j.toNat + 1 := u64_add_toNat_noWrap (by have := cnt.toNat_lt; have : (1 : UInt64).toNat = 1 := rfl; omega)
      exact checkDistinctMarketIdLoop_pure n mktArr mid (j + 1) cnt s s' (by omega) h
    · cases h; rfl

private theorem prepMatcherOffersLoop_preserves_reqHdr
    (n : Nat) (curMkt ctxBuf reqBuf mktArr i : UInt64) (s s' : SvmState) (ret : Ptr)
    (hle : MAX_LEGS.toNat - i.toNat ≤ n)
    (hCR : ctxBuf.toNat + 56 = reqBuf.toNat)
    (hRM : reqBuf.toNat + 416 = mktArr.toNat)
    (hMHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hMA : s.readU64 (ctxBuf + 24) = mktArr)
    (hRB : s.readU64 (ctxBuf + 32) = reqBuf)
    (h : Program.prepMatcherOffersLoop curMkt ctxBuf i s = .ok ret s') :
    s'.cpiHandler = s.cpiHandler ∧
    s'.stackSp = s.stackSp ∧
    (∀ x : UInt64, (inSpanNat ctxBuf 56 x ∨ inSpanNat reqBuf 4 x) → s'.mem x = s.mem x) := by
  induction n generalizing curMkt i s with
  | zero =>
    unfold Program.prepMatcherOffersLoop at h
    split at h
    · next hlt => have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    · cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    unfold Program.prepMatcherOffersLoop at h
    split at h
    · next hlt =>
      have hlt8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hlt
      have hStHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      obtain ⟨k, s1, h1, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h1; subst s1
      by_cases hik : i < k
      · simp only [hik, ↓reduceIte] at h
        obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h2; subst s2
        obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h3; subst s3
        obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h4; subst s4
        obtain ⟨mA, s5, h5, h⟩ := bind_ok_elim h; have ⟨hmA, _⟩ := UserSecurity.loadU64_ok_pure h5; subst s5
        obtain ⟨rB, s6, h6, h⟩ := bind_ok_elim h; have ⟨hrB, _⟩ := UserSecurity.loadU64_ok_pure h6; subst s6
        rw [hmA, hMA] at h; rw [hrB, hRB] at h
        obtain ⟨_, s7, h7, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.rawLoadU8_ok_pure h7; subst s7
        obtain ⟨_, s8, h8, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.require_ok_elim h8; subst s8
        obtain ⟨_, s9, h9, h⟩ := bind_ok_elim h; have _ := UserSecurity.requireWritable_ok_pure h9; subst s9
        obtain ⟨_, s10, h10, h⟩ := bind_ok_elim h; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h10; subst s10
        obtain ⟨_, s11, h11, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h11; subst s11
        obtain ⟨mid, s12, h12, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h12; subst s12
        obtain ⟨_, s13, h13, h⟩ := bind_ok_elim h; have hs13 := checkDistinctMarketIdLoop_pure i.toNat mktArr mid 0 i s s13 (by omega) h13; subst s13
        obtain ⟨_, w1, hw1, h⟩ := bind_ok_elim h; have hsw1 := UserSecurity.storeU64_ok_pure hw1
        obtain ⟨_, s14, h14, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h14; subst s14
        obtain ⟨_, s15, h15, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h15; subst s15
        obtain ⟨_, s16, h16, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h16; subst s16
        obtain ⟨_, s17, h17, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h17; subst s17
        obtain ⟨_, s18, h18, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.require_ok_elim h18; subst s18
        obtain ⟨_, s19, h19, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h19; subst s19
        obtain ⟨_, s20, h20, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h20; subst s20
        obtain ⟨_, s21, h21, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h21; subst s21
        obtain ⟨_, s22, h22, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h22; subst s22
        obtain ⟨_, w2, hw2, h⟩ := bind_ok_elim h; have hsw2 := UserSecurity.storeU8_ok_pure hw2
        obtain ⟨_, w3, hw3, h⟩ := bind_ok_elim h; have hsw3 := UserSecurity.storeU8_ok_pure hw3
        obtain ⟨_, w4, hw4, h⟩ := bind_ok_elim h; have hsw4 := UserSecurity.storeU8_ok_pure hw4
        obtain ⟨_, w5, hw5, h⟩ := bind_ok_elim h; have hsw5 := UserSecurity.storeU64_ok_pure hw5
        obtain ⟨_, w6, hw6, h⟩ := bind_ok_elim h; have hsw6 := UserSecurity.storeU64_ok_pure hw6
        obtain ⟨_, w7, hw7, h⟩ := bind_ok_elim h; have hsw7 := UserSecurity.storeU64_ok_pure hw7
        obtain ⟨_, s23, h23, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h23; subst s23
        obtain ⟨_, w8, hw8, h⟩ := bind_ok_elim h; have hsw8 := UserSecurity.storeU64_ok_pure hw8
        obtain ⟨_, s24, h24, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h24; subst s24
        obtain ⟨_, w9, hw9, h⟩ := bind_ok_elim h; have hsw9 := UserSecurity.storeU64_ok_pure hw9
        obtain ⟨nxt, s25, h25, h⟩ := bind_ok_elim h; have _ := UserSecurity.nextCursor_ok_pure h25; subst s25
        have hMOff : (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 := by
          have hm : (i * 8).toNat = i.toNat * 8 := by rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
          rw [u64_add_toNat_noWrap (by rw [hm]; omega), hm]
        have hROff : (reqBuf + 32 + i * 48).toNat = reqBuf.toNat + 32 + i.toNat * 48 := by
          have h32 : (reqBuf + 32).toNat = reqBuf.toNat + 32 := u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
          have hm : (i * 48).toNat = i.toNat * 48 := by rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
          rw [u64_add_toNat_noWrap (by rw [h32, hm]; omega), h32, hm]
        have hW8 : ∀ (st : SvmState) (p v x : UInt64), reqBuf.toNat + 32 ≤ p.toNat → p.toNat + 8 < 2 ^ 64 →
            (inSpanNat ctxBuf 56 x ∨ inSpanNat reqBuf 4 x) → (st.writeU64 p v).mem x = st.mem x := fun st p v x hp1 hp2 hx =>
          UserSecurity.mem_writeU64_outside_pure st p x v hp2 (by rcases hx with h1 | h2 <;> (unfold inSpanNat at *; omega))
        have hW1 : ∀ (st : SvmState) (p : UInt64) (v : UInt8) (x : UInt64), reqBuf.toNat + 32 ≤ p.toNat →
            (inSpanNat ctxBuf 56 x ∨ inSpanNat reqBuf 4 x) → (st.writeU8 p v).mem x = st.mem x := fun st p v x hp1 hx => by
          unfold SvmState.writeU8; dsimp only
          have hne : x ≠ p := fun hEq => by subst hEq; rcases hx with h1 | h2 <;> (unfold inSpanNat at *; omega)
          simp [hne]
        have hRAdd : ∀ (off : UInt64), off.toNat ≤ 40 → ((reqBuf + 32 + i * 48) + off).toNat = reqBuf.toNat + 32 + i.toNat * 48 + off.toNat := fun off hoff => by
          rw [u64_add_toNat_noWrap (by rw [hROff]; omega), hROff]
        have hStepMem : ∀ x, (inSpanNat ctxBuf 56 x ∨ inSpanNat reqBuf 4 x) → w9.mem x = s.mem x := fun x hx => by
          rw [hsw9, hW8 _ _ _ x (by rw [hRAdd 40 (by decide)]; omega) (by rw [hRAdd 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) hx,
              hsw8, hW8 _ _ _ x (by rw [hRAdd 32 (by decide)]; omega) (by rw [hRAdd 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) hx,
              hsw7, hW8 _ _ _ x (by rw [hRAdd 24 (by decide)]; omega) (by rw [hRAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega) hx,
              hsw6, hW8 _ _ _ x (by rw [hRAdd 16 (by decide)]; omega) (by rw [hRAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega) hx,
              hsw5, hW8 _ _ _ x (by rw [hRAdd 8 (by decide)]; omega) (by rw [hRAdd 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega) hx,
              hsw4, hW1 _ _ _ x (by rw [hRAdd 2 (by decide)]; omega) hx,
              hsw3, hW1 _ _ _ x (by rw [hRAdd 1 (by decide)]; omega) hx,
              hsw2, hW1 _ _ _ x (by rw [hRAdd 0 (by decide)]; omega) hx,
              hsw1, hW8 _ _ _ x (by rw [hMOff]; omega) (by rw [hMOff]; omega) hx]
        have hCpi9 : w9.cpiHandler = s.cpiHandler := by rw [hsw9, hsw8, hsw7, hsw6, hsw5, hsw4, hsw3, hsw2, hsw1]; rfl
        have hSp9 : w9.stackSp = s.stackSp := by rw [hsw9, hsw8, hsw7, hsw6, hsw5, hsw4, hsw3, hsw2, hsw1]; rfl
        have hCtxU64 : ∀ (off : UInt64), off.toNat + 8 ≤ 56 → w9.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off) := fun off hoff => by
          have hco := u64_add_toNat_noWrap (a := ctxBuf) (b := off) (by omega)
          exact readU64_eq_of_memEqRange (by rw [hco]; omega) fun x hx =>
            hStepMem x (Or.inl (by unfold inSpan at hx; unfold inSpanNat; rw [hco] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
        have hi1 : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)
        have ⟨hc, hsp, hmem⟩ := ih nxt (i + 1) w9
          (by have : MAX_LEGS.toNat = 8 := rfl; omega)
          ((hCtxU64 24 (by decide)).trans hMA) ((hCtxU64 32 (by decide)).trans hRB) h
        exact ⟨hc.trans hCpi9, hsp.trans hSp9, fun x hx => (hmem x hx).trans (hStepMem x hx)⟩
      · simp only [hik, ↓reduceIte] at h; cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-- **Op 23 (`handleTradeCpi`) REJECTION UNDER `defaultCpiHandler`**:
    Under Agave's `defaultCpiHandler` (which implements System Program & SPL Token v1, not
    custom external PropAMM matchers), `Program.handleTradeCpi` always fails because
    `reqBuf[0] = 2` and `reqBuf[1] = k8 ≥ 1`. -/
theorem op23_defaultCpi_fails {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    Program.handleTradeWithMatcher input s ≠ .ok () s' := by
  intro hCall
  unfold Program.handleTradeWithMatcher at hCall
  obtain ⟨⟨n, dex, ix, progId⟩, s0, h0, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨k8, s2, h2, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, hCall⟩ := bind_ok_elim hCall; have ⟨hkB, _⟩ := UserSecurity.require_ok_elim h3; subst s3
  have hk8Ne : k8 ≠ 0 := by
    have hk1 := ((Bool.and_eq_true _ _).mp hkB).1
    have hge : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hk1)
    intro h0; rw [h0] at hge; exact absurd hge (by decide)
  obtain ⟨_, s4, h4, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.require_ok_elim h4; subst s4
  obtain ⟨_, s5, h5, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.require_ok_elim h5; subst s5
  obtain ⟨_, s6, h6, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.nextCursor_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.nextCursor_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.nextCursor_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.nextCursor_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.nextCursor_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.nextCursor_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := perc_requireNonDup_ok h12; subst s12
  obtain ⟨_, s13, h13, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := perc_requireNonDup_ok h13; subst s13
  obtain ⟨_, s14, h14, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := perc_requireNonDup_ok h14; subst s14
  obtain ⟨_, s15, h15, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := perc_requireNonDup_ok h15; subst s15
  obtain ⟨_, s16, h16, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := perc_requireNonDup_ok h16; subst s16
  obtain ⟨_, s17, h17, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := perc_requireNonDup_ok h17; subst s17
  obtain ⟨_, s18, h18, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h18; subst s18
  obtain ⟨_, s19, h19, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.requireWritable_ok_pure h19; subst s19
  obtain ⟨_, s20, h20, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.requireWritable_ok_pure h20; subst s20
  obtain ⟨_, s21, h21, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.requireWritable_ok_pure h21; subst s21
  obtain ⟨_, s22, h22, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.requireWritable_ok_pure h22; subst s22
  obtain ⟨_, s23, h23, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.requireKeyNe_ok_pure h23; subst s23
  obtain ⟨_, s24, h24, hCall⟩ := bind_ok_elim hCall; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h24; subst s24
  obtain ⟨_, s25, h25, hCall⟩ := bind_ok_elim hCall; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h25; subst s25
  obtain ⟨_, s26, h26, hCall⟩ := bind_ok_elim hCall; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h26; subst s26
  obtain ⟨_, s27, h27, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h27; subst s27
  obtain ⟨_, s28, h28, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h28; subst s28
  obtain ⟨_, s29, h29, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h29; subst s29
  obtain ⟨_, s30, h30, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.pubkeyIsZero_ok_pure h30; subst s30
  obtain ⟨_, s31, h31, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.require_ok_elim h31; subst s31
  obtain ⟨_, s32, h32, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h32; subst s32
  obtain ⟨_, s33, h33, hCall⟩ := bind_ok_elim hCall
  have hs33 : s33 = s := by unfold AccountView.isExecutable at h33; obtain ⟨_, s33a, h33a, h33b⟩ := bind_ok_elim h33; have ⟨_, _⟩ := UserSecurity.rawLoadU8_ok_pure h33a; subst s33a; cases h33b; rfl
  subst s33
  obtain ⟨_, s34, h34, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.require_ok_elim h34; subst s34
  obtain ⟨_, s35, h35, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.requireKeyNe_ok_pure h35; subst s35
  obtain ⟨_, s36, h36, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h36; subst s36
  obtain ⟨_, s37, h37, hCall⟩ := bind_ok_elim hCall
  have hs37 : s37 = s := by unfold AccountView.dataLen at h37; exact (UserSecurity.rawLoadU64_ok_pure h37).2
  subst s37
  obtain ⟨_, s38, h38, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.require_ok_elim h38; subst s38
  obtain ⟨_, s39, h39, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h39; subst s39
  obtain ⟨curSlot, c0, hc0, hCall⟩ := bind_ok_elim hCall
  have hSpC0Hi : c0.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have ⟨hU, _⟩ := UserSecurity.getClockSlot_ok_accUnchanged (by omega) hSpHi hc0; exact Nat.le_trans hU.stackLe hSpHi
  have hSpC0Lo : 1800 ≤ c0.stackSp.toNat := by
    have := UserSecurity.stack_drop_getClockSlot (by omega) hc0; omega
  have hCpiC0 : c0.cpiHandler = defaultCpiHandler := by
    have hU := (UserSecurity.getClockSlot_ok_accUnchanged (by omega) hSpHi hc0).1; exact hU.cpiEq.trans hCpi
  obtain ⟨mktArr, a1, ha1, hCall⟩ := bind_ok_elim hCall
  have hA64 : ((64 : UInt64) + 7) &&& (18446744073709551608 : UInt64) = 64 := by decide
  have ⟨hMAEq, hsA1⟩ : mktArr = c0.stackSp - 64 ∧ a1 = { c0 with stackSp := c0.stackSp - 64 } := by
    unfold stackAlloc rawStackAlloc at ha1; dsimp only at ha1; rw [hA64] at ha1; cases ha1; exact ⟨rfl, rfl⟩
  subst hMAEq; subst hsA1
  obtain ⟨reqBuf, a2, ha2, hCall⟩ := bind_ok_elim hCall
  have hA416 : ((416 : UInt64) + 7) &&& (18446744073709551608 : UInt64) = 416 := by decide
  have ⟨hRBEq, hsA2⟩ : reqBuf = c0.stackSp - 64 - 416 ∧ a2 = { c0 with stackSp := c0.stackSp - 64 - 416 } := by
    unfold stackAlloc rawStackAlloc at ha2; dsimp only at ha2; rw [hA416] at ha2; cases ha2; exact ⟨rfl, rfl⟩
  subst hRBEq; subst hsA2
  obtain ⟨ctxBuf, a3, ha3, hCall⟩ := bind_ok_elim hCall
  have hA56 : ((56 : UInt64) + 7) &&& (18446744073709551608 : UInt64) = 56 := by decide
  have ⟨hCBEq, hsA3⟩ : ctxBuf = c0.stackSp - 64 - 416 - 56 ∧ a3 = { c0 with stackSp := c0.stackSp - 64 - 416 - 56 } := by
    unfold stackAlloc rawStackAlloc at ha3; dsimp only at ha3; rw [hA56] at ha3; cases ha3; exact ⟨rfl, rfl⟩
  subst hCBEq; subst hsA3
  have hStHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h64N : (64 : UInt64).toNat = 64 := rfl
  have h416N : (416 : UInt64).toNat = 416 := rfl
  have h56N : (56 : UInt64).toNat = 56 := rfl
  have hMA_nat : (c0.stackSp - 64).toNat = c0.stackSp.toNat - 64 := u64_sub_toNat_noWrap (by omega)
  have hRB_nat : (c0.stackSp - 64 - 416).toNat = c0.stackSp.toNat - 480 := by
    rw [u64_sub_toNat_noWrap (by rw [hMA_nat]; omega), hMA_nat, h416N]; omega
  have hCB_nat : (c0.stackSp - 64 - 416 - 56).toNat = c0.stackSp.toNat - 536 := by
    rw [u64_sub_toNat_noWrap (by rw [hRB_nat]; omega), hRB_nat, h56N]; omega
  obtain ⟨_, b1, hb1, hCall⟩ := bind_ok_elim hCall; have hsb1 := UserSecurity.storeU8_ok_pure hb1
  obtain ⟨_, b2, hb2, hCall⟩ := bind_ok_elim hCall; have hsb2 := UserSecurity.storeU8_ok_pure hb2
  obtain ⟨_, b2a, hb2a, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb2a; subst b2a
  obtain ⟨_, b3, hb3, hCall⟩ := bind_ok_elim hCall; have hsb3 := UserSecurity.storeU64_ok_pure hb3
  obtain ⟨_, b4, hb4, hCall⟩ := bind_ok_elim hCall; have hsb4 := UserSecurity.storeU64_ok_pure hb4
  obtain ⟨_, b5, hb5, hCall⟩ := bind_ok_elim hCall; have hsb5 := UserSecurity.storeU64_ok_pure hb5
  obtain ⟨_, b6, hb6, hCall⟩ := bind_ok_elim hCall; have hsb6 := UserSecurity.storeU64_ok_pure hb6
  obtain ⟨_, b7, hb7, hCall⟩ := bind_ok_elim hCall; have hsb7 := UserSecurity.storeU64_ok_pure hb7
  obtain ⟨_, b8, hb8, hCall⟩ := bind_ok_elim hCall; have hsb8 := UserSecurity.storeU64_ok_pure hb8
  obtain ⟨_, b9, hb9, hCall⟩ := bind_ok_elim hCall; have hsb9 := UserSecurity.storeU64_ok_pure hb9
  obtain ⟨_, b10, hb10, hCall⟩ := bind_ok_elim hCall; have hsb10 := UserSecurity.storeU64_ok_pure hb10
  obtain ⟨_, b11, hb11, hCall⟩ := bind_ok_elim hCall; have hsb11 := UserSecurity.storeU64_ok_pure hb11
  obtain ⟨_, b12, hb12, hCall⟩ := bind_ok_elim hCall; have hsb12 := UserSecurity.storeU64_ok_pure hb12
  let mktA := c0.stackSp - 64; let reqB := c0.stackSp - 64 - 416; let ctxB := c0.stackSp - 64 - 416 - 56
  have hMAN : mktA.toNat = c0.stackSp.toNat - 64 := hMA_nat
  have hRBN : reqB.toNat = c0.stackSp.toNat - 480 := hRB_nat
  have hCBN : ctxB.toNat = c0.stackSp.toNat - 536 := hCB_nat
  have hCAdd : ∀ (off : UInt64), off.toNat ≤ 48 → (ctxB + off).toNat = ctxB.toNat + off.toNat := fun off hoff =>
    u64_add_toNat_noWrap (by omega)
  have hRAdd : ∀ (off : UInt64), off.toNat ≤ 24 → (reqB + off).toNat = reqB.toNat + off.toNat := fun off hoff =>
    u64_add_toNat_noWrap (by omega)
  have hOut64 : ∀ (st : SvmState) (p v x : UInt64), p.toNat + 8 < 2 ^ 64 →
      (x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) → (st.writeU64 p v).mem x = st.mem x := fun st p v x hp hd =>
    UserSecurity.mem_writeU64_outside_pure st p x v hp (by omega)
  have hB12_0 : b12.mem reqB = 2 := by
    have hD : ∀ (p : UInt64), p.toNat + 8 < 2 ^ 64 → (reqB.toNat < p.toNat ∨ p.toNat + 8 ≤ reqB.toNat) →
        ∀ (st : SvmState) (v : UInt64), (st.writeU64 p v).mem reqB = st.mem reqB := fun p hp hd st v => hOut64 st p v reqB hp hd
    rw [hsb12, hD _ (by rw [hCAdd 48 (by decide)]; have : (48 : UInt64).toNat = 48 := rfl; omega) (Or.inr (by rw [hCAdd 48 (by decide)]; have : (48 : UInt64).toNat = 48 := rfl; omega)),
        hsb11, hD _ (by rw [hCAdd 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) (Or.inr (by rw [hCAdd 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega)),
        hsb10, hD _ (by rw [hCAdd 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) (Or.inr (by rw [hCAdd 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega)),
        hsb9, hD _ (by rw [hCAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega) (Or.inr (by rw [hCAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega)),
        hsb8, hD _ (by rw [hCAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega) (Or.inr (by rw [hCAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega)),
        hsb7, hD _ (by rw [hCAdd 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega) (Or.inr (by rw [hCAdd 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega)),
        hsb6, hD _ (by rw [hCAdd 0 (by decide)]; have : (0 : UInt64).toNat = 0 := rfl; omega) (Or.inr (by rw [hCAdd 0 (by decide)]; have : (0 : UInt64).toNat = 0 := rfl; omega)),
        hsb5, hD _ (by rw [hRAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega) (Or.inl (by rw [hRAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega)),
        hsb4, hD _ (by rw [hRAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega) (Or.inl (by rw [hRAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega)),
        hsb3, hD _ (by rw [hRAdd 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega) (Or.inl (by rw [hRAdd 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega))]
    rw [hsb2]; unfold SvmState.writeU8; dsimp only
    have hne : reqB ≠ reqB + 1 := fun hEq => by have h1 := congrArg UInt64.toNat hEq; rw [hRAdd 1 (by decide)] at h1; have : (1 : UInt64).toNat = 1 := rfl; omega
    have hne' : (reqB == c0.stackSp - 64 - 416 + 1) = false := beq_false_of_ne hne
    rw [hne']; simp only [Bool.false_eq_true, ↓reduceIte, hsb1]; unfold SvmState.writeU8; dsimp only
    have h0 : (reqB == c0.stackSp - 64 - 416 + 0) = true := beq_iff_eq.mpr (u64_add_0 _).symm
    rw [h0]; rfl
  have hB12_1 : b12.mem (reqB + 1) = k8 := by
    have h1N := hRAdd 1 (by decide)
    have h1V : (1 : UInt64).toNat = 1 := rfl
    have hD : ∀ (p : UInt64), p.toNat + 8 < 2 ^ 64 → ((reqB + 1).toNat < p.toNat ∨ p.toNat + 8 ≤ (reqB + 1).toNat) →
        ∀ (st : SvmState) (v : UInt64), (st.writeU64 p v).mem (reqB + 1) = st.mem (reqB + 1) := fun p hp hd st v => hOut64 st p v (reqB + 1) hp hd
    rw [hsb12, hD _ (by rw [hCAdd 48 (by decide)]; have : (48 : UInt64).toNat = 48 := rfl; omega) (Or.inr (by rw [hCAdd 48 (by decide)]; have : (48 : UInt64).toNat = 48 := rfl; omega)),
        hsb11, hD _ (by rw [hCAdd 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) (Or.inr (by rw [hCAdd 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega)),
        hsb10, hD _ (by rw [hCAdd 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) (Or.inr (by rw [hCAdd 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega)),
        hsb9, hD _ (by rw [hCAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega) (Or.inr (by rw [hCAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega)),
        hsb8, hD _ (by rw [hCAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega) (Or.inr (by rw [hCAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega)),
        hsb7, hD _ (by rw [hCAdd 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega) (Or.inr (by rw [hCAdd 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega)),
        hsb6, hD _ (by rw [hCAdd 0 (by decide)]; have : (0 : UInt64).toNat = 0 := rfl; omega) (Or.inr (by rw [hCAdd 0 (by decide)]; have : (0 : UInt64).toNat = 0 := rfl; omega)),
        hsb5, hD _ (by rw [hRAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega) (Or.inl (by rw [hRAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega)),
        hsb4, hD _ (by rw [hRAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega) (Or.inl (by rw [hRAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega)),
        hsb3, hD _ (by rw [hRAdd 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega) (Or.inl (by rw [hRAdd 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega))]
    rw [hsb2]; unfold SvmState.writeU8; dsimp only
    have h1 : (reqB + 1 == c0.stackSp - 64 - 416 + 1) = true := beq_iff_eq.mpr rfl
    rw [h1]; rfl
  have hB12_MA : b12.readU64 (ctxB + 24) = mktA := by
    have h24 := hCAdd 24 (by decide)
    have hEq : b12.readU64 (ctxB + 24) = b9.readU64 (ctxB + 24) :=
      readU64_eq_of_memEqRange (by rw [h24]; have : (24 : UInt64).toNat = 24 := rfl; omega) fun x hx => by
        unfold inSpan at hx; rw [h24] at hx; have : (24 : UInt64).toNat = 24 := rfl; have : (8 : UInt64).toNat = 8 := rfl
        rw [hsb12, hOut64 _ _ _ x (by rw [hCAdd 48 (by decide)]; have : (48 : UInt64).toNat = 48 := rfl; omega) (Or.inl (by rw [hCAdd 48 (by decide)]; have : (48 : UInt64).toNat = 48 := rfl; omega)),
            hsb11, hOut64 _ _ _ x (by rw [hCAdd 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) (Or.inl (by rw [hCAdd 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega)),
            hsb10, hOut64 _ _ _ x (by rw [hCAdd 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) (Or.inl (by rw [hCAdd 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega))]
    rw [hEq, hsb9, SvmState.readU64_writeU64_same]
  have hB12_RB : b12.readU64 (ctxB + 32) = reqB := by
    have h32 := hCAdd 32 (by decide)
    have hEq : b12.readU64 (ctxB + 32) = b10.readU64 (ctxB + 32) :=
      readU64_eq_of_memEqRange (by rw [h32]; have : (32 : UInt64).toNat = 32 := rfl; omega) fun x hx => by
        unfold inSpan at hx; rw [h32] at hx; have : (32 : UInt64).toNat = 32 := rfl; have : (8 : UInt64).toNat = 8 := rfl
        rw [hsb12, hOut64 _ _ _ x (by rw [hCAdd 48 (by decide)]; have : (48 : UInt64).toNat = 48 := rfl; omega) (Or.inl (by rw [hCAdd 48 (by decide)]; have : (48 : UInt64).toNat = 48 := rfl; omega)),
            hsb11, hOut64 _ _ _ x (by rw [hCAdd 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) (Or.inl (by rw [hCAdd 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega))]
    rw [hEq, hsb10, SvmState.readU64_writeU64_same]
  have hCpi12 : b12.cpiHandler = defaultCpiHandler := by
    rw [hsb12, hsb11, hsb10, hsb9, hsb8, hsb7, hsb6, hsb5, hsb4, hsb3, hsb2, hsb1]; exact hCpiC0
  have hSp12 : b12.stackSp = ctxB := by
    rw [hsb12, hsb11, hsb10, hsb9, hsb8, hsb7, hsb6, hsb5, hsb4, hsb3, hsb2, hsb1]; rfl
  obtain ⟨afterMkts, sLoop, hLoop, hCall⟩ := bind_ok_elim hCall
  have ⟨hCpiL, hSpL, hMemL⟩ := prepMatcherOffersLoop_preserves_reqHdr 8 _ ctxB reqB mktA 0 b12 sLoop afterMkts
    (by decide) (by omega) (by omega) (by omega) hB12_MA hB12_RB hLoop
  have hSpLEq : sLoop.stackSp = ctxB := hSpL.trans hSp12
  have hCpiLEq : sLoop.cpiHandler = defaultCpiHandler := hCpiL.trans hCpi12
  have hB0L : sLoop.mem reqB = 2 := (hMemL reqB (Or.inr (by unfold inSpanNat; omega))).trans hB12_0
  have hB1L : sLoop.mem (reqB + 1) ≠ 0 := by
    rw [hMemL (reqB + 1) (Or.inr (by unfold inSpanNat; rw [hRAdd 1 (by decide)]; have : (1 : UInt64).toNat = 1 := rfl; omega)), hB12_1]
    exact hk8Ne
  have hSub256 : (sLoop.stackSp - 256).toNat = ctxB.toNat - 256 := by
    rw [hSpLEq, u64_sub_toNat_noWrap (by have : (256 : UInt64).toNat = 256 := rfl; omega)]; rfl
  have hReqDisj : ∀ x : UInt64, inSpanNat (sLoop.stackSp - 256) 256 x → ¬ inSpanNat reqB 4 x := fun x h1 h2 => by
    unfold inSpanNat at h1 h2; rw [hSub256] at h1; omega
  by_cases hn7 : n >= 7 + k8.toUInt64
  · simp only [hn7, ↓reduceIte] at hCall
    obtain ⟨_, q1, hq1, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.rawLoadU8_ok_pure hq1; subst q1
    obtain ⟨_, q2, hq2, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.require_ok_elim hq2; subst q2
    obtain ⟨_, q3, hq3, _⟩ := bind_ok_elim hCall
    exact defaultCpi_cpiCallMatcher_fails_of_op23 _ _ _ _ reqB _ sLoop q3 hCpiLEq
      (by rw [hSpLEq]; dsimp only [ctxB]; omega) (by rw [hSpLEq]; dsimp only [ctxB]; omega)
      hReqDisj (by dsimp only [reqB]; omega) hB0L hB1L hq3
  · simp only [hn7, ↓reduceIte] at hCall
    obtain ⟨_, q3, hq3, _⟩ := bind_ok_elim hCall
    exact defaultCpi_cpiCallMatcher_fails_of_op23 _ _ _ _ reqB _ sLoop q3 hCpiLEq
      (by rw [hSpLEq]; dsimp only [ctxB]; omega) (by rw [hSpLEq]; dsimp only [ctxB]; omega)
      hReqDisj (by dsimp only [reqB]; omega) hB0L hB1L hq3

/-! ===========================================================================
    SECTION 4: ALL 24 COMPILED OPCODES OF `Program.dispatch` DISCHARGED!
               (`targetTx_preserves_chain_invariants` — ZERO `hTargetCommit`!)
    =========================================================================== -/

/-- **COMPLETE 24-OPCODE `targetTx` DISCHARGE (`targetTx_preserves_chain_invariants`)**:
    For ANY transaction `Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost`
    under Agave's real `defaultCpiHandler` (ZERO assumed CPI laws, ZERO `hTargetCommit`!) where
    honest user `u ∉ signers`, EVERY ONE of the 24 opcodes (`0..23` + `≥ 24`) preserves
    `ChainWatchInv` (T1 conservation + vault backing, T3 idle user + monotone capital, T4 market
    `maxFrontBps = 0` + monotone per-share NAV, T4 receipt exact share count, `rewardBps ≤ 10000`)! -/
theorem targetTx_preserves_chain_invariants
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop}
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hNotSig : u ∉ signers)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hPosShares : 0 < chainMktTotalInsShares (commitTx c metas signers sPost) mKey)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  unfold Program.dispatch at hDisp
  obtain ⟨⟨_, _, ixS, _⟩, s0, h0, k0⟩ := bind_ok_elim hDisp
  have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨op, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
  by_cases c0 : (op == IxOp.initDex) = true
  · simp only [c0, ↓reduceIte] at k2; exact targetTx_op0_ok df c metas signers ix sPost hB hInv k2
  simp only [c0, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c1 : (op == IxOp.updateCreateFee) = true
  · simp only [c1, ↓reduceIte] at k2; unfold Program.handleUpdateCreateFee at k2; cases k2
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c2 : (op == IxOp.createMarket) = true
  · simp only [c2, ↓reduceIte] at k2; exact targetTx_op2_ok df tcb c metas signers ix sPost hSign hB hInv k2
  simp only [c2, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c3 : (op == IxOp.updateMarketAuth) = true
  · simp only [c3, ↓reduceIte] at k2; unfold Program.handleUpdateMarketAuth at k2; cases k2
  simp only [c3, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c4 : (op == IxOp.updateOracle) = true
  · simp only [c4, ↓reduceIte] at k2; exact targetTx_op4_ok df c metas signers ix sPost hB hInv k2
  simp only [c4, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c5 : (op == IxOp.initPortfolio) = true
  · simp only [c5, ↓reduceIte] at k2; exact targetTx_op5_ok df c metas signers ix sPost hB hInv k2
  simp only [c5, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c6 : (op == IxOp.depositCollateral) = true
  · simp only [c6, ↓reduceIte] at k2; exact targetTx_op6_ok df tcb c metas signers ix sPost hSign hB hInv k2
  simp only [c6, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c7 : (op == IxOp.withdrawCollateral) = true
  · simp only [c7, ↓reduceIte] at k2; exact targetTx_op7_ok df tcb c metas signers ix sPost hNotSig hSign hB hInv k2
  simp only [c7, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c8 : (op == IxOp.depositInsurance) = true
  · simp only [c8, ↓reduceIte] at k2; exact targetTx_op8_ok df tcb c metas signers ix sPost hNotSig hSign hB hInv k2
  simp only [c8, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c9 : (op == IxOp.withdrawInsurance) = true
  · simp only [c9, ↓reduceIte] at k2; exact targetTx_op9_ok df tcb c metas signers ix sPost hNotSig hSign hB hInv hPosShares k2
  simp only [c9, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c10 : (op == IxOp.refreshLeg) = true
  · simp only [c10, ↓reduceIte] at k2; exact targetTx_op10_ok df c metas signers ix sPost hB hInv k2
  simp only [c10, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c11 : (op == IxOp.trade) = true
  · simp only [c11, ↓reduceIte] at k2; exact targetTx_op11_ok df c metas signers ix sPost hNotSig hB hInv k2
  simp only [c11, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c12 : (op == IxOp.liquidate) = true
  · simp only [c12, ↓reduceIte] at k2; exact targetTx_op12_ok df tcb c metas signers ix sPost hNotSig hSign hB hInv k2
  simp only [c12, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c13 : (op == IxOp.clearDeadLeg) = true
  · simp only [c13, ↓reduceIte] at k2; exact targetTx_op13_ok df c metas signers ix sPost hB hInv k2
  simp only [c13, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c14 : (op == IxOp.startWindDown) = true
  · simp only [c14, ↓reduceIte] at k2; exact targetTx_op14_ok df c metas signers ix sPost hB hInv k2
  simp only [c14, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c15 : (op == IxOp.forceClosePair) = true
  · simp only [c15, ↓reduceIte] at k2; exact targetTx_op15_ok df c metas signers ix sPost hB hInv k2
  simp only [c15, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c16 : (op == IxOp.resolveMarket) = true
  · simp only [c16, ↓reduceIte] at k2; exact targetTx_op16_ok df c metas signers ix sPost hB hInv k2
  simp only [c16, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c17 : (op == IxOp.claimResolved) = true
  · simp only [c17, ↓reduceIte] at k2; exact targetTx_op17_ok df c metas signers ix sPost hB hInv k2
  simp only [c17, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c18 : (op == IxOp.tombstoneMarket) = true
  · simp only [c18, ↓reduceIte] at k2; exact targetTx_op18_ok df c metas signers ix sPost hB hInv k2
  simp only [c18, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c19 : (op == IxOp.closeAccount) = true
  · simp only [c19, ↓reduceIte] at k2; exact targetTx_op19_ok df c metas signers ix sPost hNotSig hB hInv k2
  simp only [c19, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c20 : (op == IxOp.sweepSurplus) = true
  · simp only [c20, ↓reduceIte] at k2; exact targetTx_op20_ok df tcb c metas signers ix sPost hSign hB hInv k2
  simp only [c20, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c21 : (op == IxOp.claimReward) = true
  · simp only [c21, ↓reduceIte] at k2; exact targetTx_op21_ok df tcb c metas signers ix sPost hSign hB hInv k2
  simp only [c21, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c22 : (op == IxOp.setPortfolioMatcher) = true
  · simp only [c22, ↓reduceIte] at k2; exact targetTx_op22_ok df c metas signers ix sPost hNotSig hB hInv k2
  simp only [c22, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases c23 : (op == IxOp.tradeWithMatcher) = true
  · simp only [c23, ↓reduceIte] at k2
    exact absurd k2 (op23_defaultCpi_fails hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide))
  simp only [c23, Bool.false_eq_true, ↓reduceIte] at k2
  cases k2

/-! ===========================================================================
    SECTION 5: UNCONDITIONAL `tick` & `externalTx` PRESERVATION
               + ZERO-`hTargetCommit` MULTI-TX `PercolatorAgavePosSharesTrace`!
    =========================================================================== -/

/-- **UNCONDITIONAL `externalTx` PRESERVATION OF FULL `ChainWatchInv`**:
    Under ANY `ChainStep.externalTx` (with SPL Token v1 `splIsNative` immutability on the
    initialized USDC vault, allowing arbitrary external programs, unsolicited SPL donations,
    and non-decreasing lamport credits to `df.percProgId`-owned accounts!):
    preserves T1 (`ChainDexConserved`), T3 (`ChainIdleUserOk` + exact capital), T4Ins
    (`ChainMktInsOk` + exact `I_m`/`S_m`), T4InsReceipt (`ChainInsReceiptOk` + exact `shares`),
    and `ChainDexMktRewBpsLe`! -/
theorem percolator_chainStep_external_preserves_all
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop} {u pKey mKey rKey : Pubkey} {c c' : Chain}
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hProgOwned : ∀ k a, c.accts k = some a → a.owner = df.percProgId →
      ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧
        c'.accts k = some { a with lamports := lam' })
    (hNoFakeProg : ∀ k a', (∀ a, c.accts k = some a → a.owner ≠ df.percProgId) →
      c'.accts k = some a' → a'.owner = df.percProgId →
      ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0)
    (hSplAuth : ∀ k a, c.accts k = some a →
      a.isInitSplTokenV1 →
      ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners a.splOwner →
      (a.splDelegateOpt = 0 ∨
        ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners a.splDelegate) →
      ∃ a', c'.accts k = some a' ∧
        a'.isInitSplTokenV1 ∧
        a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
        a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
        a'.splIsNative = a.splIsNative ∧
        a.splAmount.toNat ≤ a'.splAmount.toNat) :
    ChainStepOk df u pKey mKey rKey c c' := by
  obtain ⟨⟨dexAcct, vaultAcct, hVpEq, hDexEq, hVaultEq, hDexOwn, hDexSize, hDexMagic, hDexVault,
    hVaultInit, hVaultOwner, hVaultNoDel, hVaultNat, hFiveSum, hVaultBacked⟩,
    ⟨pflAcct, hPflEq, hPflOwn, hPflSize, hPflMagic, hPflDex, hPflOwner, hNoDel, hIdleLegs⟩,
    ⟨mktAcct, hMktEq, hMktOwn, hMktSize, hMktMagic, hMktDex, hMktSt, hMfb0, hInsPos, hShPos⟩,
    ⟨recAcct, hRecEq, hRecOwn, hRecSize, hRecMagic, hRecOwner, hRecMkt⟩,
    hRew0⟩ := hInv
  obtain ⟨lamD, _, hDex'⟩ := hProgOwned df.dexKey dexAcct hDexEq hDexOwn
  obtain ⟨lamP, _, hPfl'⟩ := hProgOwned pKey pflAcct hPflEq hPflOwn
  obtain ⟨lamM, _, hMkt'⟩ := hProgOwned mKey mktAcct hMktEq hMktOwn
  obtain ⟨lamR, _, hRec'⟩ := hProgOwned rKey recAcct hRecEq hRecOwn
  have hExtOwner : ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners vaultAcct.splOwner :=
    Or.inl ⟨by rw [hVaultOwner]; exact tcb.vaultPdaIsOffCurve, hVaultOwner⟩
  obtain ⟨v', hv', hVInit', _, hVOwn', hVDel', _, hVNat', hVBal'⟩ :=
    hSplAuth df.vaultTokKey vaultAcct hVaultEq hVaultInit hExtOwner (Or.inl hVaultNoDel)
  have hRew' : ChainDexMktRewBpsLe df c' := fun k a' hA' hOwn' hSz' hMag' => by
    cases hOld : c.accts k with
    | none =>
        have hZ := hNoFakeProg k a' (fun _ h => by rw [hOld] at h; cases h) hA' hOwn'
        have h0 : byteArrayReadU32 a'.data 0 = 0 := by
          unfold byteArrayReadU32
          rw [hZ 0 (by rw [hSz']; decide), hZ 1 (by rw [hSz']; decide),
              hZ 2 (by rw [hSz']; decide), hZ 3 (by rw [hSz']; decide)]; decide
        exact absurd (h0.symm.trans hMag') (by decide)
    | some a =>
        by_cases hOwn : a.owner = df.percProgId
        · obtain ⟨lam', _, hEq'⟩ := hProgOwned k a hOld hOwn
          rw [hEq'] at hA'; cases hA'
          exact hRew0 k a hOld hOwn hSz' hMag'
        · have hZ := hNoFakeProg k a' (fun a0 h0 => by rw [hOld] at h0; cases h0; exact hOwn) hA' hOwn'
          have h0 : byteArrayReadU32 a'.data 0 = 0 := by
            unfold byteArrayReadU32
            rw [hZ 0 (by rw [hSz']; decide), hZ 1 (by rw [hSz']; decide),
                hZ 2 (by rw [hSz']; decide), hZ 3 (by rw [hSz']; decide)]; decide
          exact absurd (h0.symm.trans hMag') (by decide)
  refine ⟨⟨⟨{ dexAcct with lamports := lamD }, v', hVpEq, hDex', hv',
              hDexOwn, hDexSize, hDexMagic, hDexVault,
              hVInit', hVOwn'.trans hVaultOwner, hVDel'.trans hVaultNoDel, hVNat'.trans hVaultNat,
              hFiveSum, Nat.le_trans hVaultBacked hVBal'⟩,
            ⟨{ pflAcct with lamports := lamP }, hPfl',
              hPflOwn, hPflSize, hPflMagic, hPflDex,
              hPflOwner, hNoDel, hIdleLegs⟩,
            ⟨{ mktAcct with lamports := lamM }, hMkt',
              hMktOwn, hMktSize, hMktMagic, hMktDex,
              hMktSt, hMfb0, hInsPos, hShPos⟩,
            ⟨{ recAcct with lamports := lamR }, hRec',
              hRecOwn, hRecSize, hRecMagic, hRecOwner, hRecMkt⟩,
            hRew'⟩,
          by unfold chainPflCapital Chain.acctOrEmpty; rw [hPflEq, hPfl']; exact Nat.le_refl _,
          by unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty; rw [hMktEq, hMkt']; exact Nat.le_refl _,
          by unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hRecEq, hRec']⟩

/-- **READ-ONLY ACCOUNT PRESERVATION ON `ChainStep.targetTx`**:
    For ANY `targetTx` against `Percolator.Program.dispatch`, any account `k` not marked writable
    in `metas` is byte-for-byte unchanged in `executeChainTxn` (whether `dispatch` succeeds or fails!). -/
theorem percolator_targetTx_readOnly_preserved
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) {k : Pubkey} (hRO : metaIsWritable metas k = false) :
    (executeChainTxn c df.percProgId Program.dispatch metas signers ix).accts k = c.accts k := by
  unfold executeChainTxn; dsimp only
  cases Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) with
  | err _ _ => rfl
  | ok u sPost => cases u; exact commitTx_readOnly_eq c metas signers sPost hRO

/-- **Agave-Bounded, Positive-Share Account-Database Step (`PercolatorAgaveStep`)**:
    Refines `PercolatorChainStep` by recording ONLY the Agave runtime serialization bounds
    (`AgaveTxBounds`), SPL Token v1 `splIsNative` immutability on initialized accounts during
    `externalTx`, and non-empty share pool (`0 < chainMktTotalInsShares c' mKey`) on `targetTx`.
    Embeds DIRECTLY into `PercolatorChainStep` via `PercolatorAgaveStep.toChainStep` with
    **ZERO `hTargetCommit`** and **ZERO assumed CPI laws**! -/
inductive PercolatorAgaveStep
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners : Pubkey → Prop) (mKey : Pubkey) : Chain → Chain → Prop where
  | tick {c c' : Chain}
      (hSlot : c.slot.toNat ≤ c'.slot.toNat)
      (hAccts : c'.accts = c.accts) :
      PercolatorAgaveStep df tcb allowedSigners mKey c c'
  | externalTx {c c' : Chain}
      (hProgOwned : ∀ k a, c.accts k = some a → a.owner = df.percProgId →
        ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧
          c'.accts k = some { a with lamports := lam' })
      (hNoFakeProg : ∀ k a', (∀ a, c.accts k = some a → a.owner ≠ df.percProgId) →
        c'.accts k = some a' → a'.owner = df.percProgId →
        ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0)
      (hSplAuth : ∀ k a, c.accts k = some a →
        a.isInitSplTokenV1 →
        ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners a.splOwner →
        (a.splDelegateOpt = 0 ∨
          ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners a.splDelegate) →
        ∃ a', c'.accts k = some a' ∧
          a'.isInitSplTokenV1 ∧
          a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
          a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
          a'.splIsNative = a.splIsNative ∧
          a.splAmount.toNat ≤ a'.splAmount.toNat)
      (hSlot : c.slot.toNat ≤ c'.slot.toNat) :
      PercolatorAgaveStep df tcb allowedSigners mKey c c'
  | targetTx {c : Chain} (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
      (hBounds : AgaveTxBounds c metas signers ix)
      (hPosShares : 0 < chainMktTotalInsShares (executeChainTxn c df.percProgId Program.dispatch metas signers ix) mKey) :
      PercolatorAgaveStep df tcb allowedSigners mKey c
        (executeChainTxn c df.percProgId Program.dispatch metas signers ix)

/-- Every `PercolatorAgaveStep` IS a `PercolatorChainStep` (`LeanSVM.Verify.ChainStep`)! -/
theorem PercolatorAgaveStep.toChainStep
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners : Pubkey → Prop} {mKey : Pubkey} {c c' : Chain}
    (h : PercolatorAgaveStep df tcb allowedSigners mKey c c') :
    PercolatorChainStep df tcb allowedSigners c c' := by
  cases h with
  | tick hSlot hAccts => exact ChainStep.tick hSlot hAccts
  | externalTx hProg hNoFake hSpl hSlot =>
      exact ChainStep.externalTx hProg
        (fun k a' hNone => hNoFake k a' (fun _ h => by rw [hNone] at h; cases h))
        (fun k a hA hI hO hD =>
          let ⟨a', h1, h2, h3, h4, h5, h6, _, h7⟩ := hSpl k a hA hI hO hD
          ⟨a', h1, h2, h3, h4, h5, h6, h7⟩)
        hSlot
  | targetTx metas signers ix hSign _ _ =>
      exact ChainStep.targetTx _ metas signers ix hSign

/-- Multi-transaction Account-Database trace of `PercolatorAgaveStep` transitions. -/
inductive PercolatorAgavePosSharesTrace
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners : Pubkey → Prop) (mKey : Pubkey) : Chain → Chain → Prop where
  | refl (c : Chain) : PercolatorAgavePosSharesTrace df tcb allowedSigners mKey c c
  | step {c₀ c₁ c₂ : Chain}
      (hTr : PercolatorAgavePosSharesTrace df tcb allowedSigners mKey c₀ c₁)
      (hStep : PercolatorAgaveStep df tcb allowedSigners mKey c₁ c₂) :
      PercolatorAgavePosSharesTrace df tcb allowedSigners mKey c₀ c₂

/-- Every `PercolatorAgavePosSharesTrace` embeds directly into `PercolatorChainTrace`! -/
theorem PercolatorAgavePosSharesTrace.toChainTrace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners : Pubkey → Prop} {mKey : Pubkey} {c₀ cₙ : Chain}
    (h : PercolatorAgavePosSharesTrace df tcb allowedSigners mKey c₀ cₙ) :
    PercolatorChainTrace df tcb allowedSigners c₀ cₙ := by
  induction h with
  | refl => exact ChainTrace.refl _
  | step _ hStep ih => exact ChainTrace.step ih hStep.toChainStep

/-- **MULTI-TX ACCOUNT-DATABASE `ChainTrace` PRESERVATION — ZERO `hTargetCommit`, ZERO ASSUMED CPI LAWS!**:
    Across ANY finite multi-transaction `PercolatorAgavePosSharesTrace` where honest user `u`
    is excluded from `allowedSigners` (`¬ allowedSigners u`), executing the REAL compiled
    24-opcode `Percolator.Program.dispatch` through `serializeTx` / `commitTx` under Agave's
    real `defaultCpiHandler` interleaved with arbitrary `tick` and `externalTx` steps:
      1. `ChainWatchInv df u pKey mKey rKey cₙ` holds (T1 conservation + SPL vault backing,
         T3 idle non-delegated user, T4 market `maxFrontBps = 0`, T4 receipt, `rewardBps ≤ 10000`),
      2. **Prize 3**: `chainPflCapital c₀ pKey ≤ chainPflCapital cₙ pKey`,
      3. **Prizes 1 & 2 (NAV)**: `I₀ * Sₙ ≤ Iₙ * S₀`,
      4. **Prizes 1 & 2 (Receipt Shares)**: `chainInsReceiptShares cₙ rKey = chainInsReceiptShares c₀ rKey`,
      5. **Prizes 1 & 2 (Combined Redemption Value)**:
         `(sh₀ * I₀) / S₀ ≤ (shₙ * Iₙ) / Sₙ`! -/
theorem percolator_chainTrace_preserves_t1_t3_t4
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop} {u pKey mKey rKey : Pubkey} {c₀ cₙ : Chain}
    (hNotAllowed : ¬ allowedSigners u)
    (hInv₀ : ChainWatchInv df u pKey mKey rKey c₀)
    (hTr : PercolatorAgavePosSharesTrace df tcb allowedSigners mKey c₀ cₙ) :
    ChainWatchInv df u pKey mKey rKey cₙ ∧
    chainPflCapital c₀ pKey ≤ chainPflCapital cₙ pKey ∧
    chainMktInsurance c₀ mKey * chainMktTotalInsShares cₙ mKey ≤
      chainMktInsurance cₙ mKey * chainMktTotalInsShares c₀ mKey ∧
    chainInsReceiptShares cₙ rKey = chainInsReceiptShares c₀ rKey ∧
    ((chainInsReceiptShares c₀ rKey * chainMktInsurance c₀ mKey) / chainMktTotalInsShares c₀ mKey ≤
     (chainInsReceiptShares cₙ rKey * chainMktInsurance cₙ mKey) / chainMktTotalInsShares cₙ mKey) := by
  have hShPosOf : ∀ {c : Chain}, ChainMktInsOk df mKey c → 0 < chainMktTotalInsShares c mKey := by
    intro c hM
    obtain ⟨mktAcct, hMktEq, _, _, _, _, _, _, _, hShPos⟩ := hM
    unfold chainMktTotalInsShares Chain.acctOrEmpty; rw [hMktEq]; exact hShPos
  induction hTr with
  | refl =>
      exact ⟨hInv₀, Nat.le_refl _, Nat.le_refl _, rfl, Nat.le_refl _⟩
  | @step c1 c2 _ hStep ih =>
      obtain ⟨hInv₁, hCap₀₁, hNav₀₁, hSh₀₁, _⟩ := ih
      have hStepOk : ChainStepOk df u pKey mKey rKey c1 c2 := by
        cases hStep with
        | tick _ hAccts =>
            obtain ⟨⟨dA, vA, hVpEq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩,
              ⟨pA, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩,
              ⟨mA, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9⟩,
              ⟨rA, hr1, hr2, hr3, hr4, hr5, hr6⟩,
              hRew1⟩ := hInv₁
            exact ⟨⟨⟨dA, vA, hVpEq, by rw [hAccts]; exact h1, by rw [hAccts]; exact h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩,
              ⟨pA, by rw [hAccts]; exact hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩,
              ⟨mA, by rw [hAccts]; exact hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9⟩,
              ⟨rA, by rw [hAccts]; exact hr1, hr2, hr3, hr4, hr5, hr6⟩,
              fun k a hA => hRew1 k a (by rw [← hAccts]; exact hA)⟩,
              by unfold chainPflCapital Chain.acctOrEmpty; rw [hAccts]; exact Nat.le_refl _,
              by unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty; rw [hAccts]; exact Nat.le_refl _,
              by unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hAccts]⟩
        | externalTx hProgOwned hNoNew hSplAuth _ =>
            exact percolator_chainStep_external_preserves_all df tcb hInv₁ hProgOwned hNoNew hSplAuth
        | targetTx metas signers ix hSign hBounds hPosShares =>
            unfold executeChainTxn at hPosShares ⊢; dsimp only at hPosShares ⊢
            cases hDisp : Program.dispatch ACC_MEM_LO (serializeTx c1 metas signers ix df.percProgId) with
            | err _ _ =>
                exact ⟨hInv₁, Nat.le_refl _, Nat.le_refl _, rfl⟩
            | ok v sPost =>
                cases v
                rw [hDisp] at hPosShares; dsimp only at hPosShares
                have hNotSig : u ∉ signers := fun hu => hNotAllowed (hSign u hu).1
                exact targetTx_preserves_chain_invariants df tcb c1 metas signers ix sPost
                  hNotSig hSign hBounds hInv₁ hPosShares hDisp
      obtain ⟨hInv₂, hCap₁₂, hNav₁₂, hSh₁₂⟩ := hStepOk
      have hNav₀₂ := T4Ins.nav_ratio_trans hNav₀₁ hNav₁₂ (hShPosOf hInv₁.2.2.1)
      have hSh₀₂ : chainInsReceiptShares c2 rKey = chainInsReceiptShares c₀ rKey := hSh₁₂.trans hSh₀₁
      refine ⟨hInv₂, Nat.le_trans hCap₀₁ hCap₁₂, hNav₀₂, hSh₀₂, ?_⟩
      rw [hSh₀₂]
      exact T4Ins.nav_ratio_redemption_monotone (chainInsReceiptShares c₀ rKey)
        (hShPosOf hInv₀.2.2.1) (hShPosOf hInv₂.2.2.1) hNav₀₂

end Percolator.Verify.ChainBridge
