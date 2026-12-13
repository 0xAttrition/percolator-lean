import Percolator.Core.Dispatch
import Percolator.Verify.TypedLiqMode1
import Percolator.Verify.TypedRewardFullTrace
import Percolator.Verify.TypedVaultSpecs
import Percolator.Verify.TypedRewardModuleSpecs
import LeanSVM.Verify.CpiStaging

/-!
Issue #126: owner pins at the handler and token-invocation boundaries.

Core results recover the selected accounts from each real parser, including liquidation and
trailing-market withdrawals. Companion Core CPIs use the dispatch theorem at their callee state.
The invocation results use the explicit authentic SPL/Token-2022 policy and the memory passed to
the token program. Classic-SPL conclusions follow from vault ownership, not canonical membership.
Reward initialization, StartEpoch and ClaimQuote expose their local guards. Settlement binds the
configured target accounts and uses initialized ownership on paths without a token invocation.
-/

namespace Percolator.Verify.TypedTokenOwnerPin

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.Verify.DoStep
open Percolator.Core Percolator.Core.Kernels

/-- Equality to the selected CPI program, including the mint and vault account headers. -/
def OwnerPin (s : SvmState) (mint vault tok : AccountView) : Prop :=
  accKey s tok = accOwner s mint ∧ accOwner s mint = accOwner s vault

/-- The common Core guard pins both owners, independently of the CPI implementation. -/
theorem checkDexVaultAndMint_ownerPin {d : Ptr} {mint vault tok : AccountView} {s t : SvmState}
    (run : checkDexVaultAndMint d mint vault tok s = .ok () t) :
    t = s ∧ OwnerPin s mint vault tok ∧
      (accKey s tok = splTokenProgId ∨ accKey s tok = splToken2022ProgId) := by
  unfold checkDexVaultAndMint checkTokenProg at run
  svm_symexec run
  exact ⟨hpost, ⟨hkey_2.symm, hkey_2.trans hkey_3.symm⟩,
    ((Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mp hcheckTokenOr2022ProgWithErr).2⟩

/-- Canonical membership alone is insufficient: classic SPL follows from the pinned owner. -/
theorem OwnerPin.classic {s : SvmState} {mint vault tok : AccountView}
    (pin : OwnerPin s mint vault tok) (classic : accOwner s vault = splTokenProgId) :
    accKey s tok = splTokenProgId :=
  pin.1.trans (pin.2.trans classic)

/-- Deposit account parsing and owner pins recovered from the actual successful Core handler. -/
theorem core_deposit_ownerPin {input : Ptr} {s t : SvmState}
    (run : VaultOps.handleDepositCollateral input s = .ok () t) :
    ∃ (dex pfl auth token mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) (parsed : SvmState),
      VaultOps.VaultTransferAccs.unpack input s = .ok (dex, pfl, auth, token, mint, vault, tok, ix, pid) parsed ∧
      OwnerPin parsed mint vault tok := by
  unfold VaultOps.handleDepositCollateral at run
  obtain ⟨⟨dex, pfl, auth, token, mint, vault, tok, ix, pid⟩, parsed, hparse, run⟩ :=
    (bind_ok_iff ..).mp run
  svm_symexec run 8 using [pubkeyIsZero]
  exact ⟨dex, pfl, auth, token, mint, vault, tok, ix, pid, parsed, hparse,
    (checkDexVaultAndMint_ownerPin hcheckDexVaultAndMint).2.1⟩

/-- Owner pins recovered from the successful Core depositInsurance handler. -/
theorem core_depositInsurance_ownerPin {input : Ptr} {s t : SvmState}
    (run : VaultOps.handleDepositInsurance input s = .ok () t) :
    ∃ (dex pfl auth token mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) (parsed : SvmState),
      VaultOps.VaultTransferAccs.unpack input s = .ok (dex, pfl, auth, token, mint, vault, tok, ix, pid) parsed ∧
      OwnerPin parsed mint vault tok := by
  unfold VaultOps.handleDepositInsurance at run
  obtain ⟨⟨dex, pfl, auth, token, mint, vault, tok, ix, pid⟩, parsed, hparse, run⟩ :=
    (bind_ok_iff ..).mp run
  svm_symexec run 10 using [pubkeyIsZero]
  exact ⟨dex, pfl, auth, token, mint, vault, tok, ix, pid, parsed, hparse,
    (checkDexVaultAndMint_ownerPin hcheckDexVaultAndMint).2.1⟩

/-- Owner pins recovered from the successful Core withdrawInsurance handler. -/
theorem core_withdrawInsurance_ownerPin {input : Ptr} {s t : SvmState}
    (run : VaultOps.handleWithdrawInsurance input s = .ok () t) :
    ∃ (dex pfl auth token mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) (parsed : SvmState),
      VaultOps.VaultTransferAccs.unpack input s = .ok (dex, pfl, auth, token, mint, vault, tok, ix, pid) parsed ∧
      OwnerPin parsed mint vault tok := by
  unfold VaultOps.handleWithdrawInsurance at run
  obtain ⟨⟨dex, pfl, auth, token, mint, vault, tok, ix, pid⟩, parsed, hparse, run⟩ :=
    (bind_ok_iff ..).mp run
  svm_symexec run 21 using [pubkeyIsZero]
  exact ⟨dex, pfl, auth, token, mint, vault, tok, ix, pid, parsed, hparse,
    (checkDexVaultAndMint_ownerPin hcheckDexVaultAndMint).2.1⟩

/-- Owner pins recovered from the successful Core depositBuffer handler. -/
theorem core_depositBuffer_ownerPin {input : Ptr} {s t : SvmState}
    (run : VaultOps.handleDepositBuffer input s = .ok () t) :
    ∃ (dex pfl auth token mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) (parsed : SvmState),
      VaultOps.VaultTransferAccs.unpack input s = .ok (dex, pfl, auth, token, mint, vault, tok, ix, pid) parsed ∧
      OwnerPin parsed mint vault tok := by
  unfold VaultOps.handleDepositBuffer at run
  obtain ⟨⟨dex, pfl, auth, token, mint, vault, tok, ix, pid⟩, parsed, hparse, run⟩ :=
    (bind_ok_iff ..).mp run
  svm_symexec run 10 using [pubkeyIsZero]
  exact ⟨dex, pfl, auth, token, mint, vault, tok, ix, pid, parsed, hparse,
    (checkDexVaultAndMint_ownerPin hcheckDexVaultAndMint).2.1⟩

/-- Owner pins recovered from the successful Core withdrawBuffer handler. -/
theorem core_withdrawBuffer_ownerPin {input : Ptr} {s t : SvmState}
    (run : VaultOps.handleWithdrawBuffer input s = .ok () t) :
    ∃ (dex pfl auth token mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) (parsed : SvmState),
      VaultOps.VaultTransferAccs.unpack input s = .ok (dex, pfl, auth, token, mint, vault, tok, ix, pid) parsed ∧
      OwnerPin parsed mint vault tok := by
  unfold VaultOps.handleWithdrawBuffer at run
  obtain ⟨⟨dex, pfl, auth, token, mint, vault, tok, ix, pid⟩, parsed, hparse, run⟩ :=
    (bind_ok_iff ..).mp run
  svm_symexec run 21 using [pubkeyIsZero]
  exact ⟨dex, pfl, auth, token, mint, vault, tok, ix, pid, parsed, hparse,
    (checkDexVaultAndMint_ownerPin hcheckDexVaultAndMint).2.1⟩

/-- Withdrawal recovers the pinned owners through the trailing-market parser. -/
theorem core_withdraw_ownerPin {input : Ptr} {s t : SvmState}
    (run : VaultOps.handleWithdrawCollateral input s = .ok () t) :
    ∃ (dex pfl auth token mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
      (trail count : UInt64) (parsed : SvmState),
      parseStrict7Trail input PErr.aliasedAccounts s =
        .ok (dex, pfl, auth, token, mint, vault, tok, trail, count, ix, pid) parsed ∧
      OwnerPin parsed mint vault tok := by
  unfold VaultOps.handleWithdrawCollateral at run
  obtain ⟨⟨dex, pfl, auth, token, mint, vault, tok, trail, count, ix, pid⟩, parsed, hparse, run⟩ :=
    (bind_ok_iff ..).mp run
  svm_symexec run 10 using [pubkeyIsZero]
  exact ⟨dex, pfl, auth, token, mint, vault, tok, ix, pid, trail, count, parsed, hparse,
    (checkDexVaultAndMint_ownerPin hcheckDexVaultAndMint).2.1⟩

/-- Reward claims pin the reordered mint and vault slots in their actual ABI. -/
theorem core_claimReward_ownerPin {input : Ptr} {s t : SvmState}
    (run : VaultOps.handleClaimReward input s = .ok () t) :
    ∃ (dex pfl auth token mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) (parsed : SvmState),
      VaultOps.RewardTransferAccs.unpack input s = .ok (dex, pfl, auth, mint, vault, token, tok, ix, pid) parsed ∧
      OwnerPin parsed mint vault tok := by
  unfold VaultOps.handleClaimReward at run
  obtain ⟨⟨dex, pfl, auth, mint, vault, token, tok, ix, pid⟩, parsed, hparse, run⟩ :=
    (bind_ok_iff ..).mp run
  svm_symexec run 10 using [pubkeyIsZero]
  exact ⟨dex, pfl, auth, token, mint, vault, tok, ix, pid, parsed, hparse,
    (checkDexVaultAndMint_ownerPin hcheckDexVaultAndMint).2.1⟩


/-- ClaimQuote checks both quote owners even when the payout is zero. -/
theorem reward_claimQuote_ownerPin {input : Ptr} {s t : SvmState}
    (run : RewardModule.handleClaimQuote input s = .ok () t) :
    ∃ (n : UInt64) (cfg ep rc bd au vault dst mint tok : AccountView)
      (ix : LeanSVM.ByteSlice) (pid : Ptr),
      parseIxOnly input s = .ok (n, cfg, ix, pid) s ∧
      AccountView.nextCursor cfg s = .ok ep s ∧ AccountView.nextCursor ep s = .ok rc s ∧
      AccountView.nextCursor rc s = .ok bd s ∧ AccountView.nextCursor bd s = .ok au s ∧
      AccountView.nextCursor au s = .ok vault s ∧ AccountView.nextCursor vault s = .ok dst s ∧
      AccountView.nextCursor dst s = .ok mint s ∧ AccountView.nextCursor mint s = .ok tok s ∧
      OwnerPin s mint vault tok := by
  unfold RewardModule.handleClaimQuote RewardModule.checkRewardCfg RewardModule.checkEpochAcc at run
  simp only [bind_assoc] at run
  svm_symexec run
  exact ⟨v.1, v.2.1, epochAcc, bidReceipt, bidder, rewAuthPda, quoteVault, bidderQuoteTok,
    quoteMint, quoteTokProg, v.2.2.1, v.2.2.2, hparse, hcursor, hcursor_1, hcursor_2,
    hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hkey.symm, hkey.trans hkey_1.symm⟩

/-- StartEpoch checks both quote owners even when no Core reward CPI is needed. -/
theorem reward_startEpoch_ownerPin {input : Ptr} {s t : SvmState}
    (run : RewardModule.handleStartEpoch input s = .ok () t) :
    ∃ (n : UInt64) (cfg ep dex mkt au mint dexVault vault tok prog : AccountView)
      (ix : LeanSVM.ByteSlice) (pid : Ptr),
      parseIxOnly input s = .ok (n, cfg, ix, pid) s ∧
      AccountView.nextCursor cfg s = .ok ep s ∧ AccountView.nextCursor ep s = .ok dex s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok au s ∧
      AccountView.nextCursor au s = .ok mint s ∧ AccountView.nextCursor mint s = .ok dexVault s ∧
      AccountView.nextCursor dexVault s = .ok vault s ∧ AccountView.nextCursor vault s = .ok tok s ∧
      AccountView.nextCursor tok s = .ok prog s ∧ OwnerPin s mint vault tok := by
  unfold RewardModule.handleStartEpoch RewardModule.checkRewardCfg at run
  simp only [bind_assoc] at run
  svm_symexec run
  exact ⟨v.1, v.2.1, epochAcc, dex, mkt, rewAuthPda, quoteMint, dexVault, quoteVault,
    quoteTokProg, percProg, v.2.2.1, v.2.2.2, hparse, hcursor, hcursor_1, hcursor_2,
    hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8,
    hkey.symm, hkey.trans hkey_1.symm⟩


/-- Liquidation checks the same mint/vault owners before either liquidation mode. -/
theorem core_liquidate_ownerPin {input : Ptr} {s t : SvmState}
    (run : TradeAndLiqOps.handleLiquidate input s = .ok () t) :
    ∃ (dex mkt pfl token mint vault tok : AccountView) (ix : LeanSVM.ByteSlice)
      (pid : Ptr) (parsed : SvmState),
      TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, pfl, token, mint, vault, tok, ix, pid) parsed ∧
      OwnerPin parsed mint vault tok := by
  unfold TradeAndLiqOps.handleLiquidate at run
  obtain ⟨accounts, hp, run⟩ := bind_pureM_ok (TypedLiqMode1.liqUnpack_pure input) run
  rcases accounts with ⟨dex, mkt, pfl, token, mint, vault, tok, ix, pid⟩
  dsimp only at run
  obtain ⟨_, _, run⟩ := bind_pureM_ok (PureM.numAccounts input) run
  obtain ⟨_, _, run⟩ := bind_pureM_ok (TypedLiqMode1.loadOptU8_pure _ _ _) run
  obtain ⟨_, run⟩ := SvmPeel.bind_require_ok run
  obtain ⟨_, _, run⟩ := bind_pureM_ok (TypedLiqMode1.loadOptU64_pure _ _ _) run
  obtain ⟨_, _, run⟩ := bind_pureM_ok (TypedLiqMode1.checkDMP_pure _ _ _ _) run
  obtain ⟨_, _, run⟩ := bind_pureM_ok (TypedLiqMode1.requireDexM_pure _ _ _) run
  obtain ⟨_, _, run⟩ := bind_pureM_ok (TypedLiqMode1.requireDexP_pure _ _ _) run
  obtain ⟨_, checked, _⟩ := bind_pureM_ok (TypedLiqMode1.vaultMint_pure _ _ _ _) run
  exact ⟨dex, mkt, pfl, token, mint, vault, tok, ix, pid, s, hp,
    (checkDexVaultAndMint_ownerPin checked).2.1⟩

/-- Initialization validates the vault account header before its token-data checks. -/
theorem initializedTokenAccount_owner {vault tok mint auth : AccountView} {s t : SvmState}
    (run : RewardModule.checkInitializedTokAcc vault tok mint auth s = .ok () t) :
    accOwner s vault = accKey s tok := by
  unfold RewardModule.checkInitializedTokAcc at run
  svm_symexec run
  exact hreq

private theorem skipChecks {a b : SolanaM Unit} {c : Prop} [Decidable c] {s t : SvmState}
    (h : (if c then a else b) s = .ok () t) (resume : a s = .ok () t → b s = .ok () t := by
      intro run
      repeat' first
        | exact run
        | svm_peel_fast_step run
        | obtain ⟨_, _, run⟩ := SvmPeel.bind_pureM_ok run) :
    b s = .ok () t :=
  (do_ite_ok_iff ..).mp h |>.elim (fun arm => resume arm.2) And.right

/-- Initialization pins quote custody and the effective target accounts, including ABI duplicates. -/
theorem reward_init_ownerPin {input : Ptr} {s t : SvmState}
    (run : RewardModule.handleInitReward input s = .ok () t) :
    ∃ (n : UInt64) (cfg admin prog dex mkt auth qm qv qt tm tv tt : AccountView)
      (ix : LeanSVM.ByteSlice) (pid : Ptr),
      parseIxOnly input s = .ok (n, cfg, ix, pid) s ∧
      AccountView.nextCursor cfg s = .ok admin s ∧ AccountView.nextCursor admin s = .ok prog s ∧
      AccountView.nextCursor prog s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok auth s ∧ AccountView.nextCursor auth s = .ok qm s ∧
      AccountView.nextCursor qm s = .ok qv s ∧ AccountView.nextCursor qv s = .ok qt s ∧
      AccountView.nextCursor qt s = .ok tm s ∧ AccountView.nextCursor tm s = .ok tv s ∧
      AccountView.nextCursor tv s = .ok tt s ∧ OwnerPin s qm qv qt ∧
      OwnerPin s (if s.readU8 tm = ABI.nonDupMarker then tm else qm) tv
        (if s.readU8 tt = ABI.nonDupMarker then tt else qt) := by
  unfold RewardModule.handleInitReward at run
  svm_symexec run
  replace run := skipChecks run
  svm_symexec run
  replace run := skipChecks run
  svm_symexec run
  replace run := skipChecks run
  svm_symexec run
  replace run := skipChecks run
  svm_symexec run
  have qvOwner := initializedTokenAccount_owner hcheckInitializedTokAcc
  have tvOwner := initializedTokenAccount_owner hcheckInitializedTokAcc_1
  exact ⟨n, cfg, mktAdmin, percProg, dex, mkt, rewAuthPda, quoteMint, quoteVault, quoteTokProg,
    targetMint, targetEscrow, targetTokProg, ix, progId, hparse, hcursor, hcursor_1, hcursor_2,
    hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, hcursor_9, hcursor_10,
    ⟨hreq_8.symm, hreq_8.trans qvOwner.symm⟩, hreq_10.symm, hreq_10.trans tvOwner.symm⟩


/-- An invocation-level pin uses the memory actually passed to the token program. -/
def InvocationOwnerPin (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (mint vault : CpiAccountInfo) : Prop :=
  readPubkey { mem := mem } inv.progKeyPtr = readPubkey { mem := mem } mint.ownerPtr ∧
    readPubkey { mem := mem } mint.ownerPtr = readPubkey { mem := mem } vault.ownerPtr

private theorem transfer22_ownerChecks {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo}
    (infos : inv.infos = [src, mint, dst, auth])
    (checks : Token2022Cpi.transferChecks mem inv src mint dst auth = true) :
    memEq32 mem src.ownerPtr inv.progKeyPtr = true ∧
      memEq32 mem mint.ownerPtr inv.progKeyPtr = true ∧
      memEq32 mem dst.ownerPtr inv.progKeyPtr = true := by
  simp only [Token2022Cpi.transferChecks, Bool.and_eq_true, and_assoc] at checks
  obtain ⟨_, _, _, _, layout, _, _, _, _, _, source, dest, _, _, _, _, _, _, _, _, _, _, mintOK, _, _, _⟩ := checks
  simp only [Token2022Cpi.layout, Bool.and_eq_true, and_assoc] at layout
  have valid := layout.1
  simp only [cpiAccountInfosValid, Bool.and_eq_true] at valid
  have pinned := (List.all_eq_true.mp valid.1) mint (by simp [infos])
  simp only [cpiAccountInfoPinned, Bool.and_eq_true, beq_iff_eq] at pinned
  unfold Token2022Cpi.mintOK at mintOK
  simp only [Bool.and_eq_true] at mintOK
  have guard := mintOK.2
  change (match Token2022.requireCollateralMint (mint.lamportsPtr - 72) (inv.progKeyPtr - 8)
      (mem (inv.dataPtr + 9)) true 1 1 1 1 { mem := mem } with
    | .ok _ _ => true
    | .err _ _ => false) = true at guard
  split at guard
  next value state mintRun =>
    cases value
    have owner := (Token2022Specs.requireCollateralMint_sound mintRun).2.1
    have hm : AccountView.ownerPtr (mint.lamportsPtr - 72) = mint.ownerPtr := by
      rw [pinned.1.2]
      apply UInt64.toBitVec_inj.mp
      change mint.lamportsPtr.toBitVec - 72 + 40 = mint.lamportsPtr.toBitVec - 32
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have hk : AccountView.keyPtr (inv.progKeyPtr - 8) = inv.progKeyPtr := by
      apply UInt64.toBitVec_inj.mp
      exact BitVec.sub_add_cancel inv.progKeyPtr.toBitVec 8
    change readPubkey { mem := mem } (AccountView.ownerPtr (mint.lamportsPtr - 72)) =
      readPubkey { mem := mem } (AccountView.keyPtr (inv.progKeyPtr - 8)) at owner
    rw [hm, hk] at owner
    exact ⟨source, (memEq32_iff_readPubkey { mem := mem } _ _).mpr owner, dest⟩
  next => cases guard

/-- Every successful checked SPL transfer in the authentic classic/2022 token model pins all
three account owners. This applies equally to direct Core transfers and companion CPIs, including
SettleEpoch's native-token sink transfer. The equality is at invocation time, not after commit. -/
theorem core_and_companion_spl_transfer_ownerPin
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {src mint dst auth : CpiAccountInfo}
    (canonical : isSplTokenV1Inv mem inv ∨ isToken2022Inv mem inv)
    (len : inv.dataLen ≥ 10) (opcode : mem inv.dataPtr = 12)
    (infos : inv.infos = [src, mint, dst, auth])
    (run : token2022CpiHandler mem inv = (0, mem')) :
    InvocationOwnerPin mem inv mint src ∧ InvocationOwnerPin mem inv mint dst := by
  have owners : memEq32 mem src.ownerPtr inv.progKeyPtr = true ∧
      memEq32 mem mint.ownerPtr inv.progKeyPtr = true ∧
      memEq32 mem dst.ownerPtr inv.progKeyPtr = true := by
    rcases canonical with classic | token2022
    · have no22 := fun h => (Token2022Cpi.distinctPrograms h).1 classic
      rw [token2022CpiHandler_agree_default mem inv no22] at run
      have checks := defaultCpiHandler_splTransferChecked_ok mem mem' inv src mint dst auth []
        classic len opcode infos run
      exact ⟨checks.2.2.2.1, checks.2.2.2.2.1, checks.2.2.2.2.2.1⟩
    · have hb := (isToken2022InvB_iff ..).mpr token2022
      simp only [token2022CpiHandler, hb, ↓reduceIte, Token2022Cpi.execToken2022, opcode,
        show ((12 : UInt8) == 18) = false from rfl, Bool.false_eq_true, beq_self_eq_true, infos] at run
      split at run
      next checked => exact transfer22_ownerChecks infos checked
      next => cases run
  have hs := (memEq32_iff_readPubkey { mem := mem } _ _).mp owners.1
  have hm := (memEq32_iff_readPubkey { mem := mem } _ _).mp owners.2.1
  have hd := (memEq32_iff_readPubkey { mem := mem } _ _).mp owners.2.2
  exact ⟨⟨hm.symm, hm.trans hs.symm⟩, hm.symm, hm.trans hd.symm⟩

/-- A classic-SPL vault forces Tokenkeg at the actual CPI, rather than merely membership in two programs. -/
theorem InvocationOwnerPin.classic {mem : UInt64 → UInt8} {inv : CpiInvocation} {mint vault : CpiAccountInfo}
    (pin : InvocationOwnerPin mem inv mint vault)
    (classic : readPubkey { mem := mem } vault.ownerPtr = splTokenProgId) :
    readPubkey { mem := mem } inv.progKeyPtr = splTokenProgId :=
  pin.1.trans (pin.2.trans classic)


/-- The invocation theorem lifts to any authentic SPL/Token-2022 CPI handler. In particular it
covers PercolatorVault and InsuranceModule transfers after their Core callee dispatch, and the
RewardModule ClaimQuote and native SettleEpoch transfer paths. No owner equality is a premise. -/
theorem percolatorVault_insurance_reward_transfer_ownerPin
    {pid : Pubkey} {handler : VerifyCpiHandler} {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo}
    (policy : CpiPolicyAgaveToken2022 pid handler)
    (canonical : isSplTokenV1Inv mem inv ∨ isToken2022Inv mem inv)
    (len : inv.dataLen ≥ 10) (opcode : mem inv.dataPtr = 12)
    (infos : inv.infos = [src, mint, dst, auth]) (run : handler mem inv = (0, mem')) :
    InvocationOwnerPin mem inv mint src ∧ InvocationOwnerPin mem inv mint dst := by
  have agree : handler mem inv = token2022CpiHandler mem inv := by
    rcases canonical with classic | token2022
    · have no22 := fun h => (Token2022Cpi.distinctPrograms h).1 classic
      exact (policy.1.1 mem inv (Or.inl classic)).trans
        (token2022CpiHandler_agree_default mem inv no22).symm
    · exact policy.2 mem inv token2022
  rw [agree] at run
  exact core_and_companion_spl_transfer_ownerPin canonical len opcode infos run


/-- The actual initialization ABI, including its effective duplicate target slots. -/
def rewardInitTargets (input : Ptr) : SolanaM (AccountView × AccountView × AccountView) := do
  let (_, cfg, _, _) ← parseIxOnly input
  let admin ← AccountView.nextCursor cfg
  let prog ← AccountView.nextCursor admin
  let dex ← AccountView.nextCursor prog
  let mkt ← AccountView.nextCursor dex
  let auth ← AccountView.nextCursor mkt
  let qm ← AccountView.nextCursor auth
  let qv ← AccountView.nextCursor qm
  let qt ← AccountView.nextCursor qv
  let tm ← AccountView.nextCursor qt
  let tv ← AccountView.nextCursor tm
  let tt ← AccountView.nextCursor tv
  let tmND ← rawLoadU8 tm
  let ttND ← rawLoadU8 tt
  pure (if tmND == ABI.nonDupMarker then tm else qm, tv,
    if ttND == ABI.nonDupMarker then tt else qt)

/-- Successful initialization supplies the owner evidence, rather than assuming it in a predicate. -/
theorem reward_init_targets_ownerPin {input : Ptr} {s t : SvmState}
    (run : RewardModule.handleInitReward input s = .ok () t) :
    ∃ mint vault tok, rewardInitTargets input s = .ok (mint, vault, tok) s ∧ OwnerPin s mint vault tok := by
  obtain ⟨n, cfg, admin, prog, dex, mkt, auth, qm, qv, qt, tm, tv, tt, ix, pid,
    hp, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, pin⟩ := reward_init_ownerPin run
  refine ⟨_, _, _, ?_, pin⟩
  unfold rewardInitTargets
  refine (bind_ok_iff ..).mpr ⟨(n, cfg, ix, pid), s, hp, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨admin, s, h0, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨prog, s, h1, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨dex, s, h2, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨mkt, s, h3, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨auth, s, h4, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨qm, s, h5, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨qv, s, h6, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨qt, s, h7, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨tm, s, h8, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨tv, s, h9, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨tt, s, h10, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨s.readU8 tm, s, rfl, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨s.readU8 tt, s, rfl, ?_⟩
  simp only [beq_iff_eq]
  rfl


/-- Target slots selected by settlement's actual cursor chain. -/
def rewardSettleTargets (cfg : AccountView) : SolanaM (AccountView × AccountView × AccountView) := do
  let ep ← AccountView.nextCursor cfg
  let auth ← AccountView.nextCursor ep
  let vault ← AccountView.nextCursor auth
  let mint ← AccountView.nextCursor vault
  let tok ← AccountView.nextCursor mint
  pure (mint, vault, tok)

/-- Provenance for settlement's no-CPI paths. A real initialization supplied these owners.
The supplied slots come from settlement's actual parser, and their headers are preserved across
intervening transactions/serialization. No equality between a current owner and program is assumed. -/
structure RewardTargetInitialization (cfg : AccountView) (entry s : SvmState) where
  input : Ptr
  before : SvmState
  after : SvmState
  mint : AccountView
  escrow : AccountView
  token : AccountView
  suppliedMint : AccountView
  suppliedEscrow : AccountView
  suppliedToken : AccountView
  initialized : RewardModule.handleInitReward input before = .ok () after
  parsed : rewardInitTargets input before = .ok (mint, escrow, token) before
  supplied : rewardSettleTargets cfg entry = .ok (suppliedMint, suppliedEscrow, suppliedToken) entry
  mintKey : accKey s suppliedMint = accKey before mint
  escrowKey : accKey s suppliedEscrow = accKey before escrow
  tokenKey : accKey s suppliedToken = accKey before token
  mintHeader : accOwner s suppliedMint = accOwner before mint
  escrowHeader : accOwner s suppliedEscrow = accOwner before escrow

private theorem RewardTargetInitialization.ownerPin {cfg mint vault tok : AccountView} {entry s : SvmState}
    (history : RewardTargetInitialization cfg entry s)
    (supplied : rewardSettleTargets cfg entry = .ok (mint, vault, tok) entry) :
    OwnerPin s mint vault tok := by
  obtain ⟨im, iv, it, parsed, pin⟩ := reward_init_targets_ownerPin history.initialized
  have same := history.parsed.symm.trans parsed
  cases same
  have same := history.supplied.symm.trans supplied
  cases same
  exact ⟨history.tokenKey.trans (pin.1.trans history.mintHeader.symm),
    history.mintHeader.trans (pin.2.trans history.escrowHeader.symm)⟩

/-- Settlement uses the initialized target owners. The initialized-state premise is essential for
zero bids, when settlement performs no token CPI. Positive transfers also satisfy the stronger
invocation-time theorem independently of this premise. -/
theorem reward_settleEpoch_ownerPin {input : Ptr} {s t : SvmState} {n : UInt64}
    {cfg : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (run : RewardModule.handleSettleEpoch input s = .ok () t)
    (initialized : ∀ slot z, RewardModule.getSlot s = .ok slot z → RewardTargetInitialization cfg s z) :
    ∃ (ep auth vault mint tok : AccountView) (slot : UInt64) (z : SvmState),
      AccountView.nextCursor cfg s = .ok ep s ∧ AccountView.nextCursor ep s = .ok auth s ∧
      AccountView.nextCursor auth s = .ok vault s ∧ AccountView.nextCursor vault s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok tok s ∧
      RewardModule.getSlot s = .ok slot z ∧
      accKey z mint = readPubkey z (cfg.dataPtr + RewardModule.RewOff.targetMint) ∧
      accKey z vault = readPubkey z (cfg.dataPtr + RewardModule.RewOff.targetEscrow) ∧
      accKey z tok = readPubkey z (cfg.dataPtr + RewardModule.RewOff.targetTokProg) ∧
      OwnerPin z mint vault tok := by
  unfold RewardModule.handleSettleEpoch RewardModule.checkRewardCfg RewardModule.checkEpochAcc at run
  simp only [bind_assoc] at run
  svm_symexec run
  have same := parse.symm.trans hparse
  cases same
  obtain ⟨slot, z, clock, run⟩ := (bind_ok_iff ..).mp run
  svm_symexec run
  refine ⟨epochAcc, rewAuthPda, targetEscrow, targetMint, targetTokProg, slot, z,
    hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, clock, hreq_15, hreq_14, hreq_16, ?_⟩
  apply (initialized slot z clock).ownerPin
  unfold rewardSettleTargets
  refine (bind_ok_iff ..).mpr ⟨epochAcc, s, hcursor, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨rewAuthPda, s, hcursor_1, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨targetEscrow, s, hcursor_2, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨targetMint, s, hcursor_3, ?_⟩
  exact (bind_ok_iff ..).mpr ⟨targetTokProg, s, hcursor_4, rfl⟩


private theorem classic_program_flags {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (program : isSplTokenV1Inv mem inv) :
    ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false ∧
    (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
  rcases program with ⟨w0, w1, w2, w3⟩
  rw [w0, w1, w2, w3]
  decide

/-- The burn alternative in RewardModule settlement also pins escrow and mint owners.
The Token-2022 reference model currently rejects opcode 8, so its success case is impossible. -/
theorem reward_settleEpoch_burn_ownerPin
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {src mint auth : CpiAccountInfo}
    (canonical : isSplTokenV1Inv mem inv ∨ isToken2022Inv mem inv)
    (len : inv.dataLen ≥ 9) (opcode : mem inv.dataPtr = 8)
    (infos : inv.infos = [src, mint, auth])
    (run : token2022CpiHandler mem inv = (0, mem')) :
    InvocationOwnerPin mem inv mint src := by
  rcases canonical with classic | token2022
  · have no22 := fun h => (Token2022Cpi.distinctPrograms h).1 classic
    rw [token2022CpiHandler_agree_default mem inv no22] at run
    have flags := classic_program_flags classic
    have len1 : ¬ inv.dataLen < 1 := by
      have hlen := UInt64.le_iff_toNat_le.mp len
      change 9 ≤ inv.dataLen.toNat at hlen
      intro h
      have := UInt64.lt_iff_toNat_lt.mp h
      change inv.dataLen.toNat < 1 at this
      omega
    have len9 : ¬ inv.dataLen < 9 := UInt64.not_lt.mpr len
    unfold defaultCpiHandler at run
    simp only [flags.1, flags.2, len1, opcode, infos, len9, Bool.false_eq_true, ↓reduceIte,
      show ((8 : UInt8) == 3) = false from rfl, show ((8 : UInt8) == 12) = false from rfl,
      show ((8 : UInt8) == 7) = false from rfl, beq_self_eq_true] at run
    split at run
    next bad => cases run
    next good =>
      have checks := Bool.eq_false_iff.mpr good
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', and_assoc] at checks
      obtain ⟨_, _, _, hs, hm, _, _, _, _, _, _⟩ := checks
      have source := (memEq32_iff_readPubkey { mem := mem } _ _).mp hs
      have mintOwner := (memEq32_iff_readPubkey { mem := mem } _ _).mp hm
      exact ⟨mintOwner.symm, mintOwner.trans source.symm⟩
  · have hb := (isToken2022InvB_iff ..).mpr token2022
    simp only [token2022CpiHandler, hb, ↓reduceIte, Token2022Cpi.execToken2022, opcode,
      show ((8 : UInt8) == 18) = false from rfl, show ((8 : UInt8) == 12) = false from rfl,
      Bool.false_eq_true] at run
    cases run


/-- Serialized-account generalization of the vault-wire guard theorem: neither owner is discarded,
and the statement is independent of handler arity or the placement of mint/vault/program slots. -/
theorem checkDexVaultAndMint_accounts_ownerPin
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {mi vi ti : Fin n} {d : Ptr} {hCpi : VerifyCpiHandler}
    (mintND : b.nonDup mi = true) (vaultND : b.nonDup vi = true) (tokND : b.nonDup ti = true)
    (run : checkDexVaultAndMint d (b.slotPtr mi.val) (b.slotPtr vi.val) (b.slotPtr ti.val)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi)) :
    b.key ti = (b.acct mi).owner ∧ (b.acct mi).owner = (b.acct vi).owner := by
  have pin := (checkDexVaultAndMint_ownerPin run).2.1
  have key := (b.sPreCpi_readPubkey hCpi _).trans (b.slot_info tokND).2.2.2.1
  have mint := (b.sPreCpi_readPubkey hCpi _).trans (b.slot_info mintND).2.2.2.2.1
  have vault := (b.sPreCpi_readPubkey hCpi _).trans (b.slot_info vaultND).2.2.2.2.1
  exact ⟨key.symm.trans (pin.1.trans mint), mint.symm.trans (pin.2.trans vault)⟩

/-- For a classic-SPL DEX, successful owner-pinned execution cannot select Token-2022. -/
theorem checkDexVaultAndMint_classic
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {mi vi ti : Fin n} {d : Ptr} {hCpi : VerifyCpiHandler}
    (mintND : b.nonDup mi = true) (vaultND : b.nonDup vi = true) (tokND : b.nonDup ti = true)
    (run : checkDexVaultAndMint d (b.slotPtr mi.val) (b.slotPtr vi.val) (b.slotPtr ti.val)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (classic : (b.acct vi).owner = splTokenProgId) : b.key ti = splTokenProgId := by
  have pin := checkDexVaultAndMint_accounts_ownerPin b mintND vaultND tokND run
  exact pin.1.trans (pin.2.trans classic)


/-- Exactly the Core operations that issue SPL transfers, including liquidation fees. -/
inductive CoreTransferKind where
  | depositCollateral | withdrawCollateral | depositInsurance | withdrawInsurance
  | depositBuffer | withdrawBuffer | claimReward | liquidate

def CoreTransferKind.handler : CoreTransferKind → Ptr → SolanaM Unit
  | .depositCollateral => VaultOps.handleDepositCollateral
  | .withdrawCollateral => VaultOps.handleWithdrawCollateral
  | .depositInsurance => VaultOps.handleDepositInsurance
  | .withdrawInsurance => VaultOps.handleWithdrawInsurance
  | .depositBuffer => VaultOps.handleDepositBuffer
  | .withdrawBuffer => VaultOps.handleWithdrawBuffer
  | .claimReward => VaultOps.handleClaimReward
  | .liquidate => TradeAndLiqOps.handleLiquidate

def CoreTransferKind.code : CoreTransferKind → UInt8
  | .depositCollateral => IxOp.depositCollateral
  | .withdrawCollateral => IxOp.withdrawCollateral
  | .depositInsurance => IxOp.depositInsurance
  | .withdrawInsurance => IxOp.withdrawInsurance
  | .depositBuffer => IxOp.depositBuffer
  | .withdrawBuffer => IxOp.withdrawBuffer
  | .claimReward => IxOp.claimReward
  | .liquidate => IxOp.liquidate

/-- Project the selected accounts from the real parser for each Core transfer ABI. -/
def CoreTransferKind.accounts (kind : CoreTransferKind) (input : Ptr) :
    SolanaM (AccountView × AccountView × AccountView) := do
  match kind with
  | .withdrawCollateral =>
    let (_, _, _, _, mint, vault, tok, _, _, _, _) ← parseStrict7Trail input PErr.aliasedAccounts
    pure (mint, vault, tok)
  | .claimReward =>
    let (_, _, _, mint, vault, _, tok, _, _) ← VaultOps.RewardTransferAccs.unpack input
    pure (mint, vault, tok)
  | .liquidate =>
    let (_, _, _, _, mint, vault, tok, _, _) ← TradeAndLiqOps.LiquidateBaseAccs.unpack input
    pure (mint, vault, tok)
  | _ =>
    let (_, _, _, _, mint, vault, tok, _, _) ← VaultOps.VaultTransferAccs.unpack input
    pure (mint, vault, tok)

/-- Every successful Core SPL-transfer handler selects a program equal to both parsed owners. -/
theorem core_spl_transfer_ownerPin (kind : CoreTransferKind) {input : Ptr} {s t : SvmState}
    (run : kind.handler input s = .ok () t) :
    ∃ (mint vault tok : AccountView) (parsed : SvmState),
      kind.accounts input s = .ok (mint, vault, tok) parsed ∧ OwnerPin parsed mint vault tok := by
  cases kind with
  | depositCollateral =>
    obtain ⟨dex, pfl, auth, token, mint, vault, tok, ix, pid, parsed, hp, pin⟩ := core_deposit_ownerPin run
    refine ⟨mint, vault, tok, parsed, ?_, pin⟩
    exact (bind_ok_iff ..).mpr ⟨(dex, pfl, auth, token, mint, vault, tok, ix, pid), parsed, hp, rfl⟩
  | withdrawCollateral =>
    obtain ⟨dex, pfl, auth, token, mint, vault, tok, ix, pid, trail, count, parsed, hp, pin⟩ :=
      core_withdraw_ownerPin run
    refine ⟨mint, vault, tok, parsed, ?_, pin⟩
    exact (bind_ok_iff ..).mpr ⟨(dex, pfl, auth, token, mint, vault, tok, trail, count, ix, pid), parsed, hp, rfl⟩
  | depositInsurance =>
    obtain ⟨dex, pfl, auth, token, mint, vault, tok, ix, pid, parsed, hp, pin⟩ := core_depositInsurance_ownerPin run
    refine ⟨mint, vault, tok, parsed, ?_, pin⟩
    exact (bind_ok_iff ..).mpr ⟨(dex, pfl, auth, token, mint, vault, tok, ix, pid), parsed, hp, rfl⟩
  | withdrawInsurance =>
    obtain ⟨dex, pfl, auth, token, mint, vault, tok, ix, pid, parsed, hp, pin⟩ := core_withdrawInsurance_ownerPin run
    refine ⟨mint, vault, tok, parsed, ?_, pin⟩
    exact (bind_ok_iff ..).mpr ⟨(dex, pfl, auth, token, mint, vault, tok, ix, pid), parsed, hp, rfl⟩
  | depositBuffer =>
    obtain ⟨dex, pfl, auth, token, mint, vault, tok, ix, pid, parsed, hp, pin⟩ := core_depositBuffer_ownerPin run
    refine ⟨mint, vault, tok, parsed, ?_, pin⟩
    exact (bind_ok_iff ..).mpr ⟨(dex, pfl, auth, token, mint, vault, tok, ix, pid), parsed, hp, rfl⟩
  | withdrawBuffer =>
    obtain ⟨dex, pfl, auth, token, mint, vault, tok, ix, pid, parsed, hp, pin⟩ := core_withdrawBuffer_ownerPin run
    refine ⟨mint, vault, tok, parsed, ?_, pin⟩
    exact (bind_ok_iff ..).mpr ⟨(dex, pfl, auth, token, mint, vault, tok, ix, pid), parsed, hp, rfl⟩
  | claimReward =>
    obtain ⟨dex, pfl, auth, token, mint, vault, tok, ix, pid, parsed, hp, pin⟩ := core_claimReward_ownerPin run
    refine ⟨mint, vault, tok, parsed, ?_, pin⟩
    exact (bind_ok_iff ..).mpr ⟨(dex, pfl, auth, mint, vault, token, tok, ix, pid), parsed, hp, rfl⟩
  | liquidate =>
    obtain ⟨dex, mkt, pfl, token, mint, vault, tok, ix, pid, parsed, hp, pin⟩ := core_liquidate_ownerPin run
    refine ⟨mint, vault, tok, parsed, ?_, pin⟩
    exact (bind_ok_iff ..).mpr ⟨(dex, mkt, pfl, token, mint, vault, tok, ix, pid), parsed, hp, rfl⟩


/-- A successful authentic Core callee enforces the same owner pins for PercolatorVault and
InsuranceModule deposit/withdraw/liquidation CPIs and RewardModule's incoming reward CPI.
The parser in the conclusion is the callee's actual ABI, including its trailing-account variant. -/
theorem companion_coreCpi_ownerPin (kind : CoreTransferKind) {input : Ptr} {s t : SvmState}
    {n : UInt64} {cfg : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (opcode : s.readU8 ix.ptr = kind.code)
    (run : Core.dispatch input s = .ok () t) :
    ∃ (mint vault tok : AccountView) (parsed : SvmState),
      kind.accounts input s = .ok (mint, vault, tok) parsed ∧ OwnerPin parsed mint vault tok := by
  unfold Core.dispatch at run
  svm_symexec run
  have same := parse.symm.trans hparse
  cases same
  simp only [u64_add_0] at run
  rw [opcode] at run
  cases kind
  all_goals
    simp [CoreTransferKind.code, IxOp.initDex, IxOp.createMarket, IxOp.updateOracle, IxOp.initPortfolio,
      IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance, IxOp.withdrawInsurance,
      IxOp.refreshLeg, IxOp.trade, IxOp.liquidate, IxOp.clearDeadLeg, IxOp.startWindDown,
      IxOp.resolveMarket, IxOp.claimResolved, IxOp.closeAccount, IxOp.claimReward,
      IxOp.setPortfolioMatcher, IxOp.tradeWithMatcher, IxOp.depositBuffer, IxOp.withdrawBuffer] at run
    exact core_spl_transfer_ownerPin _ run

/-- The linked handler actually executes Core on the invocation's serialized input. -/
theorem companion_linkedCore_ownerPin (kind : CoreTransferKind)
    {s t : SvmState} {call : CpiCallArgs}
    {program : Pubkey} {fallback : VerifyCpiHandler}
    (linked : s.cpiHandler = calleeLinkedCpiHandler program
      (do
        Core.dispatch ACC_MEM_LO
        pure 0) fallback)
    (target : isProgInv program s.mem (call.inv s))
    (nonempty : 0 < (call.inv s).dataLen.toNat)
    (opcode : s.mem (call.inv s).dataPtr = kind.code)
    (signed : CpiInvokeAuto.SignedCpiCallSpec call s t) :
    ∃ (callee post : SvmState) (mint vault tok : AccountView) (parsed : SvmState),
      marshalCpiCalleeState program s.mem (call.inv s) = some callee ∧
      Core.dispatch ACC_MEM_LO callee = .ok () post ∧
      kind.accounts ACC_MEM_LO callee = .ok (mint, vault, tok) parsed ∧
      OwnerPin parsed mint vault tok ∧
      (accOwner parsed vault = splTokenProgId → accKey parsed tok = splTokenProgId) := by
  have success := signed.success
  rw [linked] at success
  obtain ⟨callee, post, marshal, execute, _⟩ :=
    calleeLinkedCpiHandler_callee_ok _ _ _ _ _ _ target success
  obtain ⟨⟨⟩, result, dispatch, finish⟩ := (bind_ok_iff ..).mp execute
  obtain ⟨_, same⟩ := (pure_ok_iff ..).mp finish
  subst post
  have parse := (marshalCpiCalleeState_valid_input marshal).parseIxOnly_valid
  have byte := marshalCpiCalleeState_ix_byte marshal (off := 0) nonempty
  simp only [UInt64.reduceOfNat, UInt64.add_zero] at byte
  have op : callee.readU8
      (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem (call.inv s)) + 8) = kind.code :=
    byte.trans opcode
  obtain ⟨mint, vault, tok, parsed, accounts, pin⟩ :=
    companion_coreCpi_ownerPin kind parse op dispatch
  exact ⟨callee, result, mint, vault, tok, parsed, marshal, dispatch, accounts, pin, pin.classic⟩


open LeanSVM.CPI LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto

private def bidTransferEntries (src mint dst auth : AccountView) : List MetaEntry :=
  [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]

private def bidTransferMarshal (buf : Ptr) (tok src mint dst auth : AccountView)
    (amount : UInt64) (decimals : UInt8) : SolanaM Unit := do
  storeU8 (buf + 328) 0 12
  storeU64 (buf + 328) 1 amount
  storeU8 (buf + 328) 9 decimals
  writeMetasList (buf + 40) (bidTransferEntries src mint dst auth)
  writeInfosList (buf + 104) [src, mint, dst, auth]
  writeInstruction buf tok.keyPtr (buf + 40) 4 (buf + 328) 10

private def bidTransferBody (tok src mint dst auth : AccountView) (amount : UInt64) (decimals : UInt8) :
    SolanaM Unit := do
  let buf ← stackAlloc 344
  bidTransferMarshal buf tok src mint dst auth amount decimals
  let rc ← sysInvokeSignedC buf (buf + 104) 4 0 0
  SolanaM.require (rc == 0) rc

private theorem bind_load64 {α : Type} (p off : Ptr) (f : UInt64 → SolanaM α) (s : SvmState) :
    (loadU64 p off >>= f) s = f (s.readU64 (p + off)) s := rfl

private theorem mirrorBidTransfer_eq (tok : AccountView) (table : Ptr) (amount : UInt64) (decimals : UInt8)
    (s : SvmState) :
    SplTokenSpecs.mirrorExecTransferChecked tok table amount decimals 0 s =
      bidTransferBody tok (s.readU64 (table + 0)) (s.readU64 (table + 8))
        (s.readU64 (table + 16)) (s.readU64 (table + 24)) amount decimals s := by
  unfold SplTokenSpecs.mirrorExecTransferChecked
  rw [bind_load64, bind_load64, bind_load64, bind_load64]
  simp only [bidTransferBody, bidTransferMarshal, bidTransferEntries, writeMetasList, writeInfosList,
    bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd, UInt64.add_zero, beq_self_eq_true,
    ↓reduceIte]

/-- Memory geometry and authentic execution suffice. Neither token owner is a precondition. -/
structure TokenTransferContext (s : SvmState) (tok src mint dst auth : AccountView) : Prop where
  policy : CpiPolicyAgaveToken2022 (bytesToPubkey s.callerProgramId) s.cpiHandler
  room : StackRoom s 377
  windows : ∀ a ∈ [tok, src, mint, dst, auth], WireAuto.CpiBufAuto.inAccMem a 88
  canonical : accKey s tok = splTokenProgId ∨ accKey s tok = splToken2022ProgId

private theorem tokenHeader_preserved {s t : SvmState} {a : AccountView}
    (window : WireAuto.CpiBufAuto.inAccMem a 88)
    (same : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) :
    accKey t a = accKey s a ∧ accOwner t a = accOwner s a := by
  have valid : SpanValid a 88 := window
  have key := valid.field_noWrap (off := ABI.accKeyOffset) (w := 32) (by decide)
  have owner := valid.field_noWrap (off := ABI.accOwnerOffset) (w := 32) (by decide)
  constructor
  · exact readPubkey_eq_of_memEqRange key.2.1 fun x hx => same x (by
      have := window.1
      change (a + ABI.accKeyOffset).toNat ≤ x.toNat ∧ _ at hx
      exact Nat.le_trans key.2.2 hx.1)
  · exact readPubkey_eq_of_memEqRange owner.2.1 fun x hx => same x (by
      have := window.1
      change (a + ABI.accOwnerOffset).toNat ≤ x.toNat ∧ _ at hx
      exact Nat.le_trans owner.2.2 hx.1)

private theorem bidTransferBody_ownerPin {s t : SvmState} {tok src mint dst auth : AccountView}
    {amount : UInt64} {decimals : UInt8}
    (policy : CpiPolicyAgaveToken2022 (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : StackRoom s 345)
    (mems : ∀ a ∈ [tok, src, mint, dst, auth], WireAuto.CpiBufAuto.inAccMem a 88)
    (canonical : accKey s tok = splTokenProgId ∨ accKey s tok = splToken2022ProgId)
    (run : bidTransferBody tok src mint dst auth amount decimals s = .ok () t) :
    OwnerPin s mint dst tok := by
  let buf := s.stackSp - 344
  let L := metasFirstLayout buf (bidTransferEntries src mint dst auth) [src, mint, dst, auth] 0 0
  have bg : CpiScratchBudget s 344 buf :=
    ⟨room.mono (by decide), UInt64.lt_iff_toNat_lt.mpr room.1, rfl⟩
  have fits : L.Fits buf s.stackSp :=
    bg.fits_metasFirst (by decide : 40 + 16 * 4 + 56 * 4 ≤ 344)
      (by decide : 4 ≤ 255) (by decide : 4 ≤ 255)
  unfold bidTransferBody at run
  obtain ⟨b, v, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hb, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [show (((344 : UInt64) + 7) &&& 0xfffffffffffffff8) = 344 by decide] at hb
  subst b
  obtain ⟨_, u, marshal, run⟩ := (bind_ok_iff ..).mp run
  unfold bidTransferMarshal at marshal
  obtain ⟨_, s1, op, marshal⟩ := (bind_ok_iff ..).mp marshal
  obtain ⟨_, s2, amt, marshal⟩ := (bind_ok_iff ..).mp marshal
  obtain ⟨_, s3, dec, marshal⟩ := (bind_ok_iff ..).mp marshal
  have sc0 : CpiScratchFrame buf s.stackSp s { s with stackSp := buf } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have bounds := bg.fit0 (by decide : 344 ≤ 344)
  have b328 := bg.off_toNat (k := 328) (by decide)
  have b329 := bg.off_toNat (k := 329) (by decide)
  have b337 := bg.off_toNat (k := 337) (by decide)
  change (buf + 328).toNat = buf.toNat + 328 at b328
  change (buf + 329).toNat = buf.toNat + 329 at b329
  change (buf + 337).toNat = buf.toNat + 337 at b337
  have sc1 := sc0.step_storeU8 (by
    change buf.toNat ≤ (buf + 328 + 0).toNat ∧ (buf + 328 + 0).toNat + 1 ≤ s.stackSp.toNat
    simp only [UInt64.add_zero, b328]
    omega) op
  have sc2 := sc1.step_storeU64 (by
    change buf.toNat ≤ (buf + 328 + 1).toNat ∧ (buf + 328 + 1).toNat + 8 ≤ s.stackSp.toNat
    simp only [u64_add_assoc, UInt64.reduceAdd, b329]
    omega) amt
  have sc3 := sc2.step_storeU8 (by
    change buf.toNat ≤ (buf + 328 + 9).toNat ∧ (buf + 328 + 9).toNat + 1 ≤ s.stackSp.toNat
    simp only [u64_add_assoc, UInt64.reduceAdd, b337]
    omega) dec
  obtain ⟨_, sM, metas, marshal⟩ := (bind_ok_iff ..).mp marshal
  obtain ⟨_, sI, infos, instruction⟩ := (bind_ok_iff ..).mp marshal
  obtain ⟨wire, _, scratch, outside⟩ := bg.marshal_metasFirst_within
    (L := L) (wAll := 328) (kM := 40) (kI := 104) (wM := 64) (wI := 224)
    tok ⟨buf + 328, 10⟩ fits sc3
    (fun a ha => AccWindow.of_inAccMem88 (mems a (List.mem_cons_of_mem tok ha)))
    rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    metas infos instruction
  have signed : SignedCpiCallSpec L.call u t := signedCall_of_checked run
  have above := scratch.agreeAccMem room.2
  have key (a : AccountView) (ha : a ∈ [tok, src, mint, dst, auth]) : accKey u a = accKey s a :=
    (tokenHeader_preserved (mems a ha) above).1
  have owner (a : AccountView) (ha : a ∈ [tok, src, mint, dst, auth]) : accOwner u a = accOwner s a :=
    (tokenHeader_preserved (mems a ha) above).2
  have program : readPubkey u (L.call.inv u).progKeyPtr = accKey s tok := by
    rw [wire.programPtr]
    exact key tok (by simp)
  have canon : isSplTokenV1Inv u.mem (L.call.inv u) ∨ isToken2022Inv u.mem (L.call.inv u) := by
    rcases canonical with classic | tok22
    · exact Or.inl ((isSplTokenV1Inv_iff_readPubkey u _).mpr (program.trans classic))
    · exact Or.inr ((isProgInv_iff_readPubkey splToken2022ProgId u _).mpr (program.trans tok22))
  simp only [UInt64.add_zero] at outside
  have opcode : u.mem (buf + 328) = 12 := by
    rw [outside _ (by
      unfold inSpanNat
      rw [b328]
      omega)]
    have d : s3 = s2.writeU8 (buf + 337) decimals := by
      simpa only [u64_add_assoc, UInt64.reduceAdd] using SplTokenSpecs.storeU8_ok_elim dec
    have a : s2 = s1.writeU64 (buf + 329) amount := by
      simpa only [u64_add_assoc, UInt64.reduceAdd] using SplTokenSpecs.storeU64_ok_elim amt
    have o : s1 = { s with stackSp := buf }.writeU8 (buf + 328) 12 := by
      simpa only [UInt64.add_zero] using SplTokenSpecs.storeU8_ok_elim op
    have eight : (8 : UInt64).toNat = 8 := rfl
    have stackLimit : s.stackSp.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt room.2 (by decide)
    rw [d, a, o, mem_writeU8_ne _ _ _ _ (by
      intro eq
      have := congrArg UInt64.toNat eq
      omega), mem_writeU64_outside_span _ _ _ _ (by omega) (by
      intro inside
      unfold inSpan at inside
      omega), mem_writeU8_same]
  have pol : CpiPolicyAgaveToken2022 (bytesToPubkey u.callerProgramId) u.cpiHandler := by
    rw [scratch.handler, scratch.caller]
    exact policy
  have pins := percolatorVault_insurance_reward_transfer_ownerPin pol canon
    (by
      rw [wire.dataLen]
      exact UInt64.le_refl _) (by
      rw [wire.dataPtr]
      exact opcode)
    wire.infos signed.success
  have pin := pins.2
  change readPubkey { mem := u.mem } (L.call.inv u).progKeyPtr =
      readPubkey { mem := u.mem } mint.ownerPtr ∧
    readPubkey { mem := u.mem } mint.ownerPtr = readPubkey { mem := u.mem } dst.ownerPtr at pin
  change readPubkey u (L.call.inv u).progKeyPtr = accOwner u mint ∧ accOwner u mint = accOwner u dst at pin
  rw [program, owner mint (by simp), owner dst (by simp)] at pin
  exact pin

private theorem tokenTransferChecked_ownerPin {s t : SvmState} {tok src mint dst auth : AccountView}
    {amount : UInt64} {decimals : UInt8}
    (context : TokenTransferContext s tok src mint dst auth)
    (run : tokenTransferChecked tok src mint dst auth amount decimals s = .ok () t) :
    OwnerPin s mint dst tok := by
  have room := context.room
  have mems := context.windows
  change (do
    let table ← stackAlloc 32
    storeU64 table 0 src
    storeU64 table 8 mint
    storeU64 table 16 dst
    storeU64 table 24 auth
    SplTokenSpecs.mirrorExecTransferChecked tok table amount decimals 0) s = .ok () t at run
  svm_symexec run 5
  rw [mirrorBidTransfer_eq] at run
  have a0 : s₅.readU64 (table + 0) = src := by svm_pres_close
  have a1 : s₅.readU64 (table + 8) = mint := by svm_pres_close
  have a2 : s₅.readU64 (table + 16) = dst := by svm_pres_close
  have a3 : s₅.readU64 (table + 24) = auth := by svm_pres_close
  rw [a0, a1, a2, a3] at run
  have scratch : MemStackOr s s₅ (fun _ => False) := by svm_pres_close
  have spent : StackStep s s₅ 32 := by svm_pres_close
  have key (a : AccountView) (ha : a ∈ [tok, src, mint, dst, auth]) : accKey s₅ a = accKey s a := by
    exact (tokenHeader_preserved (context.windows a ha) (fun x hx => scratch x (by
      simp only [stackOrRegion, or_false]
      omega))).1
  have owner (a : AccountView) (ha : a ∈ [tok, src, mint, dst, auth]) : accOwner s₅ a = accOwner s a := by
    exact (tokenHeader_preserved (context.windows a ha) (fun x hx => scratch x (by
      simp only [stackOrRegion, or_false]
      omega))).2
  have policy : CpiPolicyAgaveToken2022 (bytesToPubkey s₅.callerProgramId) s₅.cpiHandler := by
    have handler : s₅.cpiHandler = s.cpiHandler := by svm_pres_close
    have caller : s₅.callerProgramId = s.callerProgramId := by svm_pres_close
    rw [handler, caller]
    exact context.policy
  have pin := bidTransferBody_ownerPin policy (spent.room_after context.room) context.windows
    (by
      rw [key tok (by simp)]
      exact context.canonical) run
  unfold OwnerPin at pin ⊢
  rwa [key tok (by simp), owner mint (by simp), owner dst (by simp)] at pin

private theorem bidCopy_meta (dst src : Ptr) : SvmMetaPres (pubkeyCopy dst src) := by
  exact SvmMetaPres.bind (SvmMetaPres.rawLoadU64 src) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.rawStoreU64 dst _) fun _ =>
      SvmMetaPres.bind (SvmMetaPres.rawLoadU64 (src + 8)) fun _ =>
        SvmMetaPres.bind (SvmMetaPres.rawStoreU64 (dst + 8) _) fun _ =>
          SvmMetaPres.bind (SvmMetaPres.rawLoadU64 (src + 16)) fun _ =>
            SvmMetaPres.bind (SvmMetaPres.rawStoreU64 (dst + 16) _) fun _ =>
              SvmMetaPres.bind (SvmMetaPres.rawLoadU64 (src + 24)) fun _ =>
                SvmMetaPres.rawStoreU64 (dst + 24) _

private theorem bidClock_config {s t : SvmState} {slot : UInt64}
    (run : RewardModule.getSlot s = .ok slot t) :
    t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId := by
  have pres : SvmMetaPres RewardModule.getSlot :=
    SvmMetaPres.bind (SvmMetaPres.stackAlloc 40) fun _ =>
      SvmMetaPres.bind (SvmMetaPres.sysGetClock _) fun _ =>
        SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => SvmMetaPres.loadU64 _ _
  exact ⟨pres.cpiHandler run, pres.callerProgramId run⟩

/-- SubmitBid success pins the entry-state target headers through the clock and receipt writes. -/
theorem reward_submitBid_ownerPin {input : Ptr} {s t : SvmState}
    {n : UInt64} {cfg ep rc bidder src escrow mint tok : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok rc s)
    (c3 : AccountView.nextCursor rc s = .ok bidder s)
    (c4 : AccountView.nextCursor bidder s = .ok src s)
    (c5 : AccountView.nextCursor src s = .ok escrow s)
    (c6 : AccountView.nextCursor escrow s = .ok mint s)
    (c7 : AccountView.nextCursor mint s = .ok tok s)
    (policy : CpiPolicyAgaveToken2022 (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : StackRoom s 417)
    (windows : ∀ a ∈ [tok, src, mint, escrow, bidder], WireAuto.CpiBufAuto.inAccMem a 88)
    (canonical : accKey s tok = splTokenProgId ∨ accKey s tok = splToken2022ProgId)
    (receipt : SpanValid rc.dataPtr 120)
    (disjoint : ∀ a ∈ [tok, src, mint, escrow, bidder], ∀ x,
      inSpanNat a 88 x → ¬ inSpan rc.dataPtr 120 x)
    (run : RewardModule.handleSubmitBid input s = .ok () t) :
    OwnerPin s mint escrow tok ∧
      (accOwner s escrow = splTokenProgId → accKey s tok = splTokenProgId) := by
  unfold RewardModule.handleSubmitBid RewardModule.checkRewardCfg RewardModule.checkEpochAcc at run
  simp only [bind_assoc] at run
  svm_symexec run
  cases parse.symm.trans hparse
  cases c1.symm.trans hcursor
  cases c2.symm.trans hcursor_1
  cases c3.symm.trans hcursor_2
  cases c4.symm.trans hcursor_3
  cases c5.symm.trans hcursor_4
  cases c6.symm.trans hcursor_5
  cases c7.symm.trans hcursor_6
  obtain ⟨slot, clock, clockRun, run⟩ := (bind_ok_iff ..).mp run
  have clockConfig := bidClock_config clockRun
  obtain ⟨clockFrame, clockStack⟩ := TypedRewardFullTrace.getSlot_frame (room.mono (by decide)) clockRun
  have afterRoom : StackRoom clock 377 := clockStack.room_after room
  svm_symexec run
  have finish {pre post : SvmState} {amount : UInt64} {decimals : UInt8}
      (frame : MemStackOr s pre (inSpan rc.dataPtr 120))
      (preRoom : StackRoom pre 377)
      (handler : pre.cpiHandler = s.cpiHandler)
      (caller : pre.callerProgramId = s.callerProgramId)
      (transfer : tokenTransferChecked tok src mint escrow bidder amount decimals pre = .ok () post) :
      OwnerPin s mint escrow tok ∧
        (accOwner s escrow = splTokenProgId → accKey s tok = splTokenProgId) := by
    have headers (a : AccountView) (ha : a ∈ [tok, src, mint, escrow, bidder]) :
        accKey pre a = accKey s a ∧ accOwner pre a = accOwner s a := by
      have valid : SpanValid a 88 := windows a ha
      have keep (off : UInt64) (fit : off.toNat + 32 ≤ 88) :
          readPubkey pre (a + off) = readPubkey s (a + off) := by
        have field := valid.field_noWrap (off := off) (w := 32) fit
        apply readPubkey_eq_of_memEqRange field.2.1
        intro x hx
        apply frame x
        intro bad
        have inside : inSpanNat a 88 x := valid.inSpan_sub fit hx
        exact disjoint a ha x inside (bad.resolve_left (by
          intro below
          have := (windows a ha).1
          unfold inSpanNat at inside
          omega))
      exact ⟨keep ABI.accKeyOffset (by decide), keep ABI.accOwnerOffset (by decide)⟩
    have context : TokenTransferContext pre tok src mint escrow bidder :=
      ⟨by rwa [handler, caller], preRoom, windows, by rwa [(headers tok (by simp)).1]⟩
    have pin := tokenTransferChecked_ownerPin context transfer
    unfold OwnerPin at pin
    rw [(headers tok (by simp)).1, (headers mint (by simp)).2,
      (headers escrow (by simp)).2] at pin
    exact ⟨pin, OwnerPin.classic pin⟩
  rcases (do_ite_ok_iff ..).mp run with ⟨_, freshRun⟩ | ⟨_, topupRun⟩
  · svm_symexec freshRun 8
    svm_symexec freshRun 2
    obtain ⟨_, _, transfer, _⟩ := (bind_ok_iff ..).mp freshRun
    apply finish (transfer := transfer)
    · svm_pres_close
    · have spent : StackStep clock clock₆ 0 := by svm_pres_close
      exact spent.room_after afterRoom
    · have z := SvmMetaPres.cpiHandler (zeroWords_metaPres _ _ _) hzero
      have p := SvmMetaPres.cpiHandler (bidCopy_meta _ _) hcopy
      have q := SvmMetaPres.cpiHandler (bidCopy_meta _ _) hcopy_1
      have r := SvmMetaPres.cpiHandler (bidCopy_meta _ _) hcopy_2
      subst clock₆ clock₂
      exact r.trans (q.trans (p.trans (z.trans clockConfig.1)))
    · have z := SvmMetaPres.callerProgramId (zeroWords_metaPres _ _ _) hzero
      have p := SvmMetaPres.callerProgramId (bidCopy_meta _ _) hcopy
      have q := SvmMetaPres.callerProgramId (bidCopy_meta _ _) hcopy_1
      have r := SvmMetaPres.callerProgramId (bidCopy_meta _ _) hcopy_2
      subst clock₆ clock₂
      exact r.trans (q.trans (p.trans (z.trans clockConfig.2)))
  · svm_symexec topupRun 9
    svm_symexec topupRun 2
    obtain ⟨_, _, transfer, _⟩ := (bind_ok_iff ..).mp topupRun
    apply finish (transfer := transfer)
    · svm_pres_close
    · exact afterRoom
    · exact clockConfig.1
    · exact clockConfig.2


end Percolator.Verify.TypedTokenOwnerPin

#print axioms Percolator.Verify.TypedTokenOwnerPin.checkDexVaultAndMint_ownerPin
#print axioms Percolator.Verify.TypedTokenOwnerPin.checkDexVaultAndMint_accounts_ownerPin
#print axioms Percolator.Verify.TypedTokenOwnerPin.checkDexVaultAndMint_classic
#print axioms Percolator.Verify.TypedTokenOwnerPin.core_spl_transfer_ownerPin
#print axioms Percolator.Verify.TypedTokenOwnerPin.companion_coreCpi_ownerPin
#print axioms Percolator.Verify.TypedTokenOwnerPin.companion_linkedCore_ownerPin
#print axioms Percolator.Verify.TypedTokenOwnerPin.core_and_companion_spl_transfer_ownerPin
#print axioms Percolator.Verify.TypedTokenOwnerPin.percolatorVault_insurance_reward_transfer_ownerPin
#print axioms Percolator.Verify.TypedTokenOwnerPin.reward_init_ownerPin
#print axioms Percolator.Verify.TypedTokenOwnerPin.reward_startEpoch_ownerPin
#print axioms Percolator.Verify.TypedTokenOwnerPin.reward_claimQuote_ownerPin
#print axioms Percolator.Verify.TypedTokenOwnerPin.reward_settleEpoch_ownerPin
#print axioms Percolator.Verify.TypedTokenOwnerPin.reward_settleEpoch_burn_ownerPin

#print axioms Percolator.Verify.TypedTokenOwnerPin.reward_init_targets_ownerPin
#print axioms Percolator.Verify.TypedTokenOwnerPin.reward_submitBid_ownerPin

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTokenOwnerPin."
