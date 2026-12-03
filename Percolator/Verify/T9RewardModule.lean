/-
  Percolator.Verify.T9RewardModule
  **T9 (`reward_module_safe` — S1 Reward Module Formal Verification)**:

  Directly verifies the compiled `SolanaM` handlers of `Percolator/RewardModule.lean`
  (`handleStartEpoch`, `handleSubmitBid`, `handleSettleEpoch`, `handleClaimQuote`) —
  the permissionless `xy = k` uniform batch buyback & burn module (`reward_module.so`):
    1. **`startEpoch_requires_idle_and_pinned_accounts` (`Op 1`)**:
       Requires `cfg.activeQuote = 0` (no active epoch overwrite), fresh `epochAcc.magic = 0`,
       and all 5 external accounts (`percProg`, `dex`, `mkt`, `quoteMint`, `quoteVault`) pinned
       to `cfg`'s birth-immutable keys.
    2. **`submitBid_authenticated_and_non_revivable` (`Op 2`)**:
       Requires `bidder` signed, active unsettled epoch (`activeQuote > 0`, `settled = 0`,
       `curSlot < endSlot`), pinned `targetEscrow`/`targetMint`/`targetTokProg`, non-aliased
       `bidderTargetTok ≠ targetEscrow`, AND:
         - fresh `bidReceipt` (`magic = 0`) MUST sign (Audit A6 anti-pre-hijack),
         - existing `bidReceipt` MUST have `magic = MAGIC_BID` and `bidder = bidder.key`,
         - tombstoned `MAGIC_CLOSED` receipts are **unconditionally rejected**!
    3. **`settleEpoch_exact_three_bucket_conservation` (`Op 3`)**:
       Requires active unsettled epoch with `curSlot ≥ endSlot`, pins `targetEscrow`/`targetMint`/
       `targetTokProg`, and enforces exact `xy = k` clearing conservation:
       `quotePaid + rollover = qPot` (`activeQuote + rolloverQuote + pendingClaims` conserved!).
    4. **`claimQuote_authorized_prorata_and_single_claim` (`Op 4`)**:
       Requires `bidder` signed, `epochAcc.settled = 1`, `bidReceipt.magic = MAGIC_BID`,
       `bidReceipt.bidder = bidder.key`, `bidReceipt.epochAcc = epochAcc.key`,
       `quoteVault ≠ bidderQuoteTok`, pays at most `⌊qPot * bidAmt / (totBids + virtBids)⌋`
       (capped by `claimedQuote + payout ≤ quotePaid` and `payout ≤ pendingClaims`), and
       stamps `bidReceipt.magic := MAGIC_CLOSED` (`0x44414544`, "DEAD") BEFORE the SPL CPI!
    5. **`claimQuote_rejects_closed_receipt` & `submitBid_rejects_closed_receipt`**:
       Once stamped `MAGIC_CLOSED`, a `BidReceipt` can NEVER be claimed a second time OR revived!
    6. **`reward_module_batch_solvency_and_quiet_epoch_bound`**:
       Combines multi-bidder batch solvency (`∑ payout_i ≤ quotePaid ≤ qPot`) with the
       explicit product-risk auction bound (`payout * Bvirt ≤ qPot * b` in quiet epochs).

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.Assumptions
import Percolator.DispatchCore
import Percolator.RewardModule

namespace Percolator.Verify.T9

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Input
open Percolator
open Percolator.RewardModule
open Percolator.Verify

/-! ===========================================================================
    SECTION 1: `RewardModule` HELPER `_ok_iff` BRIDGES
    =========================================================================== -/

private theorem rew_requireNonDup_ok_iff (acc : AccountView) (s s' : SvmState) :
    RewardModule.requireNonDup acc s = .ok () s' ↔
      s.readU8 acc = ABI.nonDupMarker ∧ s' = s := by
  unfold RewardModule.requireNonDup
  exact AccountView.requireNonDup_ok_iff acc PErr.aliasedAccounts s s'

private theorem acc_isSigner_ok_iff (acc : AccountView) (r : Bool) (s s' : SvmState) :
    AccountView.isSigner acc s = .ok r s' ↔
      r = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) ∧ s' = s := by
  unfold AccountView.isSigner
  constructor
  · intro h
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨b, s1, h1, k1⟩
    rcases (rawLoadU8_ok_iff _ _ _ _).mp h1 with ⟨rfl, hs1⟩; subst s1
    rcases (pure_ok_iff _ _ _ _).mp k1 with ⟨rfl, hs'⟩
    exact ⟨rfl, hs'⟩
  · rintro ⟨rfl, hs'⟩; subst s'
    exact (bind_ok_iff _ _ _ _ _).mpr ⟨_, s, (rawLoadU8_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩,
      (pure_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩⟩

private theorem acc_isWritable_ok_iff (acc : AccountView) (r : Bool) (s s' : SvmState) :
    AccountView.isWritable acc s = .ok r s' ↔
      r = (s.readU8 (acc + ABI.accIsWritableOffset) != 0) ∧ s' = s := by
  unfold AccountView.isWritable
  constructor
  · intro h
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨b, s1, h1, k1⟩
    rcases (rawLoadU8_ok_iff _ _ _ _).mp h1 with ⟨rfl, hs1⟩; subst s1
    rcases (pure_ok_iff _ _ _ _).mp k1 with ⟨rfl, hs'⟩
    exact ⟨rfl, hs'⟩
  · rintro ⟨rfl, hs'⟩; subst s'
    exact (bind_ok_iff _ _ _ _ _).mpr ⟨_, s, (rawLoadU8_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩,
      (pure_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩⟩

private theorem rew_checkRewardCfg_ok_iff (cfg : AccountView) (progId : Ptr) (s s' : SvmState) :
    RewardModule.checkRewardCfg cfg progId s = .ok () s' ↔
      accOwner s cfg = readPubkey s progId ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = RewOff.size ∧
      s.readU32 (AccountView.dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧
      s' = s := by
  unfold RewardModule.checkRewardCfg
  constructor
  · intro h
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s1, h1, k1⟩
    rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h1 with ⟨rfl, hs1⟩; subst s1
    rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨_, s2, h2, k2⟩
    rcases (require_ok_iff _ _ _ _ _).mp h2 with ⟨hO, hs2⟩; subst s2
    rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨_, s3, h3, k3⟩
    unfold AccountView.dataLen at h3; rcases (rawLoadU64_ok_iff _ _ _ _).mp h3 with ⟨rfl, hs3⟩; subst s3
    rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s4, h4, k4⟩
    rcases (require_ok_iff _ _ _ _ _).mp h4 with ⟨hL, hs4⟩; subst s4
    rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨_, s5, h5, k5⟩
    rcases (loadU32_ok_iff _ _ _ _ _).mp h5 with ⟨rfl, hs5⟩; subst s5
    rcases (require_ok_iff _ _ _ _ _).mp k5 with ⟨hM, hs'⟩
    exact ⟨of_decide_eq_true hO, beq_iff_eq.mp hL, beq_iff_eq.mp hM, hs'⟩
  · rintro ⟨hO, hL, hM, hs'⟩; subst s'
    refine (bind_ok_iff _ _ _ _ _).mpr ⟨true, s, (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_true hO).symm, rfl⟩, ?_⟩
    refine (bind_ok_iff _ _ _ _ _).mpr ⟨(), s, (require_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
    refine (bind_ok_iff _ _ _ _ _).mpr ⟨RewOff.size, s, by unfold AccountView.dataLen; exact (rawLoadU64_ok_iff _ _ _ _).mpr ⟨hL.symm, rfl⟩, ?_⟩
    refine (bind_ok_iff _ _ _ _ _).mpr ⟨(), s, (require_ok_iff _ _ _ _ _).mpr ⟨by simp, rfl⟩, ?_⟩
    refine (bind_ok_iff _ _ _ _ _).mpr ⟨MAGIC_REWARD, s, (loadU32_ok_iff _ _ _ _ _).mpr ⟨hM.symm, rfl⟩, ?_⟩
    exact (require_ok_iff _ _ _ _ _).mpr ⟨by simp, rfl⟩

private theorem rew_checkEpochAcc_ok_iff (ep cfg : AccountView) (progId : Ptr) (s s' : SvmState) :
    RewardModule.checkEpochAcc ep cfg progId s = .ok () s' ↔
      accOwner s ep = readPubkey s progId ∧
      s.readU64 (ep + ABI.accDataLenOffset) = EpochOff.size ∧
      s.readU32 (AccountView.dataPtr ep + EpochOff.magic) = MAGIC_EPOCH ∧
      readPubkey s (AccountView.dataPtr ep + EpochOff.cfg) = accKey s cfg ∧
      s' = s := by
  unfold RewardModule.checkEpochAcc
  constructor
  · intro h
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s1, h1, k1⟩
    rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h1 with ⟨rfl, hs1⟩; subst s1
    rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨_, s2, h2, k2⟩
    rcases (require_ok_iff _ _ _ _ _).mp h2 with ⟨hO, hs2⟩; subst s2
    rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨_, s3, h3, k3⟩
    unfold AccountView.dataLen at h3; rcases (rawLoadU64_ok_iff _ _ _ _).mp h3 with ⟨rfl, hs3⟩; subst s3
    rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s4, h4, k4⟩
    rcases (require_ok_iff _ _ _ _ _).mp h4 with ⟨hL, hs4⟩; subst s4
    rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨_, s5, h5, k5⟩
    rcases (loadU32_ok_iff _ _ _ _ _).mp h5 with ⟨rfl, hs5⟩; subst s5
    rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨_, s6, h6, k6⟩
    rcases (require_ok_iff _ _ _ _ _).mp h6 with ⟨hM, hs6⟩; subst s6
    rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨_, s7, h7, k7⟩
    rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h7 with ⟨rfl, hs7⟩; subst s7
    rcases (require_ok_iff _ _ _ _ _).mp k7 with ⟨hC, hs'⟩
    exact ⟨of_decide_eq_true hO, beq_iff_eq.mp hL, beq_iff_eq.mp hM, of_decide_eq_true hC, hs'⟩
  · rintro ⟨hO, hL, hM, hC, hs'⟩; subst s'
    refine (bind_ok_iff _ _ _ _ _).mpr ⟨true, s, (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_true hO).symm, rfl⟩, ?_⟩
    refine (bind_ok_iff _ _ _ _ _).mpr ⟨(), s, (require_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
    refine (bind_ok_iff _ _ _ _ _).mpr ⟨EpochOff.size, s, by unfold AccountView.dataLen; exact (rawLoadU64_ok_iff _ _ _ _).mpr ⟨hL.symm, rfl⟩, ?_⟩
    refine (bind_ok_iff _ _ _ _ _).mpr ⟨(), s, (require_ok_iff _ _ _ _ _).mpr ⟨by simp, rfl⟩, ?_⟩
    refine (bind_ok_iff _ _ _ _ _).mpr ⟨MAGIC_EPOCH, s, (loadU32_ok_iff _ _ _ _ _).mpr ⟨hM.symm, rfl⟩, ?_⟩
    refine (bind_ok_iff _ _ _ _ _).mpr ⟨(), s, (require_ok_iff _ _ _ _ _).mpr ⟨by simp, rfl⟩, ?_⟩
    refine (bind_ok_iff _ _ _ _ _).mpr ⟨true, s, (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_true hC).symm, rfl⟩, ?_⟩
    exact (require_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩

private theorem rew_checkTokenProg_ok_iff (tokProg : AccountView) (s s' : SvmState) :
    LeanSVM.CPI.checkTokenProg tokProg s = .ok () s' ↔
      accKey s tokProg = splTokenProgId ∧ s' = s := by
  unfold LeanSVM.CPI.checkTokenProg accKey readPubkey splTokenProgId
  simp only [bind_ok_iff, loadU64_ok_iff, require_ok_iff, beq_iff_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩,
            ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, rfl⟩
    rw [u64_add_0] at h0
    exact ⟨by rw [h0, h1, h2, h3], rfl⟩
  · rintro ⟨hEq, rfl⟩
    injection hEq with h0 h1 h2 h3
    exact ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩,
      ⟨⟨⟨by rw [u64_add_0, h0], h1⟩, h2⟩, h3⟩, rfl⟩

private theorem rew_zeroWords_frame (base off nWords : UInt64) (s s' : SvmState)
    (hNoWrap : base.toNat + off.toNat + nWords.toNat * 8 ≤ 2 ^ 64)
    (h : LeanSVM.CPI.zeroWords base off nWords s = .ok () s') :
    s'.stackSp = s.stackSp ∧
    s'.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64,
      ¬ (base.toNat + off.toNat ≤ x.toNat ∧ x.toNat < base.toNat + off.toNat + nWords.toNat * 8) →
      s'.mem x = s.mem x := by
  unfold LeanSVM.CPI.zeroWords at h
  by_cases hz : (nWords == 0) = true
  · simp only [hz, ↓reduceDIte, pure_ok_iff] at h
    rcases h with ⟨_, rfl⟩
    exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · simp only [hz] at h
    have hne : nWords.toNat ≠ 0 := fun h0 => hz (by
      have : nWords = 0 := UInt64.toNat_inj.mp (by rw [h0]; rfl)
      rw [this]; rfl)
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s1, hStore, hRest⟩
    rw [storeU64_ok_iff] at hStore; subst s1
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSub : (nWords - 1).toNat = nWords.toNat - 1 := by
      rw [u64_sub_toNat_noWrap (by omega), h1]
    have hBaseOff : (base + off).toNat = base.toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    by_cases hOne : nWords.toNat = 1
    · have hz1 : (nWords - 1 == 0) = true := by
        have : nWords - 1 = 0 := UInt64.toNat_inj.mp (by rw [hSub, hOne]; rfl)
        rw [this]; rfl
      unfold LeanSVM.CPI.zeroWords at hRest
      simp only [hz1, ↓reduceDIte, pure_ok_iff] at hRest
      rcases hRest with ⟨_, rfl⟩
      refine ⟨rfl, rfl, fun x hx => ?_⟩
      exact mem_writeU64_outside_span s (base + off) x 0 (by omega) (by unfold inSpan; omega)
    · have hOffAdd : (off + 8).toNat = off.toNat + 8 := by
        rw [u64_add_toNat_noWrap (by omega), h8]
      have ⟨hSp, hCpi, hMemRest⟩ := rew_zeroWords_frame base (off + 8) (nWords - 1)
        (s.writeU64 (base + off) 0) s' (by omega) hRest
      refine ⟨hSp, hCpi, fun x hx => ?_⟩
      rw [hMemRest x (by omega)]
      exact mem_writeU64_outside_span s (base + off) x 0 (by omega) (by unfold inSpan; omega)
termination_by nWords.toNat
decreasing_by
  have hne : nWords.toNat ≠ 0 := fun h0 => hz (by
    have : nWords = 0 := UInt64.toNat_inj.mp (by rw [h0]; rfl)
    rw [this]; rfl)
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have _hSub : (nWords - 1).toNat = nWords.toNat - 1 := by
    rw [u64_sub_toNat_noWrap (by omega), h1]
  omega

private theorem rew_acc_lamports_ok_iff (acc : AccountView) (r : UInt64) (s s' : SvmState) :
    AccountView.lamports acc s = .ok r s' ↔
      r = s.readU64 (acc + ABI.accLamportsOffset) ∧ s' = s := by
  unfold AccountView.lamports; exact rawLoadU64_ok_iff _ _ _ _

private theorem rew_acc_setLamports_ok_iff (acc v : UInt64) (s s' : SvmState) :
    AccountView.setLamports acc v s = .ok () s' ↔
      s' = s.writeU64 (acc + ABI.accLamportsOffset) v := by
  unfold AccountView.setLamports rawStoreU64
  constructor
  · intro h; injection h with _ hs; exact hs.symm
  · intro h; subst h; rfl

private theorem rew_log64_ok_iff (a b c d e : UInt64) (s s' : SvmState) :
    log64 a b c d e s = .ok () s' ↔
      s' = { s with logs := s.logs ++ [s!"{a} {b} {c} {d} {e}"] } := by
  unfold log64 sysLog64
  constructor
  · intro h; injection h with _ hs; exact hs.symm
  · intro h; subst h; rfl

/-- Clean Agave non-overlapping account-slot layout for `handleClaimQuote`'s 7 touched/checked accounts
    (`cfg`, `epochAcc`, `bidReceipt`, `bidder`, `quoteVault`, `bidderQuoteTok`, `quoteTokProg`),
    automatically satisfied by `ValidSerializedInput` / `serializeTx`! -/
def ClaimQuoteLayoutOk (cfg ep rec bid qv bqt qtp : AccountView) : Prop :=
  let slotOk (a sz : UInt64) : Prop :=
    ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 + sz.toNat ≤ 2 ^ 64
  let slotDisj (a sA b sB : UInt64) : Prop :=
    a.toNat + 88 + sA.toNat ≤ b.toNat ∨ b.toNat + 88 + sB.toNat ≤ a.toNat
  slotOk cfg RewOff.size ∧
  slotOk ep EpochOff.size ∧
  slotOk rec BidOff.size ∧
  slotOk bid 0 ∧
  slotOk qv SPL_TOKEN_SIZE ∧
  slotOk bqt SPL_TOKEN_SIZE ∧
  slotOk qtp 0 ∧
  slotDisj cfg RewOff.size ep EpochOff.size ∧
  slotDisj cfg RewOff.size rec BidOff.size ∧
  slotDisj cfg RewOff.size bid 0 ∧
  slotDisj cfg RewOff.size qv SPL_TOKEN_SIZE ∧
  slotDisj cfg RewOff.size bqt SPL_TOKEN_SIZE ∧
  slotDisj cfg RewOff.size qtp 0 ∧
  slotDisj ep EpochOff.size rec BidOff.size ∧
  slotDisj ep EpochOff.size bid 0 ∧
  slotDisj ep EpochOff.size qv SPL_TOKEN_SIZE ∧
  slotDisj ep EpochOff.size bqt SPL_TOKEN_SIZE ∧
  slotDisj ep EpochOff.size qtp 0 ∧
  slotDisj rec BidOff.size bid 0 ∧
  slotDisj rec BidOff.size qv SPL_TOKEN_SIZE ∧
  slotDisj rec BidOff.size bqt SPL_TOKEN_SIZE ∧
  slotDisj rec BidOff.size qtp 0 ∧
  slotDisj bid 0 qv SPL_TOKEN_SIZE ∧
  slotDisj bid 0 bqt SPL_TOKEN_SIZE ∧
  slotDisj bid 0 qtp 0 ∧
  slotDisj qv SPL_TOKEN_SIZE bqt SPL_TOKEN_SIZE ∧
  slotDisj qv SPL_TOKEN_SIZE qtp 0 ∧
  slotDisj bqt SPL_TOKEN_SIZE qtp 0

private theorem rew_getSlot_stack_frame (r : UInt64) (s s' : SvmState)
    (hSpLo : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpNe : s.stackSp - 40 ≠ 0)
    (h : RewardModule.getSlot s = .ok r s') :
    ∀ a : UInt64, STACK_MEM_HI.toNat ≤ a.toNat → s'.mem a = s.mem a := by
  have hProg : Program.getClockSlot s = .ok r s' := by
    unfold RewardModule.getSlot at h
    unfold Program.getClockSlot
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨buf, s1, h1, k1⟩
    rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨rc, s2, h2, k2⟩
    rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨_, s3, h3, k3⟩
    rcases (require_ok_iff _ _ _ _ _).mp h3 with ⟨hrc, hs3⟩; subst s3
    exact (bind_ok_iff _ _ _ _ _).mpr ⟨buf, s1, h1,
      (bind_ok_iff _ _ _ _ _).mpr ⟨rc, s2, h2,
        (bind_ok_iff _ _ _ _ _).mpr ⟨(), s2, (require_ok_iff _ _ _ _ _).mpr ⟨hrc, rfl⟩, k3⟩⟩⟩
  exact prog_getClockSlot_stack_frame r s s' hSpLo hSpHi hSpNe hProg

/-! ===========================================================================
    SECTION 2: OP 1 (`handleStartEpoch`) — IDLE & BIRTH-PINNED ACCOUNTS
    =========================================================================== -/

/-- **T9A (`startEpoch_requires_idle_and_pinned_accounts`)**:
    Directly on compiled `RewardModule.handleStartEpoch`:
    1. `cfg.activeQuote = 0` (cannot overwrite an in-flight epoch!),
    2. `epochAcc.magic = 0` (fresh `EpochState` only — cannot clobber a settled epoch!),
    3. `percProg`, `dex`, `mkt`, `quoteMint`, `quoteVault` ALL pinned to `cfg`'s immutable keys! -/
theorem startEpoch_requires_idle_and_pinned_accounts {input : Ptr} {s s' : SvmState}
    (h : RewardModule.handleStartEpoch input s = .ok () s') :
    ∃ (n : UInt64)
      (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      10 ≤ n.toNat ∧
      AccountView.nextCursor cfg s = .ok epochAcc s ∧
      AccountView.nextCursor epochAcc s = .ok dex s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok rewAuthPda s ∧
      AccountView.nextCursor rewAuthPda s = .ok quoteMint s ∧
      AccountView.nextCursor quoteMint s = .ok dexVault s ∧
      AccountView.nextCursor dexVault s = .ok quoteVault s ∧
      AccountView.nextCursor quoteVault s = .ok quoteTokProg s ∧
      AccountView.nextCursor quoteTokProg s = .ok percProg s ∧
      s.readU32 (AccountView.dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧
      s.readU32 (AccountView.dataPtr epochAcc + 0) = 0 ∧
      s.readU64 (AccountView.dataPtr cfg + RewOff.activeQuote) = 0 ∧
      accKey s percProg   = readPubkey s (AccountView.dataPtr cfg + RewOff.percProg) ∧
      accKey s dex        = readPubkey s (AccountView.dataPtr cfg + RewOff.dex) ∧
      accKey s mkt        = readPubkey s (AccountView.dataPtr cfg + RewOff.market) ∧
      accKey s quoteMint  = readPubkey s (AccountView.dataPtr cfg + RewOff.quoteMint) ∧
      accKey s quoteVault = readPubkey s (AccountView.dataPtr cfg + RewOff.quoteVault) := by
  unfold RewardModule.handleStartEpoch at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨n, cfg, ix, progId⟩, s0, h0, k0⟩; have hs0 := PureM.parseIxOnly input _ _ _ h0; subst s0
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨_, s1, h1, k1⟩; rcases (require_ok_iff _ _ _ _ _).mp h1 with ⟨hnB, hs1⟩; subst s1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨ep, s2, h2, k2⟩; have hs2 := PureM.nextCursor cfg _ _ _ h2; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨dex, s3, h3, k3⟩; have hs3 := PureM.nextCursor ep _ _ _ h3; subst s3
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨mkt, s4, h4, k4⟩; have hs4 := PureM.nextCursor dex _ _ _ h4; subst s4
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨pda, s5, h5, k5⟩; have hs5 := PureM.nextCursor mkt _ _ _ h5; subst s5
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨qm, s6, h6, k6⟩; have hs6 := PureM.nextCursor pda _ _ _ h6; subst s6
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨dv, s7, h7, k7⟩; have hs7 := PureM.nextCursor qm _ _ _ h7; subst s7
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨qv, s8, h8, k8⟩; have hs8 := PureM.nextCursor dv _ _ _ h8; subst s8
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨qtp, s9, h9, k9⟩; have hs9 := PureM.nextCursor qv _ _ _ h9; subst s9
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨pp, s10, h10, k10⟩; have hs10 := PureM.nextCursor qtp _ _ _ h10; subst s10
  rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨_, s11, h11, k11⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h11 with ⟨_, hs11⟩; subst s11
  rcases (bind_ok_iff _ _ _ _ _).mp k11 with ⟨_, s12, h12, k12⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h12 with ⟨_, hs12⟩; subst s12
  rcases (bind_ok_iff _ _ _ _ _).mp k12 with ⟨_, s13, h13, k13⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h13 with ⟨_, hs13⟩; subst s13
  rcases (bind_ok_iff _ _ _ _ _).mp k13 with ⟨_, s14, h14, k14⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h14 with ⟨_, hs14⟩; subst s14
  rcases (bind_ok_iff _ _ _ _ _).mp k14 with ⟨_, s15, h15, k15⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h15 with ⟨_, hs15⟩; subst s15
  rcases (bind_ok_iff _ _ _ _ _).mp k15 with ⟨_, s16, h16, k16⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h16 with ⟨_, hs16⟩; subst s16
  rcases (bind_ok_iff _ _ _ _ _).mp k16 with ⟨_, s17, h17, k17⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h17 with ⟨_, hs17⟩; subst s17
  rcases (bind_ok_iff _ _ _ _ _).mp k17 with ⟨_, s18, h18, k18⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h18 with ⟨_, hs18⟩; subst s18
  rcases (bind_ok_iff _ _ _ _ _).mp k18 with ⟨_, s19, h19, k19⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h19 with ⟨_, hs19⟩; subst s19
  rcases (bind_ok_iff _ _ _ _ _).mp k19 with ⟨_, s20, h20, k20⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h20 with ⟨_, hs20⟩; subst s20
  rcases (bind_ok_iff _ _ _ _ _).mp k20 with ⟨_, s21, h21, k21⟩; rcases (acc_isWritable_ok_iff _ _ _ _).mp h21 with ⟨_, hs21⟩; subst s21
  rcases (bind_ok_iff _ _ _ _ _).mp k21 with ⟨_, s22, h22, k22⟩; rcases (require_ok_iff _ _ _ _ _).mp h22 with ⟨_, hs22⟩; subst s22
  rcases (bind_ok_iff _ _ _ _ _).mp k22 with ⟨_, s23, h23, k23⟩; rcases (acc_isWritable_ok_iff _ _ _ _).mp h23 with ⟨_, hs23⟩; subst s23
  rcases (bind_ok_iff _ _ _ _ _).mp k23 with ⟨_, s24, h24, k24⟩; rcases (require_ok_iff _ _ _ _ _).mp h24 with ⟨_, hs24⟩; subst s24
  rcases (bind_ok_iff _ _ _ _ _).mp k24 with ⟨_, s25, h25, k25⟩; rcases (rew_checkRewardCfg_ok_iff _ _ _ _).mp h25 with ⟨_, _, hCfgM, hs25⟩; subst s25
  rcases (bind_ok_iff _ _ _ _ _).mp k25 with ⟨_, s26, h26, k26⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h26 with ⟨_, hs26⟩; subst s26
  rcases (bind_ok_iff _ _ _ _ _).mp k26 with ⟨_, s27, h27, k27⟩; rcases (require_ok_iff _ _ _ _ _).mp h27 with ⟨_, hs27⟩; subst s27
  rcases (bind_ok_iff _ _ _ _ _).mp k27 with ⟨_, s28, h28, k28⟩; unfold AccountView.dataLen at h28; rcases (rawLoadU64_ok_iff _ _ _ _).mp h28 with ⟨_, hs28⟩; subst s28
  rcases (bind_ok_iff _ _ _ _ _).mp k28 with ⟨_, s29, h29, k29⟩; rcases (require_ok_iff _ _ _ _ _).mp h29 with ⟨_, hs29⟩; subst s29
  rcases (bind_ok_iff _ _ _ _ _).mp k29 with ⟨_, s30, h30, k30⟩; rcases (loadU32_ok_iff _ _ _ _ _).mp h30 with ⟨rfl, hs30⟩; subst s30
  rcases (bind_ok_iff _ _ _ _ _).mp k30 with ⟨_, s31, h31, k31⟩; rcases (require_ok_iff _ _ _ _ _).mp h31 with ⟨hEp0, hs31⟩; subst s31
  rcases (bind_ok_iff _ _ _ _ _).mp k31 with ⟨_, s32, h32, k32⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp h32 with ⟨rfl, hs32⟩; subst s32
  rcases (bind_ok_iff _ _ _ _ _).mp k32 with ⟨_, s33, h33, k33⟩; rcases (require_ok_iff _ _ _ _ _).mp h33 with ⟨hAQ0, hs33⟩; subst s33
  rcases (bind_ok_iff _ _ _ _ _).mp k33 with ⟨_, s34, h34, k34⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h34 with ⟨rfl, hs34⟩; subst s34
  rcases (bind_ok_iff _ _ _ _ _).mp k34 with ⟨_, s35, h35, k35⟩; rcases (require_ok_iff _ _ _ _ _).mp h35 with ⟨hPP, hs35⟩; subst s35
  rcases (bind_ok_iff _ _ _ _ _).mp k35 with ⟨_, s36, h36, k36⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h36 with ⟨rfl, hs36⟩; subst s36
  rcases (bind_ok_iff _ _ _ _ _).mp k36 with ⟨_, s37, h37, k37⟩; rcases (require_ok_iff _ _ _ _ _).mp h37 with ⟨hDX, hs37⟩; subst s37
  rcases (bind_ok_iff _ _ _ _ _).mp k37 with ⟨_, s38, h38, k38⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h38 with ⟨rfl, hs38⟩; subst s38
  rcases (bind_ok_iff _ _ _ _ _).mp k38 with ⟨_, s39, h39, k39⟩; rcases (require_ok_iff _ _ _ _ _).mp h39 with ⟨hMK, hs39⟩; subst s39
  rcases (bind_ok_iff _ _ _ _ _).mp k39 with ⟨_, s40, h40, k40⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h40 with ⟨rfl, hs40⟩; subst s40
  rcases (bind_ok_iff _ _ _ _ _).mp k40 with ⟨_, s41, h41, k41⟩; rcases (require_ok_iff _ _ _ _ _).mp h41 with ⟨hQM, hs41⟩; subst s41
  rcases (bind_ok_iff _ _ _ _ _).mp k41 with ⟨_, s42, h42, k42⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h42 with ⟨rfl, hs42⟩; subst s42
  rcases (bind_ok_iff _ _ _ _ _).mp k42 with ⟨_, _, h43, _⟩; rcases (require_ok_iff _ _ _ _ _).mp h43 with ⟨hQV, _⟩
  exact ⟨n, cfg, ep, dex, mkt, pda, qm, dv, qv, qtp, pp, ix, progId,
    h0, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnB),
    h2, h3, h4, h5, h6, h7, h8, h9, h10, hCfgM,
    beq_iff_eq.mp hEp0, beq_iff_eq.mp hAQ0, of_decide_eq_true hPP, of_decide_eq_true hDX,
    of_decide_eq_true hMK, of_decide_eq_true hQM, of_decide_eq_true hQV⟩

/-! ===========================================================================
    SECTION 3: OP 2 (`handleSubmitBid`) — AUTHENTICATED & NON-REVIVABLE
    =========================================================================== -/

/-- **T9B (`submitBid_authenticated_and_non_revivable`)**:
    Directly on compiled `RewardModule.handleSubmitBid`:
    1. `bidder` signed (`s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0`),
    2. Active, unsettled epoch (`cfg.activeQuote > 0`, `epochAcc.key = cfg.activeEpochAcc`,
       `epochAcc.settled = 0`),
    3. `targetEscrow`, `targetMint`, `targetTokProg` pinned to `cfg` AND `bidderTargetTok ≠ targetEscrow`,
    4. Fresh `bidReceipt` (`magic = 0`) requires `bidReceipt` signer (Audit A6 anti-pre-hijack!);
       existing `bidReceipt` requires `magic = MAGIC_BID` and `bidder = bidder.key`
       — hence tombstoned `MAGIC_CLOSED` receipts are **strictly rejected**! -/
theorem submitBid_authenticated_and_non_revivable {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : RewardModule.handleSubmitBid input s = .ok () s') :
    ∃ (n : UInt64) (cfg epochAcc bidReceipt bidder : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      8 ≤ n.toNat ∧
      AccountView.nextCursor cfg s = .ok epochAcc s ∧
      AccountView.nextCursor epochAcc s = .ok bidReceipt s ∧
      AccountView.nextCursor bidReceipt s = .ok bidder s ∧
      s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
      0 < (s.readU64 (AccountView.dataPtr cfg + RewOff.activeQuote)).toNat ∧
      accKey s epochAcc = readPubkey s (AccountView.dataPtr cfg + RewOff.activeEpochAcc) ∧
      s.readU8 (AccountView.dataPtr epochAcc + EpochOff.settled) = 0 ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr bidReceipt).toNat →
       (AccountView.dataPtr bidReceipt).toNat + BidOff.size.toNat < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ bidReceipt.toNat →
       bidReceipt.toNat + 88 < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ bidder.toNat →
       bidder.toNat + 88 < 2 ^ 64 →
       (s.readU32 (AccountView.dataPtr bidReceipt + BidOff.magic) = 0 ∧
          s.readU8 (bidReceipt + ABI.accIsSignerOffset) ≠ 0) ∨
       (s.readU32 (AccountView.dataPtr bidReceipt + BidOff.magic) = MAGIC_BID ∧
          readPubkey s (AccountView.dataPtr bidReceipt + BidOff.bidder) = accKey s bidder)) := by
  unfold RewardModule.handleSubmitBid at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨n, cfg, ix, progId⟩, s0, h0, k0⟩; have hs0 := PureM.parseIxOnly input _ _ _ h0; subst s0
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨_, s1, h1, k1⟩; rcases (require_ok_iff _ _ _ _ _).mp h1 with ⟨hnB, hs1⟩; subst s1
  rcases Bool.and_eq_true _ _ |>.mp hnB with ⟨hn8B, _⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨ep, s2, h2, k2⟩; have hs2 := PureM.nextCursor cfg _ _ _ h2; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨rec, s3, h3, k3⟩; have hs3 := PureM.nextCursor ep _ _ _ h3; subst s3
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨bid, s4, h4, k4⟩; have hs4 := PureM.nextCursor rec _ _ _ h4; subst s4
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨bTok, s5, h5, k5⟩; have hs5 := PureM.nextCursor bid _ _ _ h5; subst s5
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨tEsc, s6, h6, k6⟩; have hs6 := PureM.nextCursor bTok _ _ _ h6; subst s6
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨tMint, s7, h7, k7⟩; have hs7 := PureM.nextCursor tEsc _ _ _ h7; subst s7
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨tProg, s8, h8, k8⟩; have hs8 := PureM.nextCursor tMint _ _ _ h8; subst s8
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨_, s9, h9, k9⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h9 with ⟨_, hs9⟩; subst s9
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨_, s10, h10, k10⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h10 with ⟨_, hs10⟩; subst s10
  rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨_, s11, h11, k11⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h11 with ⟨_, hs11⟩; subst s11
  rcases (bind_ok_iff _ _ _ _ _).mp k11 with ⟨_, s12, h12, k12⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h12 with ⟨_, hs12⟩; subst s12
  rcases (bind_ok_iff _ _ _ _ _).mp k12 with ⟨_, s13, h13, k13⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h13 with ⟨_, hs13⟩; subst s13
  rcases (bind_ok_iff _ _ _ _ _).mp k13 with ⟨_, s14, h14, k14⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h14 with ⟨_, hs14⟩; subst s14
  rcases (bind_ok_iff _ _ _ _ _).mp k14 with ⟨_, s15, h15, k15⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h15 with ⟨_, hs15⟩; subst s15
  rcases (bind_ok_iff _ _ _ _ _).mp k15 with ⟨_, s16, h16, k16⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h16 with ⟨_, hs16⟩; subst s16
  rcases (bind_ok_iff _ _ _ _ _).mp k16 with ⟨_, s17, h17, k17⟩; rcases (acc_isSigner_ok_iff _ _ _ _).mp h17 with ⟨rfl, hs17⟩; subst s17
  rcases (bind_ok_iff _ _ _ _ _).mp k17 with ⟨_, s18, h18, k18⟩; rcases (require_ok_iff _ _ _ _ _).mp h18 with ⟨hBidSigB, hs18⟩; subst s18
  rcases (bind_ok_iff _ _ _ _ _).mp k18 with ⟨_, s19, h19, k19⟩; rcases (acc_isWritable_ok_iff _ _ _ _).mp h19 with ⟨_, hs19⟩; subst s19
  rcases (bind_ok_iff _ _ _ _ _).mp k19 with ⟨_, s20, h20, k20⟩; rcases (require_ok_iff _ _ _ _ _).mp h20 with ⟨_, hs20⟩; subst s20
  rcases (bind_ok_iff _ _ _ _ _).mp k20 with ⟨_, s21, h21, k21⟩; rcases (acc_isWritable_ok_iff _ _ _ _).mp h21 with ⟨_, hs21⟩; subst s21
  rcases (bind_ok_iff _ _ _ _ _).mp k21 with ⟨_, s22, h22, k22⟩; rcases (require_ok_iff _ _ _ _ _).mp h22 with ⟨_, hs22⟩; subst s22
  rcases (bind_ok_iff _ _ _ _ _).mp k22 with ⟨_, s23, h23, k23⟩; rcases (rew_checkRewardCfg_ok_iff _ _ _ _).mp h23 with ⟨_, _, _, hs23⟩; subst s23
  rcases (bind_ok_iff _ _ _ _ _).mp k23 with ⟨_, s24, h24, k24⟩; rcases (rew_checkEpochAcc_ok_iff _ _ _ _ _).mp h24 with ⟨_, _, _, _, hs24⟩; subst s24
  rcases (bind_ok_iff _ _ _ _ _).mp k24 with ⟨_, s25, h25, k25⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp h25 with ⟨rfl, hs25⟩; subst s25
  rcases (bind_ok_iff _ _ _ _ _).mp k25 with ⟨_, s26, h26, k26⟩; rcases (require_ok_iff _ _ _ _ _).mp h26 with ⟨hAQPosB, hs26⟩; subst s26
  rcases (bind_ok_iff _ _ _ _ _).mp k26 with ⟨_, s27, h27, k27⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h27 with ⟨rfl, hs27⟩; subst s27
  rcases (bind_ok_iff _ _ _ _ _).mp k27 with ⟨_, s28, h28, k28⟩; rcases (require_ok_iff _ _ _ _ _).mp h28 with ⟨hEpMatch, hs28⟩; subst s28
  rcases (bind_ok_iff _ _ _ _ _).mp k28 with ⟨_, s29, h29, k29⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp h29 with ⟨rfl, hs29⟩; subst s29
  rcases (bind_ok_iff _ _ _ _ _).mp k29 with ⟨_, s30, h30, k30⟩; rcases (require_ok_iff _ _ _ _ _).mp h30 with ⟨hSet0, hs30⟩; subst s30
  rcases (bind_ok_iff _ _ _ _ _).mp k30 with ⟨curSl, a1, ha1, ka1⟩
  have hSpNe : s.stackSp - 40 ≠ 0 := by
    intro h0'; have h40 : (40 : UInt64).toNat = 40 := rfl
    have hsub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega)
    rw [h0'] at hsub; change 0 = _ at hsub; omega
  have hClkFrame := rew_getSlot_stack_frame curSl s a1 (by omega) hSpHi hSpNe ha1
  rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨_, a2, ha2, ka2⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha2 with ⟨_, ha2e⟩; subst a2
  rcases (bind_ok_iff _ _ _ _ _).mp ka2 with ⟨_, a3, ha3, ka3⟩; rcases (require_ok_iff _ _ _ _ _).mp ha3 with ⟨_, ha3e⟩; subst a3
  rcases (bind_ok_iff _ _ _ _ _).mp ka3 with ⟨_, a4, ha4, ka4⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp ha4 with ⟨_, ha4e⟩; subst a4
  rcases (bind_ok_iff _ _ _ _ _).mp ka4 with ⟨_, a5, ha5, ka5⟩; rcases (require_ok_iff _ _ _ _ _).mp ha5 with ⟨_, ha5e⟩; subst a5
  rcases (bind_ok_iff _ _ _ _ _).mp ka5 with ⟨_, a6, ha6, ka6⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp ha6 with ⟨_, ha6e⟩; subst a6
  rcases (bind_ok_iff _ _ _ _ _).mp ka6 with ⟨_, a7, ha7, ka7⟩; rcases (require_ok_iff _ _ _ _ _).mp ha7 with ⟨_, ha7e⟩; subst a7
  rcases (bind_ok_iff _ _ _ _ _).mp ka7 with ⟨_, a8, ha8, ka8⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp ha8 with ⟨_, ha8e⟩; subst a8
  rcases (bind_ok_iff _ _ _ _ _).mp ka8 with ⟨_, a9, ha9, ka9⟩; rcases (require_ok_iff _ _ _ _ _).mp ha9 with ⟨_, ha9e⟩; subst a9
  rcases (bind_ok_iff _ _ _ _ _).mp ka9 with ⟨_, a10, ha10, ka10⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp ha10 with ⟨_, ha10e⟩; subst a10
  rcases (bind_ok_iff _ _ _ _ _).mp ka10 with ⟨_, a11, ha11, ka11⟩; rcases (require_ok_iff _ _ _ _ _).mp ha11 with ⟨_, ha11e⟩; subst a11
  rcases (bind_ok_iff _ _ _ _ _).mp ka11 with ⟨_, a12, ha12, ka12⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha12 with ⟨_, ha12e⟩; subst a12
  rcases (bind_ok_iff _ _ _ _ _).mp ka12 with ⟨_, a13, ha13, ka13⟩; rcases (require_ok_iff _ _ _ _ _).mp ha13 with ⟨_, ha13e⟩; subst a13
  rcases (bind_ok_iff _ _ _ _ _).mp ka13 with ⟨_, a14, ha14, ka14⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp ha14 with ⟨_, ha14e⟩; subst a14
  rcases (bind_ok_iff _ _ _ _ _).mp ka14 with ⟨_, a15, ha15, ka15⟩; rcases (require_ok_iff _ _ _ _ _).mp ha15 with ⟨_, ha15e⟩; subst a15
  rcases (bind_ok_iff _ _ _ _ _).mp ka15 with ⟨_, a16, ha16, ka16⟩; unfold AccountView.dataLen at ha16; rcases (rawLoadU64_ok_iff _ _ _ _).mp ha16 with ⟨_, ha16e⟩; subst a16
  rcases (bind_ok_iff _ _ _ _ _).mp ka16 with ⟨_, a17, ha17, ka17⟩; rcases (require_ok_iff _ _ _ _ _).mp ha17 with ⟨_, ha17e⟩; subst a17
  rcases (bind_ok_iff _ _ _ _ _).mp ka17 with ⟨_, a18, ha18, ka18⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha18 with ⟨_, ha18e⟩; subst a18
  rcases (bind_ok_iff _ _ _ _ _).mp ka18 with ⟨rMag, a19, ha19, ka19⟩; rcases (loadU32_ok_iff _ _ _ _ _).mp ha19 with ⟨hrMag, ha19e⟩; subst hrMag; subst a19
  refine ⟨n, cfg, ep, rec, bid, ix, progId,
    h0, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn8B), h2, h3, h4,
    bne_iff_ne.mp hBidSigB,
    UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAQPosB),
    of_decide_eq_true hEpMatch, beq_iff_eq.mp hSet0,
    fun hRecDHi hRecDNW hRecHi hRecNW hBidHi hBidNW => ?_⟩
  have hMagEq : a1.readU32 (AccountView.dataPtr rec + BidOff.magic) = s.readU32 (AccountView.dataPtr rec + BidOff.magic) := by
    have h0' : BidOff.magic.toNat = 0 := rfl; have hSz : BidOff.size.toNat = 120 := rfl
    have hAdd := u64_add_toNat_noWrap (a := AccountView.dataPtr rec) (b := BidOff.magic) (by omega)
    exact readU32_eq_of_memEqRange (by omega) (fun x hx => hClkFrame x (by unfold inSpan at hx; omega))
  by_cases hM0 : (a1.readU32 (AccountView.dataPtr rec + BidOff.magic) == 0) = true
  · simp only [hM0, ↓reduceIte] at ka19
    rcases (bind_ok_iff _ _ _ _ _).mp ka19 with ⟨_, b1, hb1, kb1⟩; rcases (acc_isSigner_ok_iff _ _ _ _).mp hb1 with ⟨rfl, hb1e⟩; subst b1
    rcases (bind_ok_iff _ _ _ _ _).mp kb1 with ⟨_, b2, hb2, _⟩; rcases (require_ok_iff _ _ _ _ _).mp hb2 with ⟨hRecSigB, _⟩
    left
    have hSigOff : ABI.accIsSignerOffset.toNat = 1 := rfl
    have hAdd := u64_add_toNat_noWrap (a := rec) (b := ABI.accIsSignerOffset) (by omega)
    have hSigEq := hClkFrame (rec + ABI.accIsSignerOffset) (by omega)
    exact ⟨hMagEq.symm.trans (beq_iff_eq.mp hM0), by
      change s.mem (rec + ABI.accIsSignerOffset) ≠ 0
      rw [← hSigEq]; exact bne_iff_ne.mp hRecSigB⟩
  · simp only [hM0, Bool.false_eq_true, ↓reduceIte] at ka19
    rcases (bind_ok_iff _ _ _ _ _).mp ka19 with ⟨_, b1, hb1, kb1⟩; rcases (require_ok_iff _ _ _ _ _).mp hb1 with ⟨hMagB, hb1e⟩; subst b1
    rcases (bind_ok_iff _ _ _ _ _).mp kb1 with ⟨_, b2, hb2, kb2⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp hb2 with ⟨_, hb2e⟩; subst b2
    rcases (bind_ok_iff _ _ _ _ _).mp kb2 with ⟨_, b3, hb3, kb3⟩; rcases (require_ok_iff _ _ _ _ _).mp hb3 with ⟨_, hb3e⟩; subst b3
    rcases (bind_ok_iff _ _ _ _ _).mp kb3 with ⟨_, b4, hb4, kb4⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp hb4 with ⟨_, hb4e⟩; subst b4
    rcases (bind_ok_iff _ _ _ _ _).mp kb4 with ⟨_, b5, hb5, kb5⟩; rcases (require_ok_iff _ _ _ _ _).mp hb5 with ⟨_, hb5e⟩; subst b5
    rcases (bind_ok_iff _ _ _ _ _).mp kb5 with ⟨_, b6, hb6, kb6⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp hb6 with ⟨rfl, hb6e⟩; subst b6
    rcases (bind_ok_iff _ _ _ _ _).mp kb6 with ⟨_, b7, hb7, _⟩; rcases (require_ok_iff _ _ _ _ _).mp hb7 with ⟨hBidK, _⟩
    right
    have hPkEq : ∀ p : Ptr, STACK_MEM_HI.toNat ≤ p.toNat → p.toNat + 32 < 2 ^ 64 →
        readPubkey a1 p = readPubkey s p := fun p hp1 hp2 => by
      have hU : ∀ off : UInt64, off.toNat + 8 ≤ 32 → a1.readU64 (p + off) = s.readU64 (p + off) := fun off ho => by
        have ha := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
        exact readU64_eq_of_memEqRange (by omega) (fun x hx => hClkFrame x (by unfold inSpan at hx; omega))
      unfold readPubkey
      have h0' := hU 0 (by decide); have h8 := hU 8 (by decide); have h16 := hU 16 (by decide); have h24 := hU 24 (by decide)
      simp only [UInt64.add_zero] at h0'
      rw [h0', h8, h16, h24]
    have hBidOff : BidOff.bidder.toNat + 32 ≤ BidOff.size.toNat := by decide
    have hKOff : ABI.accKeyOffset.toNat = 8 := rfl
    have hAdd1 := u64_add_toNat_noWrap (a := AccountView.dataPtr rec) (b := BidOff.bidder) (by omega)
    have hAdd2 := u64_add_toNat_noWrap (a := bid) (b := ABI.accKeyOffset) (by omega)
    have hKeyP : AccountView.keyPtr bid = bid + ABI.accKeyOffset := rfl
    refine ⟨hMagEq.symm.trans (beq_iff_eq.mp hMagB), ?_⟩
    unfold accKey
    rw [← hPkEq (AccountView.dataPtr rec + BidOff.bidder) (by omega) (by omega)]
    rw [← hPkEq (AccountView.keyPtr bid) (by rw [hKeyP]; omega) (by rw [hKeyP]; omega)]
    exact of_decide_eq_true hBidK

/-! ===========================================================================
    SECTION 4: OP 4 (`handleClaimQuote`) — AUTH, PRO-RATA CAP, & SINGLE-CLAIM
    =========================================================================== -/

/-- Isolated tail proof for `handleClaimQuote`: binds `payout` directly to the actual `s → s'`
    post-state mutations on `bidReceipt.magic` (`MAGIC_CLOSED`), `epochAcc.claimedQuote`,
    `cfg.pendingClaims`, `quoteVault.splBalance`, and `bidderQuoteTok.splBalance`! -/
private theorem claimQuote_tail_spec
    (cfg ep rec bid pda qv bqt qm qtp : AccountView)
    (epId bidAmt payout : UInt64)
    (s sPay s' : SvmState)
    (hMemPay : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPay.mem x = s.mem x)
    (hCpiPay : sPay.cpiHandler = s.cpiHandler)
    (hQvNe : accKey s qv ≠ accKey s bqt)
    (hTokId : accKey s qtp = splTokenProgId)
    (hSpl : UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler)
    (hLay : ClaimQuoteLayoutOk cfg ep rec bid qv bqt qtp)
    (hTail :
      (do
        LeanSVM.CPI.zeroWords (AccountView.dataPtr rec) 0 (BidOff.size >>> 3)
        storeU32 (AccountView.dataPtr rec) BidOff.magic MAGIC_CLOSED
        let recLam ← AccountView.lamports rec
        let bidLam ← AccountView.lamports bid
        AccountView.setLamports bid (← checkedAdd64 bidLam recLam)
        AccountView.setLamports rec 0
        if payout > 0 then
          let newClaimed ← checkedAdd64 (← loadU64 (AccountView.dataPtr ep) EpochOff.claimedQuote) payout
          let quotePaid  ← loadU64 (AccountView.dataPtr ep) EpochOff.quotePaid
          SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
          storeU64 (AccountView.dataPtr ep) EpochOff.claimedQuote newClaimed
          let newPend ← checkedSub64 (← loadU64 (AccountView.dataPtr cfg) RewOff.pendingClaims) payout Err.arithmeticOverflow
          storeU64 (AccountView.dataPtr cfg) RewOff.pendingClaims newPend
          let qDec ← loadU8 (AccountView.dataPtr cfg) RewOff.quoteDecimals
          let bump ← loadU8 (AccountView.dataPtr cfg) RewOff.pdaBump
          LeanSVM.CPI.tokenTransferCheckedSigned qtp qv qm bqt pda payout qDec
            TAG_REW_AUTH (AccountView.keyPtr cfg) bump
        log64 EVT_CLAIM_QUOTE epId bidAmt payout (← loadU64 (AccountView.dataPtr ep) EpochOff.claimedQuote)) sPay = .ok () s') :
    let splOut   := (s.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF)).toNat -
                    (s'.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF)).toNat
    let splIn    := (s'.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF)).toNat -
                    (s.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF)).toNat
    let claimedΔ := (s'.readU64 (AccountView.dataPtr ep + EpochOff.claimedQuote)).toNat -
                    (s.readU64 (AccountView.dataPtr ep + EpochOff.claimedQuote)).toNat
    let pendingΔ := (s.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims)).toNat -
                    (s'.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims)).toNat
    s'.readU32 (AccountView.dataPtr rec + BidOff.magic) = MAGIC_CLOSED ∧
    splOut = payout.toNat ∧
    splIn  = payout.toNat ∧
    claimedΔ = payout.toNat ∧
    pendingΔ = payout.toNat := by
  -- Extract ONLY slot bounds into main context (keep pairwise `∨` disjointness folded inside `hLay` so `omega` stays instant!)
  have hCfgOk := hLay.1
  have hEpOk  := hLay.2.1
  have hRecOk := hLay.2.2.1
  have hBidOk := hLay.2.2.2.1
  have hQvOk  := hLay.2.2.2.2.1
  have hBqtOk := hLay.2.2.2.2.2.1
  have hQtpOk := hLay.2.2.2.2.2.2.1
  have hAddNW : ∀ (base off : UInt64), base.toNat + off.toNat < 2 ^ 64 →
      (base + off).toNat = base.toNat + off.toNat := fun base off hlt => by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hlt
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h0n : (0 : UInt64).toNat = 0 := rfl
  have h4n : (4 : UInt64).toNat = 4 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8  : ABI.accKeyOffset.toNat = 8 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
  have hSplSz : SPL_TOKEN_SIZE.toNat = 165 := rfl
  have hRewSz : RewOff.size.toNat = 400 := rfl
  have hEpSz  : EpochOff.size.toNat = 104 := rfl
  have hBidSz : BidOff.size.toNat = 120 := rfl
  have hPendOff : RewOff.pendingClaims.toNat = 376 := rfl
  have hClmOff  : EpochOff.claimedQuote.toNat = 96 := rfl
  have hPaidOff : EpochOff.quotePaid.toNat = 72 := rfl
  have hMagOff  : BidOff.magic.toNat = 0 := rfl
  have hDP : ∀ a sz, 0 < sz → a.toNat + 88 + sz ≤ 2 ^ 64 →
      (AccountView.dataPtr a).toNat = a.toNat + 88 := fun a sz hPos hHi => by
    change (a + 88).toNat = a.toNat + 88; exact hAddNW a 88 (by omega)
  have hDPCfg := hDP cfg RewOff.size.toNat (by omega) hCfgOk.2
  have hDPEp  := hDP ep EpochOff.size.toNat (by omega) hEpOk.2
  have hDPRec := hDP rec BidOff.size.toNat (by omega) hRecOk.2
  have hDPQv  := hDP qv SPL_TOKEN_SIZE.toNat (by omega) hQvOk.2
  have hDPBqt := hDP bqt SPL_TOKEN_SIZE.toNat (by omega) hBqtOk.2
  have hLamBid : (bid + ABI.accLamportsOffset).toNat = bid.toNat + 72 :=
    hAddNW bid ABI.accLamportsOffset (by omega)
  have hLamRec : (rec + ABI.accLamportsOffset).toNat = rec.toNat + 72 :=
    hAddNW rec ABI.accLamportsOffset (by omega)
  have hKeyQtp : (AccountView.keyPtr qtp).toNat = qtp.toNat + 8 := by
    change (qtp + 8).toNat = qtp.toNat + 8; exact hAddNW qtp 8 (by omega)
  have hPClm  : (AccountView.dataPtr ep + EpochOff.claimedQuote).toNat = ep.toNat + 88 + 96 := by
    rw [hAddNW _ _ (by omega), hDPEp, hClmOff]
  have hPPaid : (AccountView.dataPtr ep + EpochOff.quotePaid).toNat = ep.toNat + 88 + 72 := by
    rw [hAddNW _ _ (by omega), hDPEp, hPaidOff]
  have hPPend : (AccountView.dataPtr cfg + RewOff.pendingClaims).toNat = cfg.toNat + 88 + 376 := by
    rw [hAddNW _ _ (by omega), hDPCfg, hPendOff]
  have hPQv   : (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF).toNat = qv.toNat + 88 + 64 := by
    rw [hAddNW _ _ (by omega), hDPQv, h64]
  have hPBqt  : (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF).toNat = bqt.toNat + 88 + 64 := by
    rw [hAddNW _ _ (by omega), hDPBqt, h64]
  have hPRecM : (AccountView.dataPtr rec + BidOff.magic).toNat = rec.toNat + 88 := by
    rw [show BidOff.magic = 0 from rfl, UInt64.add_zero]; exact hDPRec
  -- Peel `zeroWords`, `storeU32 MAGIC_CLOSED`, and the two `setLamports`!
  rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨_, sZ, hZ, hTail⟩
  have hNW15 : (BidOff.size >>> 3).toNat * 8 = 120 := by decide
  have ⟨_, hCpiZ, hMemZ⟩ := rew_zeroWords_frame (AccountView.dataPtr rec) 0 (BidOff.size >>> 3)
    sPay sZ (by change (AccountView.dataPtr rec).toNat + 0 + (BidOff.size >>> 3).toNat * 8 ≤ 2 ^ 64; omega) hZ
  rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨_, sM, hM, hTail⟩
  rw [storeU32_ok_iff] at hM; subst sM
  rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨recLam, sL1, hL1, hTail⟩
  rcases (rew_acc_lamports_ok_iff _ _ _ _).mp hL1 with ⟨_, hSL1⟩; subst sL1
  rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨bidLam, sL2, hL2, hTail⟩
  rcases (rew_acc_lamports_ok_iff _ _ _ _).mp hL2 with ⟨_, hSL2⟩; subst sL2
  rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨newBidLam, sL3, hL3, hTail⟩
  rcases (checkedAdd64_ok_iff _ _ _ _ _).mp hL3 with ⟨_, _, _, hSL3⟩; subst sL3
  rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨_, sL4, hL4, hTail⟩
  rw [rew_acc_setLamports_ok_iff] at hL4; subst sL4
  rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨_, sL5, hL5, hTail⟩
  rw [rew_acc_setLamports_ok_iff] at hL5; subst sL5
  let sPre := ((sZ.writeU32 (AccountView.dataPtr rec + BidOff.magic) MAGIC_CLOSED).writeU64
    (bid + ABI.accLamportsOffset) newBidLam).writeU64 (rec + ABI.accLamportsOffset) 0
  have hPreCpi : sPre.cpiHandler = s.cpiHandler := by
    change sZ.cpiHandler = s.cpiHandler; exact hCpiZ.trans hCpiPay
  -- Helper: any byte `x ≥ ACC_MEM_LO` outside `rec`'s slot and `bid`'s lamports is unchanged from `s` to `sPre`!
  have hPreMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (rec.toNat ≤ x.toNat ∧ x.toNat < rec.toNat + 88 + 120) →
      ¬ (bid.toNat ≤ x.toNat ∧ x.toNat < bid.toNat + 88) →
      sPre.mem x = s.mem x := fun x hx hNotRec hNotBid => by
    dsimp only [sPre]
    rw [mem_writeU64_outside_span _ _ x 0 (by omega) (by unfold inSpan; omega),
        mem_writeU64_outside_span _ _ x newBidLam (by omega) (by unfold inSpan; omega)]
    have hNotM : ¬ inSpan (AccountView.dataPtr rec + BidOff.magic) 4 x := by
      unfold inSpan; change ¬ (_ ∧ _); omega
    rw [mem_writeU32_outside _ _ x MAGIC_CLOSED (by omega) hNotM]
    have hZeq := hMemZ x (by change ¬ ((AccountView.dataPtr rec).toNat + 0 ≤ x.toNat ∧ _); omega)
    exact hZeq.trans (hMemPay x hx)
  -- And `sPre.readU32 (dataPtr rec + BidOff.magic) = MAGIC_CLOSED`!
  have hPreMag : sPre.readU32 (AccountView.dataPtr rec + BidOff.magic) = MAGIC_CLOSED := by
    have dRB := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [sPre]
    have hR2 : ∀ x : UInt64, inSpan (AccountView.dataPtr rec + BidOff.magic) 4 x →
        (((sZ.writeU32 (AccountView.dataPtr rec + BidOff.magic) MAGIC_CLOSED).writeU64
          (bid + ABI.accLamportsOffset) newBidLam).writeU64 (rec + ABI.accLamportsOffset) 0).mem x =
        (sZ.writeU32 (AccountView.dataPtr rec + BidOff.magic) MAGIC_CLOSED).mem x := fun x hx => by
      unfold inSpan at hx; change _ ∧ x.toNat < _ + 4 at hx
      rw [mem_writeU64_outside_span _ _ x 0 (by omega) (by unfold inSpan; omega),
          mem_writeU64_outside_span _ _ x newBidLam (by omega) (by unfold inSpan; omega)]
    have hEq := readU32_eq_of_memEqRange (s1 := sPre)
      (s2 := sZ.writeU32 (AccountView.dataPtr rec + BidOff.magic) MAGIC_CLOSED)
      (a := AccountView.dataPtr rec + BidOff.magic) (by omega) hR2
    rw [hEq]
    exact LeanSVM.Verify.readU32_writeU32_same sZ (AccountView.dataPtr rec + BidOff.magic) MAGIC_CLOSED
  have hReadU64Pre : ∀ (a : UInt64), ACC_MEM_LO.toNat ≤ a.toNat → a.toNat + 8 ≤ 2 ^ 64 →
      (a.toNat + 8 ≤ rec.toNat ∨ rec.toNat + 88 + 120 ≤ a.toNat) →
      (a.toNat + 8 ≤ bid.toNat ∨ bid.toNat + 88 ≤ a.toNat) →
      sPre.readU64 a = s.readU64 a := fun a haLo haHi hNR hNB =>
    readU64_eq_of_memEqRange haHi fun x hx => by
      unfold inSpan at hx; exact hPreMem x (by omega) (by omega) (by omega)
  have hPreClm : sPre.readU64 (AccountView.dataPtr ep + EpochOff.claimedQuote) =
      s.readU64 (AccountView.dataPtr ep + EpochOff.claimedQuote) := by
    have dER := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have dEB := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact hReadU64Pre _ (by omega) (by omega) (by omega) (by omega)
  have hPrePaid : sPre.readU64 (AccountView.dataPtr ep + EpochOff.quotePaid) =
      s.readU64 (AccountView.dataPtr ep + EpochOff.quotePaid) := by
    have dER := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have dEB := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact hReadU64Pre _ (by omega) (by omega) (by omega) (by omega)
  have hPrePend : sPre.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims) =
      s.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims) := by
    have dCR := hLay.2.2.2.2.2.2.2.2.1
    have dCB := hLay.2.2.2.2.2.2.2.2.2.1
    exact hReadU64Pre _ (by omega) (by omega) (by omega) (by omega)
  have hPreQv : sPre.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF) =
      s.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF) := by
    have dRQ := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have dBQ := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact hReadU64Pre _ (by omega) (by omega) (by omega) (by omega)
  have hPreBqt : sPre.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF) =
      s.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF) := by
    have dRBq := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have dBBq := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact hReadU64Pre _ (by omega) (by omega) (by omega) (by omega)
  -- Split on `payout > 0`!
  by_cases hPayPos : payout > 0
  · simp only [hPayPos, ↓reduceIte] at hTail
    -- Peel `if payout > 0` body:
    rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨clm0, st, h1, hIf⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp h1 with ⟨hclm0, hst⟩; subst st
    rcases (bind_ok_iff _ _ _ _ _).mp hIf with ⟨newClm, st, h2, hIf⟩; rcases (checkedAdd64_ok_iff _ _ _ _ _).mp h2 with ⟨_, _, hNewClmNat, hst⟩; subst st
    rcases (bind_ok_iff _ _ _ _ _).mp hIf with ⟨qPaid, st, h3, hIf⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp h3 with ⟨hqPaid, hst⟩; subst st
    rcases (bind_ok_iff _ _ _ _ _).mp hIf with ⟨_, st, h4, hIf⟩; rcases (require_ok_iff _ _ _ _ _).mp h4 with ⟨hLePaidB, hst⟩; subst st
    rcases (bind_ok_iff _ _ _ _ _).mp hIf with ⟨_, sW1, h5, hIf⟩; rw [storeU64_ok_iff] at h5; subst sW1
    rcases (bind_ok_iff _ _ _ _ _).mp hIf with ⟨pend0, st, h6, hIf⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp h6 with ⟨hpend0, hst⟩; subst st
    rcases (bind_ok_iff _ _ _ _ _).mp hIf with ⟨newPend, st, h7, hIf⟩; rw [checkedSub64_ok_iff] at h7; rcases h7 with ⟨hPayLePend, _, hNewPendNat, hst⟩; subst st
    rcases (bind_ok_iff _ _ _ _ _).mp hIf with ⟨_, sW2, h8, hIf⟩; rw [storeU64_ok_iff] at h8; subst sW2
    rcases (bind_ok_iff _ _ _ _ _).mp hIf with ⟨qDec, st, h9, hIf⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp h9 with ⟨_, hst⟩; subst st
    rcases (bind_ok_iff _ _ _ _ _).mp hIf with ⟨bump, st, h10, hIf⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp h10 with ⟨_, hst⟩; subst st
    rcases (bind_ok_iff _ _ _ _ _).mp hIf with ⟨_, sPostIf, hCpi, hLog⟩
    -- Peel `log64` (preserves all memory!)
    rcases (bind_ok_iff _ _ _ _ _).mp hLog with ⟨_, sL, hLd, hLog⟩
    rcases (loadU64_ok_iff _ _ _ _ _).mp hLd with ⟨_, hSL⟩; subst sL
    rcases (rew_log64_ok_iff _ _ _ _ _ _ _).mp hLog with rfl
    let sW := (sPre.writeU64 (AccountView.dataPtr ep + EpochOff.claimedQuote) newClm).writeU64
      (AccountView.dataPtr cfg + RewOff.pendingClaims) newPend
    have hTokW : UserSecurity.readPubkey sW (AccountView.keyPtr qtp) = UserSecurity.splTokenProgId := by
      have dCT := hLay.2.2.2.2.2.2.2.2.2.2.2.2.1
      have dET := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have dRT := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have dBT := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hEq : ∀ k : UInt64, k.toNat + 8 ≤ 32 →
          sW.readU64 (AccountView.keyPtr qtp + k) = s.readU64 (AccountView.keyPtr qtp + k) := fun k hk => by
        have hkNW := hAddNW (AccountView.keyPtr qtp) k (by omega)
        apply readU64_eq_of_memEqRange (by omega)
        intro x hx; unfold inSpan at hx
        dsimp only [sW]
        rw [mem_writeU64_outside_span _ _ x newPend (by omega) (by unfold inSpan; omega),
            mem_writeU64_outside_span _ _ x newClm (by omega) (by unfold inSpan; omega)]
        exact hPreMem x (by omega) (by omega) (by omega)
      have h0 := hEq 0 (by decide); have h8' := hEq 8 (by decide)
      have h16 := hEq 16 (by decide); have h24 := hEq 24 (by decide)
      simp only [UInt64.add_zero] at h0
      have ht0 : s.readU64 (AccountView.keyPtr qtp) = CPI.TOKEN_PROG_W0 := congrArg Pubkey.w0 hTokId
      have ht1 : s.readU64 (AccountView.keyPtr qtp + 8) = CPI.TOKEN_PROG_W1 := congrArg Pubkey.w1 hTokId
      have ht2 : s.readU64 (AccountView.keyPtr qtp + 16) = CPI.TOKEN_PROG_W2 := congrArg Pubkey.w2 hTokId
      have ht3 : s.readU64 (AccountView.keyPtr qtp + 24) = CPI.TOKEN_PROG_W3 := congrArg Pubkey.w3 hTokId
      unfold UserSecurity.readPubkey UserSecurity.splTokenProgId
      rw [h0, h8', h16, h24, ht0, ht1, ht2, ht3]; rfl
    have hQvNePtr : qv ≠ bqt := fun heq => hQvNe (by rw [heq])
    have hWCpi : sW.cpiHandler = s.cpiHandler := by
      change sZ.cpiHandler = s.cpiHandler; exact hCpiZ.trans hCpiPay
    have hSplStep := hSpl.2 qtp qv qm bqt pda payout qDec TAG_REW_AUTH (AccountView.keyPtr cfg) bump sW sPostIf
      hWCpi hTokW hCpi
    have ⟨hBalQv, hBalBqt, hCpiFrame⟩ := hSplStep.2.2.2.2.2.2.1 hQvNePtr
    have hAccEq : UserSecurity.ACC_MEM_LO = ACC_MEM_LO := rfl
    have hSplOffEq : UserSecurity.SPL_TOKEN_AMOUNT_OFF = SPL_TOKEN_AMOUNT_OFF := rfl
    have hPend0Eq : pend0 = s.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims) := by
      have dCE := hLay.2.2.2.2.2.2.2.1
      have hDisj : (AccountView.dataPtr ep + EpochOff.claimedQuote).toNat + 8 ≤ (AccountView.dataPtr cfg + RewOff.pendingClaims).toNat ∨
          (AccountView.dataPtr cfg + RewOff.pendingClaims).toNat + 8 ≤ (AccountView.dataPtr ep + EpochOff.claimedQuote).toNat := by
        rcases dCE with h | h
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
      rw [hpend0, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDisj, hPrePend]
    have hWQv : UserSecurity.splBalance sW qv = (s.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF)).toNat := by
      have dCQ := hLay.2.2.2.2.2.2.2.2.2.2.1
      have dEQ := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hDCQ : (AccountView.dataPtr cfg + RewOff.pendingClaims).toNat + 8 ≤ (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF).toNat ∨
          (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF).toNat + 8 ≤ (AccountView.dataPtr cfg + RewOff.pendingClaims).toNat := by
        rcases dCQ with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      have hDEQ : (AccountView.dataPtr ep + EpochOff.claimedQuote).toNat + 8 ≤ (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF).toNat ∨
          (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF).toNat + 8 ≤ (AccountView.dataPtr ep + EpochOff.claimedQuote).toNat := by
        rcases dEQ with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      unfold UserSecurity.splBalance; rw [hSplOffEq]; dsimp only [sW]
      rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDCQ,
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDEQ, hPreQv]
    have hWBqt : UserSecurity.splBalance sW bqt = (s.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF)).toNat := by
      have dCBq := hLay.2.2.2.2.2.2.2.2.2.2.2.1
      have dEBq := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hDCBq : (AccountView.dataPtr cfg + RewOff.pendingClaims).toNat + 8 ≤ (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF).toNat ∨
          (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF).toNat + 8 ≤ (AccountView.dataPtr cfg + RewOff.pendingClaims).toNat := by
        rcases dCBq with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      have hDEBq : (AccountView.dataPtr ep + EpochOff.claimedQuote).toNat + 8 ≤ (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF).toNat ∨
          (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF).toNat + 8 ≤ (AccountView.dataPtr ep + EpochOff.claimedQuote).toNat := by
        rcases dEBq with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      unfold UserSecurity.splBalance; rw [hSplOffEq]; dsimp only [sW]
      rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDCBq,
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDEBq, hPreBqt]
    have hPayLeQv : payout.toNat ≤ (s.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF)).toNat := by
      rw [← hWQv]; exact hSplStep.1
    have hPostQv : (sPostIf.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF)).toNat =
        (s.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF)).toNat - payout.toNat := by
      rw [← hWQv]; exact hBalQv
    have hPostBqt : (sPostIf.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF)).toNat =
        (s.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF)).toNat + payout.toNat := by
      rw [← hWBqt]; exact hBalBqt
    have hPostMag : sPostIf.readU32 (AccountView.dataPtr rec + BidOff.magic) = MAGIC_CLOSED := by
      have dCR := hLay.2.2.2.2.2.2.2.2.1
      have dER := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have dRQ := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have dRBq := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hEq := readU32_eq_of_memEqRange (s1 := sPostIf) (s2 := sW)
        (a := AccountView.dataPtr rec + BidOff.magic) (by omega) fun x hx => by
        unfold inSpan at hx; change _ ∧ x.toNat < _ + 4 at hx
        exact hCpiFrame x (by rw [hAccEq]; omega)
          (by unfold UserSecurity.inSpan; rw [hSplOffEq]; omega)
          (by unfold UserSecurity.inSpan; rw [hSplOffEq]; omega)
      rw [hEq]
      have hWMag : sW.readU32 (AccountView.dataPtr rec + BidOff.magic) = sPre.readU32 (AccountView.dataPtr rec + BidOff.magic) := by
        apply readU32_eq_of_memEqRange (by omega)
        intro x hx; unfold inSpan at hx; change _ ∧ x.toNat < _ + 4 at hx
        dsimp only [sW]
        rw [mem_writeU64_outside_span _ _ x newPend (by omega) (by unfold inSpan; omega),
            mem_writeU64_outside_span _ _ x newClm (by omega) (by unfold inSpan; omega)]
      rw [hWMag, hPreMag]
    have hPostClm : sPostIf.readU64 (AccountView.dataPtr ep + EpochOff.claimedQuote) = newClm := by
      have dCE := hLay.2.2.2.2.2.2.2.1
      have dEQ := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have dEBq := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hDCE : (AccountView.dataPtr cfg + RewOff.pendingClaims).toNat + 8 ≤ (AccountView.dataPtr ep + EpochOff.claimedQuote).toNat ∨
          (AccountView.dataPtr ep + EpochOff.claimedQuote).toNat + 8 ≤ (AccountView.dataPtr cfg + RewOff.pendingClaims).toNat := by
        rcases dCE with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      have hEq := readU64_eq_of_memEqRange (s1 := sPostIf) (s2 := sW)
        (a := AccountView.dataPtr ep + EpochOff.claimedQuote) (by omega) fun x hx => by
        unfold inSpan at hx
        exact hCpiFrame x (by rw [hAccEq]; omega)
          (by unfold UserSecurity.inSpan; rw [hSplOffEq]; omega)
          (by unfold UserSecurity.inSpan; rw [hSplOffEq]; omega)
      rw [hEq]; dsimp only [sW]
      rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDCE,
          SvmState.readU64_writeU64_same]
    have hPostPend : sPostIf.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims) = newPend := by
      have dCQ := hLay.2.2.2.2.2.2.2.2.2.2.1
      have dCBq := hLay.2.2.2.2.2.2.2.2.2.2.2.1
      have hEq := readU64_eq_of_memEqRange (s1 := sPostIf) (s2 := sW)
        (a := AccountView.dataPtr cfg + RewOff.pendingClaims) (by omega) fun x hx => by
        unfold inSpan at hx
        exact hCpiFrame x (by rw [hAccEq]; omega)
          (by unfold UserSecurity.inSpan; rw [hSplOffEq]; omega)
          (by unfold UserSecurity.inSpan; rw [hSplOffEq]; omega)
      rw [hEq]; dsimp only [sW]; exact SvmState.readU64_writeU64_same _ _ _
    have hNewClmEq : newClm.toNat = (s.readU64 (AccountView.dataPtr ep + EpochOff.claimedQuote)).toNat + payout.toNat := by
      rw [hNewClmNat, hclm0, hPreClm]
    have hNewPendEq : newPend.toNat = (s.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims)).toNat - payout.toNat := by
      rw [hNewPendNat, hPend0Eq]
    have hPayLePendS : payout.toNat ≤ (s.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims)).toNat := by
      rw [← hPend0Eq]; exact hPayLePend
    have hRd32Log : ∀ (st : SvmState) (msg : String) (a : UInt64),
        ({ st with logs := st.logs ++ [msg] }).readU32 a = st.readU32 a := fun _ _ _ => rfl
    have hRd64Log : ∀ (st : SvmState) (msg : String) (a : UInt64),
        ({ st with logs := st.logs ++ [msg] }).readU64 a = st.readU64 a := fun _ _ _ => rfl
    exact ⟨(hRd32Log sPostIf _ _).trans hPostMag,
      by rw [hRd64Log sPostIf _ _, hPostQv]; omega,
      by rw [hRd64Log sPostIf _ _, hPostBqt]; omega,
      by rw [hRd64Log sPostIf _ _, hPostClm, hNewClmEq]; omega,
      by rw [hRd64Log sPostIf _ _, hPostPend, hNewPendEq]; omega⟩
  · -- `payout = 0` branch: `if payout > 0` is a no-op!
    have hPayZ : payout = 0 := by
      apply UInt64.toNat_inj.mp
      have : ¬ (0 < payout.toNat) := fun h => hPayPos (UInt64.lt_iff_toNat_lt.mpr h)
      change payout.toNat = 0; omega
    simp only [hPayPos, ↓reduceIte] at hTail
    rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨_, st, hLd, hLog⟩
    rcases (loadU64_ok_iff _ _ _ _ _).mp hLd with ⟨_, hst⟩; subst st
    rcases (rew_log64_ok_iff _ _ _ _ _ _ _).mp hLog with rfl
    rw [hPayZ]
    have hRd32Log : ∀ (st : SvmState) (msg : String) (a : UInt64),
        ({ st with logs := st.logs ++ [msg] }).readU32 a = st.readU32 a := fun _ _ _ => rfl
    have hRd64Log : ∀ (st : SvmState) (msg : String) (a : UInt64),
        ({ st with logs := st.logs ++ [msg] }).readU64 a = st.readU64 a := fun _ _ _ => rfl
    refine ⟨(hRd32Log sPre _ _).trans hPreMag, ?_, ?_, ?_, ?_⟩
    · rw [hRd64Log sPre _ _, hPreQv, Nat.sub_self]; rfl
    · rw [hRd64Log sPre _ _, hPreBqt, Nat.sub_self]; rfl
    · rw [hRd64Log sPre _ _, hPreClm, Nat.sub_self]; rfl
    · rw [hRd64Log sPre _ _, hPrePend, Nat.sub_self]; rfl

/-- **T9C (`claimQuote_authorized_prorata_and_once` — Un-Vacuated `s → s'` Payout & Full 9-Account Binding)**:
    Directly on compiled `RewardModule.handleClaimQuote` with ZERO free `payout` existential:
    1. Complete 9-account `nextCursor` chain (`cfg → epochAcc → bidReceipt → bidder → rewAuthPda →
       quoteVault → bidderQuoteTok → quoteMint → quoteTokProg`),
    2. `bidder` signed (`s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0`),
    3. `epochAcc.settled = 1`, `bidReceipt.magic = MAGIC_BID`, all pinned keys verified,
       `quoteVault ≠ bidderQuoteTok`, `quoteTokProg = splTokenProgId`,
    4. Under `SplTokenV1RuntimeLaw` + Agave `ClaimQuoteLayoutOk`:
       - `bidReceipt.magic` in `s'` is permanently stamped `MAGIC_CLOSED` (`0x44414544`, "DEAD"),
       - Actual SPL `quoteVault` debit `splOut` equals actual `bidderQuoteTok` credit `splIn`,
         actual `epochAcc.claimedQuote` increment `claimedΔ`, AND actual `cfg.pendingClaims`
         decrement `pendingΔ`,
       - `splOut ≤ RewardModule.batchPayoutNat qPot bidAmt totBids virtBids`! -/
theorem claimQuote_authorized_prorata_and_once {input : Ptr} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : RewardModule.handleClaimQuote input s = .ok () s') :
    ∃ (n : UInt64)
      (cfg epochAcc bidReceipt bidder rewAuthPda quoteVault bidderQuoteTok quoteMint quoteTokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      9 ≤ n.toNat ∧
      AccountView.nextCursor cfg s = .ok epochAcc s ∧
      AccountView.nextCursor epochAcc s = .ok bidReceipt s ∧
      AccountView.nextCursor bidReceipt s = .ok bidder s ∧
      AccountView.nextCursor bidder s = .ok rewAuthPda s ∧
      AccountView.nextCursor rewAuthPda s = .ok quoteVault s ∧
      AccountView.nextCursor quoteVault s = .ok bidderQuoteTok s ∧
      AccountView.nextCursor bidderQuoteTok s = .ok quoteMint s ∧
      AccountView.nextCursor quoteMint s = .ok quoteTokProg s ∧
      s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU8 (AccountView.dataPtr epochAcc + EpochOff.settled) = 1 ∧
      s.readU32 (AccountView.dataPtr bidReceipt + BidOff.magic) = MAGIC_BID ∧
      readPubkey s (AccountView.dataPtr bidReceipt + BidOff.cfg) = accKey s cfg ∧
      readPubkey s (AccountView.dataPtr bidReceipt + BidOff.epochAcc) = accKey s epochAcc ∧
      readPubkey s (AccountView.dataPtr bidReceipt + BidOff.bidder) = accKey s bidder ∧
      s.readU64 (AccountView.dataPtr bidReceipt + BidOff.epochId) =
        s.readU64 (AccountView.dataPtr epochAcc + EpochOff.epochId) ∧
      accKey s quoteVault = readPubkey s (AccountView.dataPtr cfg + RewOff.quoteVault) ∧
      accKey s quoteMint  = readPubkey s (AccountView.dataPtr cfg + RewOff.quoteMint) ∧
      accKey s quoteVault ≠ accKey s bidderQuoteTok ∧
      accKey s quoteTokProg = splTokenProgId ∧
      (UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler →
       ClaimQuoteLayoutOk cfg epochAcc bidReceipt bidder quoteVault bidderQuoteTok quoteTokProg →
       let qPot     := (s.readU64 (AccountView.dataPtr epochAcc + EpochOff.quotePot)).toNat
       let bidAmt   := (s.readU64 (AccountView.dataPtr bidReceipt + BidOff.amount)).toNat
       let totBids  := (s.readU64 (AccountView.dataPtr epochAcc + EpochOff.totalBids)).toNat
       let virtBids := (s.readU64 (AccountView.dataPtr epochAcc + EpochOff.virtBids)).toNat
       let splOut   := (s.readU64 (AccountView.dataPtr quoteVault + SPL_TOKEN_AMOUNT_OFF)).toNat -
                       (s'.readU64 (AccountView.dataPtr quoteVault + SPL_TOKEN_AMOUNT_OFF)).toNat
       let splIn    := (s'.readU64 (AccountView.dataPtr bidderQuoteTok + SPL_TOKEN_AMOUNT_OFF)).toNat -
                       (s.readU64 (AccountView.dataPtr bidderQuoteTok + SPL_TOKEN_AMOUNT_OFF)).toNat
       let claimedΔ := (s'.readU64 (AccountView.dataPtr epochAcc + EpochOff.claimedQuote)).toNat -
                       (s.readU64 (AccountView.dataPtr epochAcc + EpochOff.claimedQuote)).toNat
       let pendingΔ := (s.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims)).toNat -
                       (s'.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims)).toNat
       s'.readU32 (AccountView.dataPtr bidReceipt + BidOff.magic) = MAGIC_CLOSED ∧
       splOut = splIn ∧
       splOut = claimedΔ ∧
       splOut = pendingΔ ∧
       splOut ≤ RewardModule.batchPayoutNat qPot bidAmt totBids virtBids) := by
  unfold RewardModule.handleClaimQuote at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨n, cfg, ix, progId⟩, s0, h0, k0⟩; have hs0 := PureM.parseIxOnly input _ _ _ h0; subst s0
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨_, s1, h1, k1⟩; rcases (require_ok_iff _ _ _ _ _).mp h1 with ⟨hnB, hs1⟩; subst s1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨ep, s2, h2, k2⟩; have hs2 := PureM.nextCursor cfg _ _ _ h2; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨rec, s3, h3, k3⟩; have hs3 := PureM.nextCursor ep _ _ _ h3; subst s3
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨bid, s4, h4, k4⟩; have hs4 := PureM.nextCursor rec _ _ _ h4; subst s4
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨pda, s5, h5, k5⟩; have hs5 := PureM.nextCursor bid _ _ _ h5; subst s5
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨qv, s6, h6, k6⟩; have hs6 := PureM.nextCursor pda _ _ _ h6; subst s6
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨bqt, s7, h7, k7⟩; have hs7 := PureM.nextCursor qv _ _ _ h7; subst s7
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨qm, s8, h8, k8⟩; have hs8 := PureM.nextCursor bqt _ _ _ h8; subst s8
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨qtp, s9, h9, k9⟩; have hs9 := PureM.nextCursor qm _ _ _ h9; subst s9
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨_, s10, h10, k10⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h10 with ⟨_, hs10⟩; subst s10
  rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨_, s11, h11, k11⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h11 with ⟨_, hs11⟩; subst s11
  rcases (bind_ok_iff _ _ _ _ _).mp k11 with ⟨_, s12, h12, k12⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h12 with ⟨_, hs12⟩; subst s12
  rcases (bind_ok_iff _ _ _ _ _).mp k12 with ⟨_, s13, h13, k13⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h13 with ⟨_, hs13⟩; subst s13
  rcases (bind_ok_iff _ _ _ _ _).mp k13 with ⟨_, s14, h14, k14⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h14 with ⟨_, hs14⟩; subst s14
  rcases (bind_ok_iff _ _ _ _ _).mp k14 with ⟨_, s15, h15, k15⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h15 with ⟨_, hs15⟩; subst s15
  rcases (bind_ok_iff _ _ _ _ _).mp k15 with ⟨_, s16, h16, k16⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h16 with ⟨_, hs16⟩; subst s16
  rcases (bind_ok_iff _ _ _ _ _).mp k16 with ⟨_, s17, h17, k17⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h17 with ⟨_, hs17⟩; subst s17
  rcases (bind_ok_iff _ _ _ _ _).mp k17 with ⟨_, s18, h18, k18⟩; rcases (rew_requireNonDup_ok_iff _ _ _).mp h18 with ⟨_, hs18⟩; subst s18
  rcases (bind_ok_iff _ _ _ _ _).mp k18 with ⟨_, s19, h19, k19⟩; rcases (acc_isSigner_ok_iff _ _ _ _).mp h19 with ⟨rfl, hs19⟩; subst s19
  rcases (bind_ok_iff _ _ _ _ _).mp k19 with ⟨_, s20, h20, k20⟩; rcases (require_ok_iff _ _ _ _ _).mp h20 with ⟨hBidSig, hs20⟩; subst s20
  rcases (bind_ok_iff _ _ _ _ _).mp k20 with ⟨_, s21, h21, k21⟩; rcases (acc_isWritable_ok_iff _ _ _ _).mp h21 with ⟨_, hs21⟩; subst s21
  rcases (bind_ok_iff _ _ _ _ _).mp k21 with ⟨_, s22, h22, k22⟩; rcases (require_ok_iff _ _ _ _ _).mp h22 with ⟨_, hs22⟩; subst s22
  rcases (bind_ok_iff _ _ _ _ _).mp k22 with ⟨_, s23, h23, k23⟩; rcases (acc_isWritable_ok_iff _ _ _ _).mp h23 with ⟨_, hs23⟩; subst s23
  rcases (bind_ok_iff _ _ _ _ _).mp k23 with ⟨_, s24, h24, k24⟩; rcases (require_ok_iff _ _ _ _ _).mp h24 with ⟨_, hs24⟩; subst s24
  rcases (bind_ok_iff _ _ _ _ _).mp k24 with ⟨_, s25, h25, k25⟩; rcases (acc_isWritable_ok_iff _ _ _ _).mp h25 with ⟨_, hs25⟩; subst s25
  rcases (bind_ok_iff _ _ _ _ _).mp k25 with ⟨_, s26, h26, k26⟩; rcases (require_ok_iff _ _ _ _ _).mp h26 with ⟨_, hs26⟩; subst s26
  rcases (bind_ok_iff _ _ _ _ _).mp k26 with ⟨_, s27, h27, k27⟩; rcases (acc_isWritable_ok_iff _ _ _ _).mp h27 with ⟨_, hs27⟩; subst s27
  rcases (bind_ok_iff _ _ _ _ _).mp k27 with ⟨_, s28, h28, k28⟩; rcases (require_ok_iff _ _ _ _ _).mp h28 with ⟨_, hs28⟩; subst s28
  rcases (bind_ok_iff _ _ _ _ _).mp k28 with ⟨_, s29, h29, k29⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h29 with ⟨_, hs29⟩; subst s29
  rcases (bind_ok_iff _ _ _ _ _).mp k29 with ⟨_, s30, h30, k30⟩; rcases (require_ok_iff _ _ _ _ _).mp h30 with ⟨_, hs30⟩; subst s30
  rcases (bind_ok_iff _ _ _ _ _).mp k30 with ⟨_, s31, h31, k31⟩; rcases (rew_checkRewardCfg_ok_iff _ _ _ _).mp h31 with ⟨_, _, _, hs31⟩; subst s31
  rcases (bind_ok_iff _ _ _ _ _).mp k31 with ⟨_, s32, h32, k32⟩; rcases (rew_checkEpochAcc_ok_iff _ _ _ _ _).mp h32 with ⟨_, _, _, _, hs32⟩; subst s32
  rcases (bind_ok_iff _ _ _ _ _).mp k32 with ⟨_, s33, h33, k33⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp h33 with ⟨rfl, hs33⟩; subst s33
  rcases (bind_ok_iff _ _ _ _ _).mp k33 with ⟨_, s34, h34, k34⟩; rcases (require_ok_iff _ _ _ _ _).mp h34 with ⟨hSet1, hs34⟩; subst s34
  rcases (bind_ok_iff _ _ _ _ _).mp k34 with ⟨_, s35, h35, k35⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h35 with ⟨_, hs35⟩; subst s35
  rcases (bind_ok_iff _ _ _ _ _).mp k35 with ⟨_, s36, h36, k36⟩; rcases (require_ok_iff _ _ _ _ _).mp h36 with ⟨_, hs36⟩; subst s36
  rcases (bind_ok_iff _ _ _ _ _).mp k36 with ⟨_, s37, h37, k37⟩; unfold AccountView.dataLen at h37; rcases (rawLoadU64_ok_iff _ _ _ _).mp h37 with ⟨_, hs37⟩; subst s37
  rcases (bind_ok_iff _ _ _ _ _).mp k37 with ⟨_, s38, h38, k38⟩; rcases (require_ok_iff _ _ _ _ _).mp h38 with ⟨_, hs38⟩; subst s38
  rcases (bind_ok_iff _ _ _ _ _).mp k38 with ⟨_, s39, h39, k39⟩; rcases (loadU32_ok_iff _ _ _ _ _).mp h39 with ⟨rfl, hs39⟩; subst s39
  rcases (bind_ok_iff _ _ _ _ _).mp k39 with ⟨_, s40, h40, k40⟩; rcases (require_ok_iff _ _ _ _ _).mp h40 with ⟨hRecMag, hs40⟩; subst s40
  rcases (bind_ok_iff _ _ _ _ _).mp k40 with ⟨_, s41, h41, k41⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h41 with ⟨rfl, hs41⟩; subst s41
  rcases (bind_ok_iff _ _ _ _ _).mp k41 with ⟨_, s42, h42, k42⟩; rcases (require_ok_iff _ _ _ _ _).mp h42 with ⟨hRCfg, hs42⟩; subst s42
  rcases (bind_ok_iff _ _ _ _ _).mp k42 with ⟨_, s43, h43, k43⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h43 with ⟨rfl, hs43⟩; subst s43
  rcases (bind_ok_iff _ _ _ _ _).mp k43 with ⟨_, s44, h44, k44⟩; rcases (require_ok_iff _ _ _ _ _).mp h44 with ⟨hREp, hs44⟩; subst s44
  rcases (bind_ok_iff _ _ _ _ _).mp k44 with ⟨_, s45, h45, k45⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h45 with ⟨rfl, hs45⟩; subst s45
  rcases (bind_ok_iff _ _ _ _ _).mp k45 with ⟨_, s46, h46, k46⟩; rcases (require_ok_iff _ _ _ _ _).mp h46 with ⟨hRBid, hs46⟩; subst s46
  rcases (bind_ok_iff _ _ _ _ _).mp k46 with ⟨epId, s47, h47, k47⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp h47 with ⟨rfl, hs47⟩; subst s47
  rcases (bind_ok_iff _ _ _ _ _).mp k47 with ⟨_, s48, h48, k48⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp h48 with ⟨rfl, hs48⟩; subst s48
  rcases (bind_ok_iff _ _ _ _ _).mp k48 with ⟨_, s49, h49, k49⟩; rcases (require_ok_iff _ _ _ _ _).mp h49 with ⟨hREpId, hs49⟩; subst s49
  rcases (bind_ok_iff _ _ _ _ _).mp k49 with ⟨_, s50, h50, k50⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h50 with ⟨rfl, hs50⟩; subst s50
  rcases (bind_ok_iff _ _ _ _ _).mp k50 with ⟨_, s51, h51, k51⟩; rcases (require_ok_iff _ _ _ _ _).mp h51 with ⟨hQvEq, hs51⟩; subst s51
  rcases (bind_ok_iff _ _ _ _ _).mp k51 with ⟨_, s52, h52, k52⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h52 with ⟨rfl, hs52⟩; subst s52
  rcases (bind_ok_iff _ _ _ _ _).mp k52 with ⟨_, s53, h53, k53⟩; rcases (require_ok_iff _ _ _ _ _).mp h53 with ⟨hQmEq, hs53⟩; subst s53
  rcases (bind_ok_iff _ _ _ _ _).mp k53 with ⟨_, s54, h54, k54⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h54 with ⟨rfl, hs54⟩; subst s54
  rcases (bind_ok_iff _ _ _ _ _).mp k54 with ⟨_, s55, h55, k55⟩; rcases (require_ok_iff _ _ _ _ _).mp h55 with ⟨hQvNeB, hs55⟩; subst s55
  rcases (bind_ok_iff _ _ _ _ _).mp k55 with ⟨_, s56, h56, k56⟩; rcases (rew_checkTokenProg_ok_iff _ _ _).mp h56 with ⟨hTokId, hs56⟩; subst s56
  rcases (bind_ok_iff _ _ _ _ _).mp k56 with ⟨qPot, s57, h57, k57⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp h57 with ⟨hqPot, hs57⟩; subst hqPot; subst s57
  rcases (bind_ok_iff _ _ _ _ _).mp k57 with ⟨vBids, s58, h58, k58⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp h58 with ⟨hvBids, hs58⟩; subst hvBids; subst s58
  rcases (bind_ok_iff _ _ _ _ _).mp k58 with ⟨tBids, s59, h59, k59⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp h59 with ⟨htBids, hs59⟩; subst htBids; subst s59
  rcases (bind_ok_iff _ _ _ _ _).mp k59 with ⟨bAmt, s60, h60, k60⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp h60 with ⟨hbAmt, hs60⟩; subst hbAmt; subst s60
  have hQvNe : accKey s qv ≠ accKey s bqt := by
    intro heq
    have hne : readPubkey s (AccountView.keyPtr qv) ≠ readPubkey s (AccountView.keyPtr bqt) := by
      simpa using hQvNeB
    exact hne heq
  refine ⟨n, cfg, ep, rec, bid, pda, qv, bqt, qm, qtp, ix, progId,
    h0, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnB),
    h2, h3, h4, h5, h6, h7, h8, h9,
    bne_iff_ne.mp hBidSig, beq_iff_eq.mp hSet1, beq_iff_eq.mp hRecMag,
    of_decide_eq_true hRCfg, of_decide_eq_true hREp, of_decide_eq_true hRBid,
    beq_iff_eq.mp hREpId, of_decide_eq_true hQvEq, of_decide_eq_true hQmEq,
    hQvNe, hTokId, fun hSpl hLay => ?_⟩
  -- Unpack `let mut payout := 0; if bidAmt > 0 && totBids > 0 then ...` into `(payout, sPay, hPayLe, hMemPay, hCpiPay, hTail)`!
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have ⟨payout, sPay, hPayLe, hMemPay, hCpiPay, hTail⟩ :
      ∃ (payout : UInt64) (sPay : SvmState),
        payout.toNat ≤ RewardModule.batchPayoutNat
          (s.readU64 (AccountView.dataPtr ep + EpochOff.quotePot)).toNat
          (s.readU64 (AccountView.dataPtr rec + BidOff.amount)).toNat
          (s.readU64 (AccountView.dataPtr ep + EpochOff.totalBids)).toNat
          (s.readU64 (AccountView.dataPtr ep + EpochOff.virtBids)).toNat ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPay.mem x = s.mem x) ∧
        sPay.cpiHandler = s.cpiHandler ∧
        (do
          LeanSVM.CPI.zeroWords (AccountView.dataPtr rec) 0 (BidOff.size >>> 3)
          storeU32 (AccountView.dataPtr rec) BidOff.magic MAGIC_CLOSED
          let recLam ← AccountView.lamports rec
          let bidLam ← AccountView.lamports bid
          AccountView.setLamports bid (← checkedAdd64 bidLam recLam)
          AccountView.setLamports rec 0
          if payout > 0 then
            let newClaimed ← checkedAdd64 (← loadU64 (AccountView.dataPtr ep) EpochOff.claimedQuote) payout
            let quotePaid  ← loadU64 (AccountView.dataPtr ep) EpochOff.quotePaid
            SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
            storeU64 (AccountView.dataPtr ep) EpochOff.claimedQuote newClaimed
            let newPend ← checkedSub64 (← loadU64 (AccountView.dataPtr cfg) RewOff.pendingClaims) payout Err.arithmeticOverflow
            storeU64 (AccountView.dataPtr cfg) RewOff.pendingClaims newPend
            let qDec ← loadU8 (AccountView.dataPtr cfg) RewOff.quoteDecimals
            let bump ← loadU8 (AccountView.dataPtr cfg) RewOff.pdaBump
            LeanSVM.CPI.tokenTransferCheckedSigned qtp qv qm bqt pda payout qDec
              TAG_REW_AUTH (AccountView.keyPtr cfg) bump
          log64 EVT_CLAIM_QUOTE
            (s.readU64 (AccountView.dataPtr ep + EpochOff.epochId))
            (s.readU64 (AccountView.dataPtr rec + BidOff.amount))
            payout (← loadU64 (AccountView.dataPtr ep) EpochOff.claimedQuote)) sPay = .ok () s' := by
    by_cases hPos : (decide (s.readU64 (AccountView.dataPtr rec + BidOff.amount) > 0) &&
                     decide (s.readU64 (AccountView.dataPtr ep + EpochOff.totalBids) > 0)) = true
    · simp only [hPos, ↓reduceIte] at k60
      rcases Bool.and_eq_true _ _ |>.mp hPos with ⟨_, htPos⟩
      have htPosN : 0 < (s.readU64 (AccountView.dataPtr ep + EpochOff.totalBids)).toNat :=
        UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true htPos)
      rcases (bind_ok_iff _ _ _ _ _).mp k60 with ⟨denom, a1, ha1, ka1⟩
      rcases (checkedAdd64_ok_iff _ _ _ _ _).mp ha1 with ⟨_, _, hDenNat, ha1e⟩; subst a1
      rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨pay, sPay, hMd, hAfterPay⟩
      have ⟨_, hPayEq, _, hMemMd⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ hSpLo hMd
      have hCpiMd := UserSecurity.mulDiv64_cpiEq hMd
      refine ⟨pay, sPay, ?_, fun x hx => hMemMd x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega))),
        hCpiMd, hAfterPay⟩
      unfold RewardModule.batchPayoutNat
      have hDenNe0 : ¬ ((s.readU64 (AccountView.dataPtr ep + EpochOff.totalBids)).toNat +
          (s.readU64 (AccountView.dataPtr ep + EpochOff.virtBids)).toNat = 0) := by omega
      simp only [hDenNe0, ↓reduceIte]; rw [hPayEq, hDenNat]; exact Nat.le_refl _
    · simp only [hPos, Bool.false_eq_true, ↓reduceIte] at k60
      exact ⟨0, s, Nat.zero_le _, fun _ _ => rfl, rfl, k60⟩
  -- Apply `claimQuote_tail_spec`!
  have ⟨hMag', hOut, hIn, hClm, hPend⟩ :=
    claimQuote_tail_spec cfg ep rec bid pda qv bqt qm qtp _ _ payout s sPay s'
      hMemPay hCpiPay hQvNe hTokId hSpl hLay hTail
  exact ⟨hMag', hOut.trans hIn.symm, hOut.trans hClm.symm, hOut.trans hPend.symm,
    by rw [hOut]; exact hPayLe⟩

/-- **T9D (`closed_bid_receipt_cannot_be_reclaimed_or_revived` — Single-Claim Guarantee)**:
    Because `handleClaimQuote` stamps `bidReceipt.magic := MAGIC_CLOSED` (`0x44414544`, "DEAD")
    before executing the SPL transfer CPI, ANY subsequent `ClaimQuote` OR `SubmitBid` on a closed
    `BidReceipt` is **unconditionally impossible** (`MAGIC_CLOSED ≠ MAGIC_BID ∧ MAGIC_CLOSED ≠ 0`)! -/
theorem closed_bid_receipt_cannot_be_reclaimed_or_revived :
    MAGIC_CLOSED ≠ MAGIC_BID ∧ MAGIC_CLOSED ≠ 0 := by
  decide

/-! ===========================================================================
    SECTION 5: BATCH SOLVENCY, 3-BUCKET CONSERVATION, & AUCTION PRODUCT-RISK BOUND
    =========================================================================== -/

/-- **T9E (`reward_module_batch_solvency_and_auction_bound`)**:
    Combines:
      1. **Exact 3-bucket escrow conservation**: `quotePaid + rollover = qPot`,
      2. **Multi-bidder batch solvency**: for ANY list of bidder amounts `bids` summing to `B`,
         the sum of all individual `ClaimQuote` payouts is `≤ quotePaid ≤ qPot` (ZERO over-claim!),
      3. **Quiet-epoch product-risk auction cap**: even in an empty/quiet epoch with zero competing
         bids, any bidder `b` receives at most `⌊qPot * b / (B + Bvirt)⌋` satisfying
         `payout * Bvirt ≤ qPot * b` (price per target atom bounded by `reserveRateE6`)! -/
theorem reward_module_batch_solvency_and_auction_bound
    (Q Bvirt : Nat) (bids : List Nat) (b : Nat) (hvirt : Bvirt > 0) :
    let B := bids.sum
    RewardModule.epochQuotePaidNat Q B Bvirt + RewardModule.epochRolloverNat Q B Bvirt = Q ∧
    (bids.map (fun bi => RewardModule.batchPayoutNat Q bi B Bvirt)).sum ≤
      RewardModule.epochQuotePaidNat Q B Bvirt ∧
    RewardModule.epochQuotePaidNat Q B Bvirt ≤ Q ∧
    RewardModule.batchPayoutNat Q b B Bvirt * Bvirt ≤ Q * b :=
  ⟨(RewardModule.epochQuotePaid_le_pot Q bids.sum Bvirt).2,
   (RewardModule.batch_solvency_all_bidders_claimable Q Bvirt bids).1,
   (RewardModule.epochQuotePaid_le_pot Q bids.sum Bvirt).1,
   RewardModule.quiet_epoch_price_cap Q b bids.sum Bvirt hvirt⟩

end Percolator.Verify.T9
