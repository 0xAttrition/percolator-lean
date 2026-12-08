/-
  Percolator.Verify.T11InsLateFloor
  Formal verification of Issue #35 (late-depositor cash-floor preservation) &
  Issue #36 (InitPool cooldownSlots PDA binding & fresh InsReceipt signer guard).

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat/recDepth bumps, 0 warnings.
-/
import Percolator.Verify.T11InsuranceModule

namespace Percolator.Verify.T11LateFloor

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Input
open Percolator Percolator.InsuranceModule Percolator.Verify Percolator.Verify.T11

/-! ### Section 1: Guarded Late-Depositor Cash-Floor Arithmetic (Issue #35) -/

theorem ins35_guarded_deposit_preserves_cap
    (I F amt maxFrontBps : Nat) (hCap : F * 10_000 ≤ (I + F) * maxFrontBps) :
    F * 10_000 ≤ (I + amt + F) * maxFrontBps ∧
    (I + amt + F) * (10_000 - maxFrontBps) ≤ (I + amt) * 10_000 := by
  refine ⟨Nat.le_trans hCap (Nat.mul_le_mul_right maxFrontBps (by omega)), ?_⟩
  by_cases hBps : maxFrontBps ≤ 10_000
  · have h2 : F * 10_000 ≤ (I + amt + F) * maxFrontBps :=
      Nat.le_trans hCap (Nat.mul_le_mul_right maxFrontBps (by omega))
    rw [Nat.mul_sub]; omega
  · rw [show 10_000 - maxFrontBps = 0 by omega, Nat.mul_zero]; exact Nat.zero_le _

theorem ins35_guarded_deposit_nav_nondec (I F S amt : Nat) :
    let minted := (amt * S) / (I + F)
    minted * (I + F) ≤ amt * S ∧ (I + F) * (S + minted) ≤ (I + amt + F) * S := by
  intro minted
  have h : minted * (I + F) ≤ amt * S := Nat.div_mul_le_self (amt * S) (I + F)
  have h2 : (I + F) * minted ≤ amt * S := by rw [Nat.mul_comm]; exact h
  have h3 : (I + F) * (S + minted) = (I + F) * S + (I + F) * minted := Nat.mul_add _ _ _
  have h4 : (I + amt + F) * S = I * S + amt * S + F * S := by rw [Nat.add_mul, Nat.add_mul]
  have h5 : (I + F) * S = I * S + F * S := Nat.add_mul _ _ _
  exact ⟨h, by omega⟩

/-- **Issue #35 Late-Depositor Unconditional Cash Floor (`late_depositor_unconditional_cash_floor`)**:
    For ANY late depositor depositing `amt` into ANY active guarded pool (`F * 10_000 ≤ (I + F) * maxFrontBps`,
    `S > 0`, `I + F > 0`, `maxFrontBps ≤ 10_000`):
    1. Post-deposit cap `F * 10_000 ≤ (I' + F) * maxFrontBps` STILL holds;
    2. Cash backing `(I' + F) * (10_000 - maxFrontBps) ≤ I' * 10_000` holds;
    3. Incumbent combined NAV & cash per share are both non-decreasing;
    4. Immediate withdrawable cash `payout = (minted * I') / S'` satisfies the universal
       `(10_000 - maxFrontBps) / 10_000` cash floor (and exact 1-share minting truncation bound). -/
theorem late_depositor_unconditional_cash_floor
    (I F S amt maxFrontBps : Nat)
    (hBps : maxFrontBps ≤ 10_000)
    (hCap : F * 10_000 ≤ (I + F) * maxFrontBps)
    (hS : 0 < S) (hNav : 0 < I + F) :
    let minted := (amt * S) / (I + F)
    let I' := I + amt
    let S' := S + minted
    let payout := (minted * I') / S'
    F * 10_000 ≤ (I' + F) * maxFrontBps ∧
    (I' + F) * (10_000 - maxFrontBps) ≤ I' * 10_000 ∧
    (I + F) * S' ≤ (I' + F) * S ∧
    I * S' ≤ I' * S ∧
    (10_000 - maxFrontBps) * (minted * (I + F)) * S' ≤ 10_000 * (minted * I') * S ∧
    (minted * (I + F) * (10_000 - maxFrontBps)) / (10_000 * S) ≤ payout ∧
    amt * S < (minted + 1) * (I + F) ∧
    (10_000 - maxFrontBps) * (amt * S) * S' ≤
      10_000 * (minted * I') * S + (10_000 - maxFrontBps) * (I + F) * S' ∧
    (maxFrontBps < 10_000 →
      (10_000 - maxFrontBps) * (amt * S) * S' <
        10_000 * (minted * I') * S + (10_000 - maxFrontBps) * (I + F) * S') := by
  intro minted I' S' payout
  obtain ⟨hCapPost, hFloorRatio⟩ := ins35_guarded_deposit_preserves_cap I F amt maxFrontBps hCap
  obtain ⟨_, hComb⟩ := ins35_guarded_deposit_nav_nondec I F S amt
  have hCash : I * S' ≤ I' * S := (deposit_at_combined_nav_preserves_both I F S amt hNav hS).2
  have hS'Pos : 0 < S' := Nat.lt_of_lt_of_le hS (Nat.le_add_right S minted)
  have hMainMul : (10_000 - maxFrontBps) * (minted * (I + F)) * S' ≤ 10_000 * (minted * I') * S := by
    calc (10_000 - maxFrontBps) * (minted * (I + F)) * S'
        = minted * ((I + F) * S') * (10_000 - maxFrontBps) := by ac_rfl
      _ ≤ minted * ((I' + F) * S) * (10_000 - maxFrontBps) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hComb)
      _ = minted * S * ((I' + F) * (10_000 - maxFrontBps)) := by ac_rfl
      _ ≤ minted * S * (I' * 10_000) := Nat.mul_le_mul_left _ hFloorRatio
      _ = 10_000 * (minted * I') * S := by ac_rfl
  have hDivFloor : (minted * (I + F) * (10_000 - maxFrontBps)) / (10_000 * S) ≤ payout := by
    calc (minted * (I + F) * (10_000 - maxFrontBps)) / (10_000 * S)
        = (minted * (I + F) * (10_000 - maxFrontBps) * S') / ((10_000 * S) * S') :=
          (Nat.mul_div_mul_right _ _ hS'Pos).symm
      _ ≤ (10_000 * (minted * I') * S) / ((10_000 * S) * S') :=
          Nat.div_le_div_right (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hMainMul)
      _ = (minted * I') / S' := by
          rw [show 10_000 * (minted * I') * S = (10_000 * S) * (minted * I') by ac_rfl]
          exact Nat.mul_div_mul_left _ _ (by omega)
  have hDivUpper : amt * S < (minted + 1) * (I + F) := by
    have hLt := Nat.lt_div_mul_add (a := amt * S) hNav
    change amt * S < minted * (I + F) + (I + F) at hLt
    rwa [Nat.add_mul, Nat.one_mul]
  have hDist : (10_000 - maxFrontBps) * ((minted + 1) * (I + F)) * S' =
      (10_000 - maxFrontBps) * (minted * (I + F)) * S' + (10_000 - maxFrontBps) * (I + F) * S' := by
    rw [Nat.add_mul minted 1, Nat.one_mul, Nat.mul_add (10_000 - maxFrontBps), Nat.add_mul _ _ S']
  have hTruncLe : (10_000 - maxFrontBps) * (amt * S) * S' ≤
      10_000 * (minted * I') * S + (10_000 - maxFrontBps) * (I + F) * S' := by
    have h1 : (10_000 - maxFrontBps) * (amt * S) * S' ≤
        (10_000 - maxFrontBps) * ((minted + 1) * (I + F)) * S' :=
      Nat.mul_le_mul_right S' (Nat.mul_le_mul_left _ (Nat.le_of_lt hDivUpper))
    omega
  refine ⟨hCapPost, hFloorRatio, hComb, hCash, hMainMul, hDivFloor, hDivUpper, hTruncLe, fun hBpsLt => ?_⟩
  have h1 : (10_000 - maxFrontBps) * (amt * S) * S' <
      (10_000 - maxFrontBps) * ((minted + 1) * (I + F)) * S' :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hDivUpper (by omega)) hS'Pos
  omega

/-! ### Section 2: Compiled `handleDeposit` Guards (Issues #35 & #36.2) -/

/-- **Compiled `handleDeposit` Guard Theorem (`compiled_handleDeposit_rejects_nonActive_and_overCap`)**:
    Every succeeding compiled `InsuranceModule.handleDeposit input s = .ok () s'` MUST have:
    1. `mkt.status = STATUS_ACTIVE`,
    2. `fronted * 10_000 ≤ (ins + fronted) * maxFrontBps`, and
    3. on fresh `InsReceipt` (`rMagic = 0`), `isSigner receipt ≠ 0`. -/
theorem compiled_handleDeposit_rejects_nonActive_and_overCap
    {input : Ptr} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok srcTok s ∧ AccountView.nextCursor srcTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat < 2 ^ 64 ∧
      (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat * 10_000 ≤
        ((s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
          (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat) *
          (s.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps)).toNat ∧
      (inAccMem receipt 88 → inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 →
       s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, _, _,
    hP0, h10, h9, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, _, _, _, _, _, _, _,
    hAct, hRecSig, _, hNavNW, hCap, _⟩ := compiled_deposit_pricing_and_cpi hSp h
  exact ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId,
    hP0, h10, h9, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hAct, hNavNW, hCap, hRecSig⟩

/-! ### Section 3: Compiled `handleInitPool` Cooldown PDA Seed Binding (Issue #36.1) -/

private theorem peel_req' {β : Type} {c : Bool} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (SolanaM.require c err >>= f) s = .ok r s') : c = true ∧ f () s = .ok r s' :=
  (do_require_bind_ok c err f r s s').mp h

private theorem peel_load8' {β : Type} {b o : UInt64} {f : UInt8 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU8 b o >>= f) s = .ok r s') : f (s.readU8 (b + o)) s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases do_readU8_ok h1 with ⟨rfl, rfl⟩; exact k1

private theorem peel_load32' {β : Type} {b o : UInt64} {f : UInt32 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU32 b o >>= f) s = .ok r s') : f (s.readU32 (b + o)) s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases do_readU32_ok h1 with ⟨rfl, rfl⟩; exact k1

private theorem peel_load64' {β : Type} {b o : UInt64} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU64 b o >>= f) s = .ok r s') : f (s.readU64 (b + o)) s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases do_readU64_ok h1 with ⟨rfl, rfl⟩; exact k1

private theorem peel_raw64' {β : Type} {p : Ptr} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (rawLoadU64 p >>= f) s = .ok r s') : f (s.readU64 p) s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases do_rawReadU64_ok h1 with ⟨rfl, rfl⟩; exact k1

private theorem peel_keyEq' {β : Type} {a b err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (pubkeyEq a b >>= fun eq => SolanaM.require eq err >>= f) s = .ok r s') :
    readPubkey s a = readPubkey s b ∧ f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases (pubkeyEq_ok_iff ..).mp h1 with ⟨rfl, rfl⟩
  have ⟨heq, k2⟩ := peel_req' k1; exact ⟨of_decide_eq_true heq, k2⟩

private theorem peel_sig' {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.isSigner a >>= fun b => SolanaM.require b err >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩
  simp only [AccountView.isSigner, bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; exact (peel_req' k1).2

private theorem peel_wrt' {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.isWritable a >>= fun b => SolanaM.require b err >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩
  simp only [AccountView.isWritable, bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; exact (peel_req' k1).2

private theorem peel_notSig' {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.isSigner a >>= fun b => SolanaM.require (!b) err >>= f) s = .ok r s') :
    s.readU8 (a + ABI.accIsSignerOffset) = 0 ∧ f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩
  simp only [AccountView.isSigner, bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩
  have ⟨hb, k2⟩ := peel_req' k1; exact ⟨by simpa using hb, k2⟩

/-- **Issue #36.1 Compiled `handleInitPool` Cooldown PDA Seed Binding (`compiled_initPool_binds_cooldown_seed`)**:
    Every succeeding compiled `InsuranceModule.handleInitPool input s = .ok () s'` enforces
    `mkt.insuranceAuth == pool.key` AND passes `[b"ins_pool", mkt.key, cooldownSlots_le, bump]`
    to BOTH `SystemProgram::Allocate` (`op = 8`) AND `SystemProgram::Assign` (`op = 1`),
    certifying exact 4-seed PDA derivation & off-curve membership. -/
theorem compiled_initPool_binds_cooldown_seed
    {input : Ptr} {s s' : SvmState}
    (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleInitPool input s = .ok () s') :
    ∃ (pool payer mkt dex quoteMint percProg sysProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict7 input PErr.aliasedAccounts s =
        .ok (pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId) s ∧
      readPubkey s (AccountView.dataPtr mkt + MktOff.insuranceAuth) = accKey s pool ∧
      (CpiPolicyAgave (readPubkey s progId) s.cpiHandler →
       s.callerProgramId = pubkeyToBytes (readPubkey s progId) →
       inAccMem pool (88 + InsPoolOff.size.toNat) →
       inAccMem payer 88 → inAccMem mkt 88 → inAccMem sysProg 88 → inAccMem ix.ptr 18 →
       spansDisjoint payer 88 pool 88 → spansDisjoint payer 88 mkt 88 →
       spansDisjoint pool (88 + InsPoolOff.size) mkt 88 →
       spansDisjoint payer 88 ix.ptr 18 → spansDisjoint pool (88 + InsPoolOff.size) ix.ptr 18 →
       spansDisjoint payer 88 sysProg 88 → spansDisjoint pool 88 sysProg 88 →
       let expectedSeeds := u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (accKey s mkt) ++
         u64ToLeBytes (s.readU64 (ix.ptr + 2)) ++ [s.readU8 (ix.ptr + 1)]
       pdaDerive expectedSeeds (pubkeyToBytes (readPubkey s progId)) = pubkeyToBytes (accKey s pool) ∧
       ConcreteIsOffCurvePda (accKey s pool) ∧
       (∃ (sCpiA : SvmState) (invA : CpiInvocation),
         invA.dataLen ≥ 12 ∧ memReadU32 sCpiA.mem invA.dataPtr = 8 ∧ invA.seedsLen = 1 ∧
         decodeSignerSeedGroup sCpiA.mem (memReadU64 sCpiA.mem invA.seedsPtr)
           (memReadU64 sCpiA.mem (invA.seedsPtr + 8)).toNat = some expectedSeeds) ∧
       (∃ (sCpiS : SvmState) (invS : CpiInvocation),
         invS.dataLen ≥ 36 ∧ memReadU32 sCpiS.mem invS.dataPtr = 1 ∧ invS.seedsLen = 1 ∧
         decodeSignerSeedGroup sCpiS.mem (memReadU64 sCpiS.mem invS.seedsPtr)
           (memReadU64 sCpiS.mem (invS.seedsPtr + 8)).toNat = some expectedSeeds)) := by
  unfold InsuranceModule.handleInitPool at h
  rcases (do_bind_pure_ok_iff (PureM.parseStrict7 input PErr.aliasedAccounts) _ _ s s').mp h with
    ⟨⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId⟩, hP7, h⟩
  have ⟨_, h⟩ := peel_req' h
  replace h := peel_sig' h; replace h := peel_wrt' h; replace h := peel_wrt' h
  rcases (do_bind_pure_ok_iff (PureM.checkSystemProg sysProg) _ _ s s').mp h with ⟨⟨⟩, hSysOk, h⟩
  have hSysKey : accKey s sysProg = systemProgId := by
    obtain ⟨_, h0, h1, h2, h3⟩ := CPI.checkSystemProg_sound sysProg s s hSysOk
    unfold accKey readPubkey systemProgId Pubkey.zero
    rw [show AccountView.keyPtr sysProg + 0 = AccountView.keyPtr sysProg from u64_add_0 _] at h0
    rw [h0, h1, h2, h3]
  have ⟨hPoolNotSig, h⟩ := peel_notSig' h
  replace h := peel_load8' h; replace h := peel_load64' h; replace h := peel_load64' h
  have ⟨_, h⟩ := peel_req' h; have ⟨_, h⟩ := peel_req' h
  have ⟨_, h⟩ := peel_keyEq' h; unfold AccountView.dataLen at h; have ⟨_, h⟩ := peel_req' (peel_raw64' h)
  have ⟨_, h⟩ := peel_keyEq' h; have ⟨_, h⟩ := peel_req' (peel_raw64' h); have ⟨_, h⟩ := peel_req' (peel_load32' h)
  have ⟨_, h⟩ := peel_keyEq' h; have ⟨hMktAuth, h⟩ := peel_keyEq' h
  have ⟨_, h⟩ := peel_keyEq' h; have ⟨_, h⟩ := peel_req' (peel_raw64' h); have ⟨_, h⟩ := peel_req' (peel_load32' h); have ⟨_, h⟩ := peel_keyEq' h
  unfold AccountView.lamports at h; replace h := peel_raw64' h
  refine ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId, hP7, hMktAuth,
    fun hPol hCaller hPlFullM hPyM hMkM hSyM hIxM hDisjPP hDisjPM hDisjPlM hDisjPI hDisjPlI hDisjPS hDisjPlS => ?_⟩
  have hPlM : inAccMem pool 88 := ⟨hPlFullM.1, by have := hPlFullM.2; have : InsPoolOff.size.toNat = 152 := rfl; omega⟩
  have hMkKeyM : inAccMem (AccountView.keyPtr mkt) 32 := inAccMem_sub hMkM (off := ABI.accKeyOffset) (w := 32) (by decide)
  have hPlKeyM : inAccMem (AccountView.keyPtr pool) 32 := inAccMem_sub hPlM (off := ABI.accKeyOffset) (w := 32) (by decide)
  have hSyKeyM : inAccMem (AccountView.keyPtr sysProg) 32 := inAccMem_sub hSyM (off := ABI.accKeyOffset) (w := 32) (by decide)
  have hCdM : inAccMem (ix.ptr + 2) 8 := inAccMem_sub hIxM (off := 2) (w := 8) (by decide)
  have hPl8 : (AccountView.keyPtr pool).toNat = pool.toNat + 8 := by rw [show AccountView.keyPtr pool = pool + ABI.accKeyOffset from rfl, u64_add_toNat_noWrap (by have := hPlM.2; have : ABI.accKeyOffset.toNat = 8 := rfl; omega)]; rfl
  have hMk8 : (AccountView.keyPtr mkt).toNat = mkt.toNat + 8 := by rw [show AccountView.keyPtr mkt = mkt + ABI.accKeyOffset from rfl, u64_add_toNat_noWrap (by have := hMkM.2; have : ABI.accKeyOffset.toNat = 8 := rfl; omega)]; rfl
  have hSy8 : (AccountView.keyPtr sysProg).toNat = sysProg.toNat + 8 := by rw [show AccountView.keyPtr sysProg = sysProg + ABI.accKeyOffset from rfl, u64_add_toNat_noWrap (by have := hSyM.2; have : ABI.accKeyOffset.toNat = 8 := rfl; omega)]; rfl
  have hIx2 : (ix.ptr + 2).toNat = ix.ptr.toNat + 2 := by rw [u64_add_toNat_noWrap (by have := hIxM.2; have : (2 : UInt64).toNat = 2 := rfl; omega)]; rfl
  have hPlDataNW : (AccountView.dataPtr pool).toNat + InsPoolOff.size.toNat ≤ 2 ^ 64 := by
    have : (AccountView.dataPtr pool).toNat = pool.toNat + 88 := by
      change (pool + 88).toNat = pool.toNat + 88
      rw [u64_add_toNat_noWrap (by have := hPlFullM.2; have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
    have := hPlFullM.2; omega
  have hBody : ∀ (s1 s2 s3 : SvmState),
      472 < s1.stackSp.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      CpiPolicyAgave (readPubkey s progId) s1.cpiHandler →
      s1.callerProgramId = pubkeyToBytes (readPubkey s progId) →
      s1.readU8 (pool + ABI.accIsSignerOffset) = 0 →
      accKey s1 pool = accKey s pool → accKey s1 mkt = accKey s mkt →
      accKey s1 sysProg = systemProgId → s1.readU64 (ix.ptr + 2) = s.readU64 (ix.ptr + 2) →
      systemAllocateInsPoolSigned sysProg pool InsPoolOff.size (AccountView.keyPtr mkt) (ix.ptr + 2) (s.readU8 (ix.ptr + 1)) s1 = .ok () s2 →
      systemAssignInsPoolSigned sysProg pool progId (AccountView.keyPtr mkt) (ix.ptr + 2) (s.readU8 (ix.ptr + 1)) s2 = .ok () s3 →
      pdaDerive (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (accKey s mkt) ++
          u64ToLeBytes (s.readU64 (ix.ptr + 2)) ++ [s.readU8 (ix.ptr + 1)])
        (pubkeyToBytes (readPubkey s progId)) = pubkeyToBytes (accKey s pool) ∧
      ConcreteIsOffCurvePda (accKey s pool) ∧
      (∃ (sCpiA : SvmState) (invA : CpiInvocation), invA.dataLen ≥ 12 ∧ memReadU32 sCpiA.mem invA.dataPtr = 8 ∧ invA.seedsLen = 1 ∧
        decodeSignerSeedGroup sCpiA.mem (memReadU64 sCpiA.mem invA.seedsPtr) (memReadU64 sCpiA.mem (invA.seedsPtr + 8)).toNat =
          some (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (accKey s mkt) ++ u64ToLeBytes (s.readU64 (ix.ptr + 2)) ++ [s.readU8 (ix.ptr + 1)])) ∧
      (∃ (sCpiS : SvmState) (invS : CpiInvocation), invS.dataLen ≥ 36 ∧ memReadU32 sCpiS.mem invS.dataPtr = 1 ∧ invS.seedsLen = 1 ∧
        decodeSignerSeedGroup sCpiS.mem (memReadU64 sCpiS.mem invS.seedsPtr) (memReadU64 sCpiS.mem (invS.seedsPtr + 8)).toNat =
          some (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (accKey s mkt) ++ u64ToLeBytes (s.readU64 (ix.ptr + 2)) ++ [s.readU8 (ix.ptr + 1)])) := by
    intro s1 s2 s3 hSp1Lo hSp1Hi hPol1 hCl1 hNotSig1 hPlK1 hMkK1 hSysK1 hCd1 hAlloc hAssign
    obtain ⟨hDerA, hOffA, witA, hFrameA⟩ := systemAllocateInsPoolSigned_cpi_spec (progId := readPubkey s progId) (by omega) hSp1Hi hPlM hMkKeyM hCdM hNotSig1 hAlloc
    obtain ⟨hSp2, _, hCl2, hMem2⟩ := hFrameA hPol1 hSysK1 hSyM hPlDataNW
    have hSp2Nat : s2.stackSp.toNat = s1.stackSp.toNat - 224 := by
      rw [hSp2, u64_sub_toNat_noWrap (by have : (224 : UInt64).toNat = 224 := rfl; omega)]; rfl
    have hPlDpNat : (AccountView.dataPtr pool).toNat = pool.toNat + 88 := by
      change (pool + 88).toNat = pool.toNat + 88; rw [u64_add_toNat_noWrap (by have := hPlFullM.2; have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
    have hPlDlNat : (pool + ABI.accDataLenOffset).toNat = pool.toNat + 80 := by
      rw [u64_add_toNat_noWrap (by have := hPlFullM.2; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; rfl
    have hFr2 : ∀ {p : Ptr} {w : UInt64}, inAccMem p w.toNat → (∀ x, inSpan p w x → ¬ inSpan (pool + ABI.accDataLenOffset) 8 x ∧ ¬ inSpanNat (AccountView.dataPtr pool) 152 x) →
        ∀ x, inSpan p w x → s2.mem x = s1.mem x := fun hM hD x hx => hMem2 x (by unfold inSpan at hx; have := hM.1; omega) (hD x hx).1 (hD x hx).2
    have hNotSig2 : s2.readU8 (pool + ABI.accIsSignerOffset) = 0 := by
      have h1 := inAccMem_sub hPlM (off := ABI.accIsSignerOffset) (w := 1) (by decide)
      show s2.mem (pool + ABI.accIsSignerOffset) = 0
      have hSig8 : (pool + ABI.accIsSignerOffset).toNat = pool.toNat + 1 := by
        rw [u64_add_toNat_noWrap (by have := hPlFullM.2; have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)]; rfl
      rw [hMem2 _ h1.1 (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (fun hin => by unfold inSpanNat at hin; omega)]; exact hNotSig1
    have hMkK2 : readPubkey s2 (AccountView.keyPtr mkt) = accKey s mkt := by
      rw [← hMkK1]; exact readPubkey_eq_of_memEqRange (Nat.le_of_lt hMkKeyM.2) (hFr2 (w := 32) hMkKeyM fun x hx => by
        unfold inSpan at hx; unfold spansDisjoint at hDisjPlM
        have h32 : (32 : UInt64).toNat = 32 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; have h88 : (88 : UInt64).toNat = 88 := rfl; have h240 : (88 + InsPoolOff.size).toNat = 240 := rfl
        exact ⟨fun hin => by unfold inSpan at hin; omega, fun hin => by unfold inSpanNat at hin; omega⟩)
    have hCd2 : s2.readU64 (ix.ptr + 2) = s.readU64 (ix.ptr + 2) := by
      rw [← hCd1]; exact readU64_eq_of_memEqRange (Nat.le_of_lt hCdM.2) (hFr2 (w := 8) hCdM fun x hx => by
        unfold inSpan at hx; unfold spansDisjoint at hDisjPlI
        have h18 : (18 : UInt64).toNat = 18 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; have h88 : (88 : UInt64).toNat = 88 := rfl; have h240 : (88 + InsPoolOff.size).toNat = 240 := rfl
        exact ⟨fun hin => by unfold inSpan at hin; omega, fun hin => by unfold inSpanNat at hin; omega⟩)
    obtain ⟨_, _, witS⟩ := systemAssignInsPoolSigned_cpi_spec (by omega) (by omega) hPlM hMkKeyM hCdM hNotSig2 hAssign
    have hMk1 : readPubkey s1 (AccountView.keyPtr mkt) = accKey s mkt := hMkK1
    rw [hCl1, hPlK1, hMk1, hCd1] at hDerA; rw [hPlK1] at hOffA; rw [hMk1, hCd1] at witA; rw [hMkK2, hCd2] at witS; exact ⟨hDerA, hOffA, witA, witS⟩
  by_cases hTop : s.readU64 (pool + ABI.accLamportsOffset) < s.readU64 (ix.ptr + 10)
  · simp only [hTop, ↓reduceIte] at h
    rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s1, hTr, hRest⟩
    rcases (do_bind_ok_iff ..).mp hRest with ⟨⟨⟩, s2, hA, hB⟩; rcases (do_bind_ok_iff ..).mp hB with ⟨⟨⟩, s3, hS, _⟩
    obtain ⟨hSp1, hCp1, hCl1, hFr1⟩ :=
      systemTransfer_frame_nonLamports hPol (by omega) hSpHi hSysKey hSyM hPyM hPlM hDisjPP hTr
    have hSp1Nat : s1.stackSp.toNat = s.stackSp.toNat - 200 := by
      rw [hSp1, u64_sub_toNat_noWrap (by have : (200 : UInt64).toNat = 200 := rfl; omega)]; rfl
    have hNoLam : ∀ {p : Ptr} {w : UInt64}, inAccMem p w.toNat →
        (∀ x, inSpan p w x → ¬ inSpan (payer + ABI.accLamportsOffset) 8 x ∧ ¬ inSpan (pool + ABI.accLamportsOffset) 8 x) →
        ∀ x, inSpan p w x → s1.mem x = s.mem x := fun hM hD x hx =>
      hFr1 x (by unfold inSpan at hx; have := hM.1; omega) (hD x hx).1 (hD x hx).2
    have hP72 : (payer + ABI.accLamportsOffset).toNat = payer.toNat + 72 := by rw [u64_add_toNat_noWrap (by have := hPyM.2; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; rfl
    have hPl72 : (pool + ABI.accLamportsOffset).toNat = pool.toNat + 72 := by rw [u64_add_toNat_noWrap (by have := hPlM.2; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; rfl
    have hNotSig1 : s1.readU8 (pool + ABI.accIsSignerOffset) = 0 := by
      have h1 := inAccMem_sub hPlM (off := ABI.accIsSignerOffset) (w := 1) (by decide); show s1.mem (pool + ABI.accIsSignerOffset) = 0
      have hSig1 : (pool + ABI.accIsSignerOffset).toNat = pool.toNat + 1 := by
        rw [u64_add_toNat_noWrap (by have := hPlM.2; have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)]; rfl
      rw [hFr1 _ h1.1 (fun hin => by unfold inSpan at hin; unfold spansDisjoint at hDisjPP; have : (88 : UInt64).toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]; exact hPoolNotSig
    have hPlK1 : accKey s1 pool = accKey s pool := readPubkey_eq_of_memEqRange (Nat.le_of_lt hPlKeyM.2) (hNoLam (w := 32) hPlKeyM fun x hx => by
      unfold inSpan at hx; unfold spansDisjoint at hDisjPP; have h88 : (88 : UInt64).toNat = 88 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
      exact ⟨fun hin => by unfold inSpan at hin; omega, fun hin => by unfold inSpan at hin; omega⟩)
    have hMkK1 : accKey s1 mkt = accKey s mkt := readPubkey_eq_of_memEqRange (Nat.le_of_lt hMkKeyM.2) (hNoLam (w := 32) hMkKeyM fun x hx => by
      unfold inSpan at hx; unfold spansDisjoint at hDisjPM hDisjPlM; have h88 : (88 : UInt64).toNat = 88 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl; have h240 : (88 + InsPoolOff.size).toNat = 240 := rfl
      exact ⟨fun hin => by unfold inSpan at hin; omega, fun hin => by unfold inSpan at hin; omega⟩)
    have hSyK1 : accKey s1 sysProg = systemProgId := by
      rw [← hSysKey]; exact readPubkey_eq_of_memEqRange (Nat.le_of_lt hSyKeyM.2) (hNoLam (w := 32) hSyKeyM fun x hx => by
        unfold inSpan at hx; unfold spansDisjoint at hDisjPS hDisjPlS; have h88 : (88 : UInt64).toNat = 88 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
        exact ⟨fun hin => by unfold inSpan at hin; omega, fun hin => by unfold inSpan at hin; omega⟩)
    have hCd1 : s1.readU64 (ix.ptr + 2) = s.readU64 (ix.ptr + 2) := readU64_eq_of_memEqRange (Nat.le_of_lt hCdM.2) (hNoLam (w := 8) hCdM fun x hx => by
      unfold inSpan at hx; unfold spansDisjoint at hDisjPI hDisjPlI; have h88 : (88 : UInt64).toNat = 88 := rfl; have h18 : (18 : UInt64).toNat = 18 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; have h240 : (88 + InsPoolOff.size).toNat = 240 := rfl
      exact ⟨fun hin => by unfold inSpan at hin; omega, fun hin => by unfold inSpan at hin; omega⟩)
    exact hBody s1 s2 s3 (by omega) (by omega) (hCp1 ▸ hPol) (hCl1.trans hCaller) hNotSig1 hPlK1 hMkK1 hSyK1 hCd1 hA hS
  · simp only [hTop, ↓reduceIte] at h
    rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s2, hA, hB⟩; rcases (do_bind_ok_iff ..).mp hB with ⟨⟨⟩, s3, hS, _⟩
    exact hBody s s2 s3 (by omega) hSpHi hPol hCaller hPoolNotSig rfl rfl hSysKey rfl hA hS

end Percolator.Verify.T11LateFloor
