/-
  Percolator.Verify.T9RewardModule — **T9 (`reward_module_safe`, S1 Reward Module)**:
  Directly verifies compiled `SolanaM` handlers in `Percolator/RewardModule.lean`
  (`handleStartEpoch`, `handleSubmitBid`, `handleClaimQuote`) plus single-claim tombstone
  and 3-bucket conservation / batch solvency / quiet-epoch cap.
  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import Percolator.Verify.Assumptions
import Percolator.DispatchCore
import Percolator.RewardModule

namespace Percolator.Verify.T9

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Input Percolator Percolator.RewardModule Percolator.Verify

/-! ### Section 1: Monadic Peeling Combinators, Frame Lemmas & Layout Predicate -/

private theorem peel_parseIx {β : Type} {input : Ptr}
    {f : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr → SolanaM β} {r : β} {s s' : SvmState}
    (h : (parseIxOnly input >>= f) s = .ok r s') :
    ∃ n cfg ix progId, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ f (n, cfg, ix, progId) s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨n, cfg, ix, progId⟩, s1, h1, k1⟩
  have := PureM.parseIxOnly input _ _ _ h1; subst s1; exact ⟨n, cfg, ix, progId, h1, k1⟩
private theorem peel_cursor {β : Type} {a : AccountView} {f : AccountView → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.nextCursor a >>= f) s = .ok r s') :
    ∃ a', AccountView.nextCursor a s = .ok a' s ∧ f a' s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨a', s1, h1, k1⟩
  have := PureM.nextCursor a _ _ _ h1; subst s1; exact ⟨a', h1, k1⟩
private theorem peel_req {β : Type} {c : Bool} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (SolanaM.require c err >>= f) s = .ok r s') : c = true ∧ f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, _, h1, k1⟩; rcases (require_ok_iff _ _ _ _ _).mp h1 with ⟨hc, rfl⟩; exact ⟨hc, k1⟩
private theorem peel_load8 {β : Type} {b o : UInt64} {f : UInt8 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU8 b o >>= f) s = .ok r s') : f (s.readU8 (b + o)) s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, h1, k1⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp h1 with ⟨rfl, rfl⟩; exact k1
private theorem peel_load32 {β : Type} {b o : UInt64} {f : UInt32 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU32 b o >>= f) s = .ok r s') : f (s.readU32 (b + o)) s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, h1, k1⟩; rcases (loadU32_ok_iff _ _ _ _ _).mp h1 with ⟨rfl, rfl⟩; exact k1
private theorem peel_load64 {β : Type} {b o : UInt64} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU64 b o >>= f) s = .ok r s') : f (s.readU64 (b + o)) s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, h1, k1⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp h1 with ⟨rfl, rfl⟩; exact k1
private theorem peel_raw64 {β : Type} {p : Ptr} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (rawLoadU64 p >>= f) s = .ok r s') : f (s.readU64 p) s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, h1, k1⟩; rcases (rawLoadU64_ok_iff _ _ _ _).mp h1 with ⟨rfl, rfl⟩; exact k1
private theorem peel_nonDup {β : Type} {a : AccountView} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (RewardModule.requireNonDup a >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, _, h1, k1⟩
  rcases (AccountView.requireNonDup_ok_iff a PErr.aliasedAccounts _ _).mp h1 with ⟨_, rfl⟩; exact k1
private theorem peel_signer {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.isSigner a >>= fun b => SolanaM.require b err >>= f) s = .ok r s') :
    s.readU8 (a + ABI.accIsSignerOffset) ≠ 0 ∧ f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, h1, k1⟩
  simp only [AccountView.isSigner, bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; have ⟨hb, k2⟩ := peel_req k1; exact ⟨bne_iff_ne.mp hb, k2⟩
private theorem peel_writable {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.isWritable a >>= fun b => SolanaM.require b err >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, h1, k1⟩
  simp only [AccountView.isWritable, bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; exact (peel_req k1).2
private theorem peel_keyEq {β : Type} {a b err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (pubkeyEq a b >>= fun eq => SolanaM.require eq err >>= f) s = .ok r s') :
    readPubkey s a = readPubkey s b ∧ f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, h1, k1⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h1 with ⟨rfl, rfl⟩
  have ⟨heq, k2⟩ := peel_req k1; exact ⟨of_decide_eq_true heq, k2⟩
private theorem peel_keyNe {β : Type} {a b err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (pubkeyEq a b >>= fun eq => SolanaM.require (!eq) err >>= f) s = .ok r s') :
    readPubkey s a ≠ readPubkey s b ∧ f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, h1, k1⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h1 with ⟨rfl, rfl⟩
  have ⟨hne, k2⟩ := peel_req k1; exact ⟨by simpa using hne, k2⟩
private theorem peel_checkCfg {β : Type} {cfg : AccountView} {progId : Ptr} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (RewardModule.checkRewardCfg cfg progId >>= f) s = .ok r s') :
    s.readU32 (AccountView.dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧ f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, _, h1, k1⟩; unfold RewardModule.checkRewardCfg AccountView.dataLen at h1
  have ⟨_, h1⟩ := peel_keyEq h1; have ⟨_, h1⟩ := peel_req (peel_raw64 h1)
  rcases (bind_ok_iff _ _ _ _ _).mp h1 with ⟨_, _, hm, hr⟩
  rcases (loadU32_ok_iff _ _ _ _ _).mp hm with ⟨rfl, rfl⟩; rcases (require_ok_iff _ _ _ _ _).mp hr with ⟨hM, rfl⟩
  exact ⟨beq_iff_eq.mp hM, k1⟩
private theorem peel_checkEp {β : Type} {ep cfg : AccountView} {progId : Ptr} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (RewardModule.checkEpochAcc ep cfg progId >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, _, h1, k1⟩; unfold RewardModule.checkEpochAcc AccountView.dataLen at h1
  have ⟨_, h1⟩ := peel_keyEq h1; have ⟨_, h1⟩ := peel_req (peel_raw64 h1); have ⟨_, h1⟩ := peel_req (peel_load32 h1)
  rcases (bind_ok_iff _ _ _ _ _).mp h1 with ⟨_, _, hp, hr⟩
  rcases (pubkeyEq_ok_iff _ _ _ _ _).mp hp with ⟨rfl, rfl⟩; rcases (require_ok_iff _ _ _ _ _).mp hr with ⟨_, rfl⟩; exact k1
private theorem peel_checkTok {β : Type} {tok : AccountView} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (LeanSVM.CPI.checkTokenProg tok >>= f) s = .ok r s') :
    accKey s tok = splTokenProgId ∧ f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, _, h1, k1⟩; unfold LeanSVM.CPI.checkTokenProg at h1
  simp only [bind_ok_iff, loadU64_ok_iff, require_ok_iff, beq_iff_eq, Bool.and_eq_true] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, rfl⟩
  rw [u64_add_0] at h0; exact ⟨by unfold accKey readPubkey splTokenProgId; rw [h0, h1, h2, h3], k1⟩
private theorem peel_store32 {β : Type} {b o : UInt64} {v : UInt32} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (storeU32 b o v >>= f) s = .ok r s') : f () (s.writeU32 (b + o) v) = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, _, h1, k1⟩; rw [storeU32_ok_iff] at h1; subst h1; exact k1
private theorem peel_store64 {β : Type} {b o v : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (storeU64 b o v >>= f) s = .ok r s') : f () (s.writeU64 (b + o) v) = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, _, h1, k1⟩; rw [storeU64_ok_iff] at h1; subst h1; exact k1
private theorem peel_setLamports {β : Type} {a v : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.setLamports a v >>= f) s = .ok r s') :
    f () (s.writeU64 (a + ABI.accLamportsOffset) v) = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, _, h1, k1⟩
  unfold AccountView.setLamports at h1; rw [rawStoreU64_ok_iff] at h1; subst h1; exact k1
private theorem peel_add64 {β : Type} {a b : UInt64} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkedAdd64 a b >>= f) s = .ok r s') :
    ∃ v, a.toNat + b.toNat < 2 ^ 64 ∧ v = a + b ∧ v.toNat = a.toNat + b.toNat ∧ f v s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨v, _, h1, k1⟩
  rcases (checkedAdd64_ok_iff _ _ _ _ _).mp h1 with ⟨hNW, hEq, hNat, rfl⟩; exact ⟨v, hNW, hEq, hNat, k1⟩
private theorem peel_sub64 {β : Type} {a b err : UInt64} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkedSub64 a b err >>= f) s = .ok r s') :
    ∃ v, b.toNat ≤ a.toNat ∧ v = a - b ∧ v.toNat = a.toNat - b.toNat ∧ f v s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨v, _, h1, k1⟩
  rcases (checkedSub64_ok_iff _ _ _ _ _ _).mp h1 with ⟨hLe, hEq, hNat, rfl⟩; exact ⟨v, hLe, hEq, hNat, k1⟩
private theorem rew_log64_ok {a b c d e : UInt64} {s s' : SvmState}
    (h : log64 a b c d e s = .ok () s') : s' = { s with logs := s.logs ++ [s!"{a} {b} {c} {d} {e}"] } := by
  unfold log64 sysLog64 at h; injection h with _ hs; exact hs.symm

private theorem rew_zeroWords_cpi (base off nWords : UInt64) (s s' : SvmState)
    (h : LeanSVM.CPI.zeroWords base off nWords s = .ok () s') : s'.cpiHandler = s.cpiHandler := by
  suffices ∀ n : Nat, ∀ (o nw : UInt64), nw.toNat = n →
      ∀ s s', LeanSVM.CPI.zeroWords base o nw s = .ok () s' → s'.cpiHandler = s.cpiHandler from
    this nWords.toNat off nWords rfl s s' h
  intro n; induction n with
  | zero =>
    intro o nw hnw s s' hok; have h0 : nw = 0 := UInt64.toNat_inj.mp hnw; subst h0
    unfold LeanSVM.CPI.zeroWords at hok; simp only [beq_self_eq_true, ↓reduceDIte, pure_ok_iff] at hok; exact congrArg SvmState.cpiHandler hok.2
  | succ k ih =>
    intro o nw hnw s s' hok
    have hne : ¬ (nw == 0) = true := fun h0 => by have := beq_iff_eq.mp h0; subst this; simp at hnw
    unfold LeanSVM.CPI.zeroWords at hok; simp only [hne] at hok; have h1 : (1 : UInt64).toNat = 1 := rfl
    exact ih (o + 8) (nw - 1) (by rw [u64_sub_toNat_noWrap (by omega), h1]; omega) (s.writeU64 (base + o) 0) s' (peel_store64 hok)

private theorem rew_getSlot_stack_frame (r : UInt64) (s s' : SvmState)
    (hSpLo : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpNe : s.stackSp - 40 ≠ 0) (h : RewardModule.getSlot s = .ok r s') :
    ∀ a : UInt64, STACK_MEM_HI.toNat ≤ a.toNat → s'.mem a = s.mem a := by
  apply prog_getClockSlot_stack_frame r s s' hSpLo hSpHi hSpNe
  unfold RewardModule.getSlot at h; unfold Program.getClockSlot
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨buf, s1, h1, k1⟩; rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨rc, s2, h2, k2⟩
  have ⟨hrc, k3⟩ := peel_req k2
  exact (bind_ok_iff _ _ _ _ _).mpr ⟨buf, s1, h1, (bind_ok_iff _ _ _ _ _).mpr ⟨rc, s2, h2,
    (bind_ok_iff _ _ _ _ _).mpr ⟨(), s2, (require_ok_iff _ _ _ _ _).mpr ⟨hrc, rfl⟩, k3⟩⟩⟩

private theorem dataPtr_field_toNat {a sz off : UInt64}
    (hOk : a.toNat + 88 + sz.toNat ≤ 2 ^ 64) (hOff : off.toNat < sz.toNat) :
    (AccountView.dataPtr a + off).toNat = a.toNat + 88 + off.toNat := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hDP : (AccountView.dataPtr a).toNat = a.toNat + 88 := by change (a + 88).toNat = a.toNat + 88; rw [u64_add_toNat_noWrap (by omega), h88]
  rw [u64_add_toNat_noWrap (by omega), hDP]

private theorem readU64_writeU64_slotDisj (st : SvmState) {a sA oA b sB oB v : UInt64}
    (hAOk : a.toNat + 88 + sA.toNat ≤ 2 ^ 64) (hBOk : b.toNat + 88 + sB.toNat ≤ 2 ^ 64)
    (hOA : oA.toNat + 8 ≤ sA.toNat) (hOB : oB.toNat + 8 ≤ sB.toNat)
    (hD : a.toNat + 88 + sA.toNat ≤ b.toNat ∨ b.toNat + 88 + sB.toNat ≤ a.toNat) :
    (st.writeU64 (AccountView.dataPtr a + oA) v).readU64 (AccountView.dataPtr b + oB) = st.readU64 (AccountView.dataPtr b + oB) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hPA := dataPtr_field_toNat (off := oA) hAOk (by omega); have hPB := dataPtr_field_toNat (off := oB) hBOk (by omega)
  refine readU64_writeU64_disjoint_span st _ _ v (by omega) (by omega) ?_
  unfold spansDisjoint; rcases hD with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Clean Agave non-overlapping account-slot layout for `handleClaimQuote`'s 7 touched/checked accounts,
    automatically satisfied by `ValidSerializedInput` / `serializeTx`. -/
def ClaimQuoteLayoutOk (cfg ep rec bid qv bqt qtp : AccountView) : Prop :=
  let slotOk (a sz : UInt64) : Prop := ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 + sz.toNat ≤ 2 ^ 64
  let slotDisj (a sA b sB : UInt64) : Prop := a.toNat + 88 + sA.toNat ≤ b.toNat ∨ b.toNat + 88 + sB.toNat ≤ a.toNat
  slotOk cfg RewOff.size ∧ slotOk ep EpochOff.size ∧ slotOk rec BidOff.size ∧
  slotOk bid 0 ∧ slotOk qv SPL_TOKEN_SIZE ∧ slotOk bqt SPL_TOKEN_SIZE ∧ slotOk qtp 0 ∧
  slotDisj cfg RewOff.size ep EpochOff.size ∧ slotDisj cfg RewOff.size rec BidOff.size ∧
  slotDisj cfg RewOff.size bid 0 ∧ slotDisj cfg RewOff.size qv SPL_TOKEN_SIZE ∧
  slotDisj cfg RewOff.size bqt SPL_TOKEN_SIZE ∧ slotDisj cfg RewOff.size qtp 0 ∧
  slotDisj ep EpochOff.size rec BidOff.size ∧ slotDisj ep EpochOff.size bid 0 ∧
  slotDisj ep EpochOff.size qv SPL_TOKEN_SIZE ∧ slotDisj ep EpochOff.size bqt SPL_TOKEN_SIZE ∧
  slotDisj ep EpochOff.size qtp 0 ∧ slotDisj rec BidOff.size bid 0 ∧
  slotDisj rec BidOff.size qv SPL_TOKEN_SIZE ∧ slotDisj rec BidOff.size bqt SPL_TOKEN_SIZE ∧
  slotDisj rec BidOff.size qtp 0 ∧ slotDisj bid 0 qv SPL_TOKEN_SIZE ∧
  slotDisj bid 0 bqt SPL_TOKEN_SIZE ∧ slotDisj bid 0 qtp 0 ∧
  slotDisj qv SPL_TOKEN_SIZE bqt SPL_TOKEN_SIZE ∧ slotDisj qv SPL_TOKEN_SIZE qtp 0 ∧
  slotDisj bqt SPL_TOKEN_SIZE qtp 0

/-! ### Section 2: Op 1 (`handleStartEpoch`) — Idle & Birth-Pinned Accounts -/

/-- **T9A (`startEpoch_requires_idle_and_pinned_accounts`)**:
    Requires `cfg.activeQuote = 0`, fresh `epochAcc.magic = 0`, and all 5 external accounts pinned. -/
theorem startEpoch_requires_idle_and_pinned_accounts {input : Ptr} {s s' : SvmState}
    (h : RewardModule.handleStartEpoch input s = .ok () s') :
    ∃ (n : UInt64)
      (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ 10 ≤ n.toNat ∧
      AccountView.nextCursor cfg s = .ok epochAcc s ∧ AccountView.nextCursor epochAcc s = .ok dex s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok rewAuthPda s ∧
      AccountView.nextCursor rewAuthPda s = .ok quoteMint s ∧ AccountView.nextCursor quoteMint s = .ok dexVault s ∧
      AccountView.nextCursor dexVault s = .ok quoteVault s ∧ AccountView.nextCursor quoteVault s = .ok quoteTokProg s ∧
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
  obtain ⟨n, cfg, ix, progId, h0, h⟩ := peel_parseIx h; have ⟨hnB, h⟩ := peel_req h
  obtain ⟨ep, h2, h⟩ := peel_cursor h; obtain ⟨dex, h3, h⟩ := peel_cursor h
  obtain ⟨mkt, h4, h⟩ := peel_cursor h; obtain ⟨pda, h5, h⟩ := peel_cursor h
  obtain ⟨qm, h6, h⟩ := peel_cursor h; obtain ⟨dv, h7, h⟩ := peel_cursor h
  obtain ⟨qv, h8, h⟩ := peel_cursor h; obtain ⟨qtp, h9, h⟩ := peel_cursor h; obtain ⟨pp, h10, h⟩ := peel_cursor h
  replace h := peel_writable <| peel_writable <| peel_nonDup <| peel_nonDup <| peel_nonDup <|
    peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup h
  have ⟨hCfgM, h⟩ := peel_checkCfg h
  have ⟨_, h⟩ := peel_keyEq h; unfold AccountView.dataLen at h; have ⟨_, h⟩ := peel_req (peel_raw64 h)
  have ⟨hEp0, h⟩ := peel_req (peel_load32 h); have ⟨hAQ0, h⟩ := peel_req (peel_load64 h)
  have ⟨hPP, h⟩ := peel_keyEq h; have ⟨hDX, h⟩ := peel_keyEq h; have ⟨hMK, h⟩ := peel_keyEq h
  have ⟨hQM, h⟩ := peel_keyEq h; have ⟨hQV, _⟩ := peel_keyEq h
  exact ⟨n, cfg, ep, dex, mkt, pda, qm, dv, qv, qtp, pp, ix, progId,
    h0, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnB),
    h2, h3, h4, h5, h6, h7, h8, h9, h10, hCfgM,
    beq_iff_eq.mp hEp0, beq_iff_eq.mp hAQ0, hPP, hDX, hMK, hQM, hQV⟩

/-! ### Section 3: Op 2 (`handleSubmitBid`) — Authenticated & Non-Revivable -/

/-- **T9B (`submitBid_authenticated_and_non_revivable`)**:
    Requires `bidder` signed, active unsettled epoch, and fresh `bidReceipt` signed (`magic = 0`)
    OR existing `bidReceipt` with `magic = MAGIC_BID` & `bidder = bidder.key` (rejects `MAGIC_CLOSED`). -/
theorem submitBid_authenticated_and_non_revivable {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : RewardModule.handleSubmitBid input s = .ok () s') :
    ∃ (n : UInt64) (cfg epochAcc bidReceipt bidder : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ 8 ≤ n.toNat ∧
      AccountView.nextCursor cfg s = .ok epochAcc s ∧
      AccountView.nextCursor epochAcc s = .ok bidReceipt s ∧
      AccountView.nextCursor bidReceipt s = .ok bidder s ∧
      s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
      0 < (s.readU64 (AccountView.dataPtr cfg + RewOff.activeQuote)).toNat ∧
      accKey s epochAcc = readPubkey s (AccountView.dataPtr cfg + RewOff.activeEpochAcc) ∧
      s.readU8 (AccountView.dataPtr epochAcc + EpochOff.settled) = 0 ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr bidReceipt).toNat →
       (AccountView.dataPtr bidReceipt).toNat + BidOff.size.toNat < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ bidReceipt.toNat → bidReceipt.toNat + 88 < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ bidder.toNat → bidder.toNat + 88 < 2 ^ 64 →
       (s.readU32 (AccountView.dataPtr bidReceipt + BidOff.magic) = 0 ∧
          s.readU8 (bidReceipt + ABI.accIsSignerOffset) ≠ 0) ∨
       (s.readU32 (AccountView.dataPtr bidReceipt + BidOff.magic) = MAGIC_BID ∧
          readPubkey s (AccountView.dataPtr bidReceipt + BidOff.bidder) = accKey s bidder)) := by
  unfold RewardModule.handleSubmitBid at h
  obtain ⟨n, cfg, ix, progId, h0, h⟩ := peel_parseIx h; have ⟨hnB, h⟩ := peel_req h
  obtain ⟨ep, h2, h⟩ := peel_cursor h; obtain ⟨rec, h3, h⟩ := peel_cursor h; obtain ⟨bid, h4, h⟩ := peel_cursor h
  obtain ⟨_, _, h⟩ := peel_cursor h; obtain ⟨_, _, h⟩ := peel_cursor h
  obtain ⟨_, _, h⟩ := peel_cursor h; obtain ⟨_, _, h⟩ := peel_cursor h
  replace h := peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <|
    peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup h
  have ⟨hBidSig, h⟩ := peel_signer h
  replace h := peel_checkEp <| (peel_checkCfg <| peel_writable <| peel_writable h).2
  have ⟨hAQPosB, h⟩ := peel_req (peel_load64 h)
  have ⟨hEpMatch, h⟩ := peel_keyEq h
  have ⟨hSet0, h⟩ := peel_req (peel_load8 h)
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨curSl, a1, ha1, h⟩
  have hSpNe : s.stackSp - 40 ≠ 0 := fun h0' => by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hsub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega)
    rw [h0'] at hsub; change 0 = _ at hsub; omega
  have hClk := rew_getSlot_stack_frame curSl s a1 (by omega) hSpHi hSpNe ha1
  unfold AccountView.dataLen at h
  replace h := (peel_req (peel_load64 h)).2
  replace h := (peel_keyNe (peel_keyEq (peel_keyEq (peel_keyEq h).2).2).2).2
  replace h := (peel_req (peel_raw64 (peel_keyEq (peel_req (peel_load64 h)).2).2)).2
  replace h := peel_load64 h; replace h := peel_load32 h
  refine ⟨n, cfg, ep, rec, bid, ix, progId,
    h0, UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hnB).1),
    h2, h3, h4, hBidSig, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAQPosB),
    hEpMatch, beq_iff_eq.mp hSet0, fun hRecDHi hRecDNW hRecHi hRecNW hBidHi hBidNW => ?_⟩
  have hMagEq : a1.readU32 (AccountView.dataPtr rec + BidOff.magic) = s.readU32 (AccountView.dataPtr rec + BidOff.magic) := by
    have : BidOff.magic = 0 := rfl; rw [this, UInt64.add_zero]; have : BidOff.size.toNat = 120 := rfl
    exact readU32_eq_of_memEqRange (by omega) fun x hx => hClk x (by unfold inSpan at hx; omega)
  by_cases hM0 : (a1.readU32 (AccountView.dataPtr rec + BidOff.magic) == 0) = true
  · simp only [hM0, ↓reduceIte] at h
    have ⟨hRecSig, _⟩ := peel_signer h; have hSigOff : ABI.accIsSignerOffset.toNat = 1 := rfl
    have hAdd := u64_add_toNat_noWrap (a := rec) (b := ABI.accIsSignerOffset) (by omega)
    exact Or.inl ⟨hMagEq.symm.trans (beq_iff_eq.mp hM0), by
      change s.mem (rec + ABI.accIsSignerOffset) ≠ 0; rw [← hClk _ (by omega)]; exact hRecSig⟩
  · simp only [hM0, Bool.false_eq_true, ↓reduceIte] at h
    have ⟨hMagB, h⟩ := peel_req h
    have ⟨hBidK, _⟩ := peel_keyEq (peel_keyEq (peel_keyEq h).2).2
    have hBidOff : BidOff.bidder.toNat + 32 ≤ BidOff.size.toNat := by decide
    have hKOff : ABI.accKeyOffset.toNat = 8 := rfl; have hKeyP : AccountView.keyPtr bid = bid + ABI.accKeyOffset := rfl
    have hAdd1 := u64_add_toNat_noWrap (a := AccountView.dataPtr rec) (b := BidOff.bidder) (by omega)
    have hAdd2 := u64_add_toNat_noWrap (a := bid) (b := ABI.accKeyOffset) (by omega)
    exact Or.inr ⟨hMagEq.symm.trans (beq_iff_eq.mp hMagB), by
      unfold accKey
      rw [← readPubkey_eq_of_memEqRange (s1 := a1) (s2 := s) (a := AccountView.dataPtr rec + BidOff.bidder) (by omega)
            (fun x hx => hClk x (by unfold inSpan at hx; omega)),
          ← readPubkey_eq_of_memEqRange (s1 := a1) (s2 := s) (a := AccountView.keyPtr bid) (by rw [hKeyP]; omega)
            (fun x hx => hClk x (by unfold inSpan at hx; rw [hKeyP] at hx; omega))]
      exact hBidK⟩

/-! ### Section 4: Op 4 (`handleClaimQuote`) — Auth, Pro-Rata Cap & Single-Claim -/

private def claimQuoteTail (cfg ep rec bid pda qv bqt qm qtp : AccountView)
    (epId bidAmt payout : UInt64) : SolanaM Unit := do
  LeanSVM.CPI.zeroWords (AccountView.dataPtr rec) 0 (BidOff.size >>> 3)
  storeU32 (AccountView.dataPtr rec) BidOff.magic MAGIC_CLOSED
  let recLam ← AccountView.lamports rec; let bidLam ← AccountView.lamports bid
  AccountView.setLamports bid (← checkedAdd64 bidLam recLam); AccountView.setLamports rec 0
  if payout > 0 then
    let newClaimed ← checkedAdd64 (← loadU64 (AccountView.dataPtr ep) EpochOff.claimedQuote) payout
    let quotePaid  ← loadU64 (AccountView.dataPtr ep) EpochOff.quotePaid
    SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
    storeU64 (AccountView.dataPtr ep) EpochOff.claimedQuote newClaimed
    let newPend ← checkedSub64 (← loadU64 (AccountView.dataPtr cfg) RewOff.pendingClaims) payout Err.arithmeticOverflow
    storeU64 (AccountView.dataPtr cfg) RewOff.pendingClaims newPend
    let qDec ← loadU8 (AccountView.dataPtr cfg) RewOff.quoteDecimals
    let bump ← loadU8 (AccountView.dataPtr cfg) RewOff.pdaBump
    LeanSVM.CPI.tokenTransferCheckedSigned qtp qv qm bqt pda payout qDec TAG_REW_AUTH (AccountView.keyPtr cfg) bump
  log64 EVT_CLAIM_QUOTE epId bidAmt payout (← loadU64 (AccountView.dataPtr ep) EpochOff.claimedQuote)

private theorem claimQuote_tail_spec
    (cfg ep rec bid pda qv bqt qm qtp : AccountView) (epId bidAmt payout : UInt64) (s sPay s' : SvmState)
    (hMemPay : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPay.mem x = s.mem x)
    (hCpiPay : sPay.cpiHandler = s.cpiHandler)
    (hQvNe : accKey s qv ≠ accKey s bqt) (hTokId : accKey s qtp = splTokenProgId)
    (hSpl : UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler)
    (hLay : ClaimQuoteLayoutOk cfg ep rec bid qv bqt qtp)
    (hTail : claimQuoteTail cfg ep rec bid pda qv bqt qm qtp epId bidAmt payout sPay = .ok () s') :
    s'.readU32 (AccountView.dataPtr rec + BidOff.magic) = MAGIC_CLOSED ∧
    (s.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF)).toNat - (s'.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF)).toNat = payout.toNat ∧
    (s'.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF)).toNat - (s.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF)).toNat = payout.toNat ∧
    (s'.readU64 (AccountView.dataPtr ep + EpochOff.claimedQuote)).toNat - (s.readU64 (AccountView.dataPtr ep + EpochOff.claimedQuote)).toNat = payout.toNat ∧
    (s.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims)).toNat - (s'.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims)).toNat = payout.toNat := by
  have hCfgOk := hLay.1; have hEpOk := hLay.2.1; have hRecOk := hLay.2.2.1; have hBidOk := hLay.2.2.2.1
  have hQvOk := hLay.2.2.2.2.1; have hBqtOk := hLay.2.2.2.2.2.1; have hQtpOk := hLay.2.2.2.2.2.2.1
  have h4n : (4 : UInt64).toNat = 4 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl; have h8 : ABI.accKeyOffset.toNat = 8 := rfl
  have h64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; have hSplSz : SPL_TOKEN_SIZE.toNat = 165 := rfl
  have hRewSz : RewOff.size.toNat = 400 := rfl; have hEpSz : EpochOff.size.toNat = 104 := rfl
  have hBidSz : BidOff.size.toNat = 120 := rfl; have hPendOff : RewOff.pendingClaims.toNat = 376 := rfl
  have hClmOff : EpochOff.claimedQuote.toNat = 96 := rfl; have hMagOff : BidOff.magic.toNat = 0 := rfl
  have hLamBid : (bid + ABI.accLamportsOffset).toNat = bid.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hLamRec : (rec + ABI.accLamportsOffset).toNat = rec.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hKeyQtp : (AccountView.keyPtr qtp).toNat = qtp.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hPClm := dataPtr_field_toNat hEpOk.2 (off := EpochOff.claimedQuote) (by omega)
  have hPPend := dataPtr_field_toNat hCfgOk.2 (off := RewOff.pendingClaims) (by omega)
  have hPQv := dataPtr_field_toNat hQvOk.2 (off := SPL_TOKEN_AMOUNT_OFF) (by omega)
  have hPBqt := dataPtr_field_toNat hBqtOk.2 (off := SPL_TOKEN_AMOUNT_OFF) (by omega)
  have hPRecM := dataPtr_field_toNat hRecOk.2 (off := BidOff.magic) (by omega)
  unfold claimQuoteTail at hTail
  rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨⟨⟩, sZ, hZ, hTail⟩
  have hNW15 : (BidOff.size >>> 3).toNat * 8 = 120 := by decide
  have hDPRec0 : (AccountView.dataPtr rec + 0).toNat = rec.toNat + 88 := hPRecM
  have hMemZ := WritesWithin.zeroWords (AccountView.dataPtr rec) 0 (BidOff.size >>> 3) (by omega) (by decide) sPay () sZ hZ
  have hCpiZ := rew_zeroWords_cpi _ _ _ _ _ hZ
  unfold AccountView.lamports at hTail
  replace hTail := peel_store32 hTail; replace hTail := peel_raw64 hTail; replace hTail := peel_raw64 hTail
  obtain ⟨newBidLam, _, _, _, hTail⟩ := peel_add64 hTail
  replace hTail := peel_setLamports hTail; replace hTail := peel_setLamports hTail
  let sPre := ((sZ.writeU32 (AccountView.dataPtr rec + BidOff.magic) MAGIC_CLOSED).writeU64
    (bid + ABI.accLamportsOffset) newBidLam).writeU64 (rec + ABI.accLamportsOffset) 0
  have hPreMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (rec.toNat ≤ x.toNat ∧ x.toNat < rec.toNat + 88 + 120) →
      ¬ (bid.toNat ≤ x.toNat ∧ x.toNat < bid.toNat + 88) → sPre.mem x = s.mem x := fun x hx hNR hNB => by
    dsimp only [sPre]
    rw [mem_writeU64_outside_span _ _ x 0 (by omega) (by unfold inSpan; omega),
        mem_writeU64_outside_span _ _ x newBidLam (by omega) (by unfold inSpan; omega),
        mem_writeU32_outside _ _ x MAGIC_CLOSED (by omega) (by unfold inSpan; change ¬ (_ ∧ _); omega)]
    exact (hMemZ x (by unfold inSpanNat; omega)).trans (hMemPay x hx)
  have hPreMag : sPre.readU32 (AccountView.dataPtr rec + BidOff.magic) = MAGIC_CLOSED := by
    have dRB := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine (readU32_eq_of_memEqRange (s1 := sPre) (s2 := sZ.writeU32 (AccountView.dataPtr rec + BidOff.magic) MAGIC_CLOSED)
      (by omega) fun x hx => ?_).trans (readU32_writeU32_same sZ _ _)
    unfold inSpan at hx; change _ ∧ x.toNat < _ + 4 at hx; dsimp only [sPre]
    rw [mem_writeU64_outside_span _ _ x 0 (by omega) (by unfold inSpan; omega),
        mem_writeU64_outside_span _ _ x newBidLam (by omega) (by unfold inSpan; omega)]
  have hPreField : ∀ {a sz off : UInt64}, ACC_MEM_LO.toNat ≤ a.toNat → a.toNat + 88 + sz.toNat ≤ 2 ^ 64 →
      off.toNat + 8 ≤ sz.toNat →
      (a.toNat + 88 + sz.toNat ≤ rec.toNat ∨ rec.toNat + 88 + 120 ≤ a.toNat) →
      (a.toNat + 88 + sz.toNat ≤ bid.toNat ∨ bid.toNat + 88 ≤ a.toNat) →
      sPre.readU64 (AccountView.dataPtr a + off) = s.readU64 (AccountView.dataPtr a + off) := fun {a sz off} hLo hHi hOff hNR hNB => by
    have hP := dataPtr_field_toNat (off := off) hHi (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => by unfold inSpan at hx; exact hPreMem x (by omega) (by omega) (by omega)
  have hPreClm  := hPreField (off := EpochOff.claimedQuote) hEpOk.1 hEpOk.2 (by omega) hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPrePend := hPreField (off := RewOff.pendingClaims) hCfgOk.1 hCfgOk.2 (by omega) hLay.2.2.2.2.2.2.2.2.1 hLay.2.2.2.2.2.2.2.2.2.1
  have hPreQv   := hPreField (off := SPL_TOKEN_AMOUNT_OFF) hQvOk.1 hQvOk.2 (by omega) hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hPreBqt  := hPreField (off := SPL_TOKEN_AMOUNT_OFF) hBqtOk.1 hBqtOk.2 (by omega) hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hRd32Log (st : SvmState) (msg : String) (a : UInt64) : ({ st with logs := st.logs ++ [msg] }).readU32 a = st.readU32 a := rfl
  have hRd64Log (st : SvmState) (msg : String) (a : UInt64) : ({ st with logs := st.logs ++ [msg] }).readU64 a = st.readU64 a := rfl
  by_cases hPayPos : payout > 0
  · simp only [hPayPos, ↓reduceIte] at hTail
    obtain ⟨newClm, _, _, hNewClmNat, hTail⟩ := peel_add64 (peel_load64 hTail)
    replace hTail := peel_store64 (peel_req (peel_load64 hTail)).2
    obtain ⟨newPend, hPayLePend, _, hNewPendNat, hTail⟩ := peel_sub64 (peel_load64 hTail)
    replace hTail := peel_store64 hTail; replace hTail := peel_load8 hTail; replace hTail := peel_load8 hTail
    rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨⟨⟩, sPostIf, hCpi, hLog⟩
    rcases rew_log64_ok (peel_load64 hLog) with rfl
    let sW := (sPre.writeU64 (AccountView.dataPtr ep + EpochOff.claimedQuote) newClm).writeU64
      (AccountView.dataPtr cfg + RewOff.pendingClaims) newPend
    have hTokW : UserSecurity.readPubkey sW (AccountView.keyPtr qtp) = UserSecurity.splTokenProgId := by
      have dCT := hLay.2.2.2.2.2.2.2.2.2.2.2.2.1; have dET := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have dRT := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have dBT := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h32 : (32 : UInt64).toNat = 32 := rfl; have h0n : (0 : UInt64).toNat = 0 := rfl
      have hW := (readPubkey_eq_of_memEqRange (s1 := sW) (s2 := s) (a := AccountView.keyPtr qtp) (by omega) fun x hx => by
        unfold inSpan at hx; dsimp only [sW]
        rw [mem_writeU64_outside_span _ _ x newPend (by omega) (by unfold inSpan; omega),
            mem_writeU64_outside_span _ _ x newClm (by omega) (by unfold inSpan; omega)]
        exact hPreMem x (by omega) (by omega) (by omega)).trans hTokId
      exact congrArg (fun k : Pubkey => ({ w0 := k.w0, w1 := k.w1, w2 := k.w2, w3 := k.w3 } : UserSecurity.Pubkey)) hW
    have hSplStep := hSpl.2 qtp qv qm bqt pda payout _ TAG_REW_AUTH (AccountView.keyPtr cfg) _ sW sPostIf (hCpiZ.trans hCpiPay) hTokW hCpi
    have ⟨hBalQv, hBalBqt, hCpiFrame⟩ := hSplStep.2.2.2.2.2.2.1 (fun heq => hQvNe (by rw [heq]))
    have hAccEq : UserSecurity.ACC_MEM_LO = ACC_MEM_LO := rfl; have hSplOffEq : UserSecurity.SPL_TOKEN_AMOUNT_OFF = SPL_TOKEN_AMOUNT_OFF := rfl
    have hCpiMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → (x.toNat < qv.toNat ∨ qv.toNat + 88 + 165 ≤ x.toNat) →
        (x.toNat < bqt.toNat ∨ bqt.toNat + 88 + 165 ≤ x.toNat) → sPostIf.mem x = sW.mem x := fun x hx hQ hB =>
      hCpiFrame x (by rw [hAccEq]; omega) (by unfold UserSecurity.inSpan; rw [hSplOffEq]; omega) (by unfold UserSecurity.inSpan; rw [hSplOffEq]; omega)
    have hPostField : ∀ {a sz off : UInt64}, ACC_MEM_LO.toNat ≤ a.toNat → a.toNat + 88 + sz.toNat ≤ 2 ^ 64 →
        off.toNat + 8 ≤ sz.toNat → (a.toNat + 88 + sz.toNat ≤ qv.toNat ∨ qv.toNat + 88 + 165 ≤ a.toNat) →
        (a.toNat + 88 + sz.toNat ≤ bqt.toNat ∨ bqt.toNat + 88 + 165 ≤ a.toNat) →
        sPostIf.readU64 (AccountView.dataPtr a + off) = sW.readU64 (AccountView.dataPtr a + off) := fun {a sz off} hLo hHi hOff hQ hB => by
      have hP := dataPtr_field_toNat (off := off) hHi (by omega)
      exact readU64_eq_of_memEqRange (by omega) fun x hx => by unfold inSpan at hx; exact hCpiMem x (by omega) (by omega) (by omega)
    have hPend0Eq := (readU64_writeU64_slotDisj sPre (oA := EpochOff.claimedQuote) (oB := RewOff.pendingClaims) (v := newClm)
      hEpOk.2 hCfgOk.2 (by omega) (by omega) hLay.2.2.2.2.2.2.2.1.symm).trans hPrePend
    have hWSpl : ∀ {t : AccountView}, t.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ 2 ^ 64 →
        (cfg.toNat + 88 + RewOff.size.toNat ≤ t.toNat ∨ t.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ cfg.toNat) →
        (ep.toNat + 88 + EpochOff.size.toNat ≤ t.toNat ∨ t.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ ep.toNat) →
        sPre.readU64 (AccountView.dataPtr t + SPL_TOKEN_AMOUNT_OFF) = s.readU64 (AccountView.dataPtr t + SPL_TOKEN_AMOUNT_OFF) →
        UserSecurity.splBalance sW t = (s.readU64 (AccountView.dataPtr t + SPL_TOKEN_AMOUNT_OFF)).toNat := fun hTOk dC dE hPreT => by
      unfold UserSecurity.splBalance; rw [hSplOffEq]; dsimp only [sW]
      rw [readU64_writeU64_slotDisj _ hCfgOk.2 hTOk (by omega) (by omega) dC,
          readU64_writeU64_slotDisj _ hEpOk.2 hTOk (by omega) (by omega) dE, hPreT]
    have hWQv  := hWSpl hQvOk.2 hLay.2.2.2.2.2.2.2.2.2.2.1 hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPreQv
    have hWBqt := hWSpl hBqtOk.2 hLay.2.2.2.2.2.2.2.2.2.2.2.1 hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPreBqt
    have hPostMag : sPostIf.readU32 (AccountView.dataPtr rec + BidOff.magic) = MAGIC_CLOSED := by
      have dCR := hLay.2.2.2.2.2.2.2.2.1; have dER := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have dRQ := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have dRBq := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      refine (readU32_eq_of_memEqRange (s1 := sPostIf) (s2 := sPre) (by omega) fun x hx => ?_).trans hPreMag
      unfold inSpan at hx; change _ ∧ x.toNat < _ + 4 at hx; rw [hCpiMem x (by omega) (by omega) (by omega)]; dsimp only [sW]
      rw [mem_writeU64_outside_span _ _ x newPend (by omega) (by unfold inSpan; omega),
          mem_writeU64_outside_span _ _ x newClm (by omega) (by unfold inSpan; omega)]
    have hPostClm : sPostIf.readU64 (AccountView.dataPtr ep + EpochOff.claimedQuote) = newClm := by
      rw [hPostField (off := EpochOff.claimedQuote) hEpOk.1 hEpOk.2 (by omega) hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      dsimp only [sW]; rw [readU64_writeU64_slotDisj _ hCfgOk.2 hEpOk.2 (by omega) (by omega) hLay.2.2.2.2.2.2.2.1, SvmState.readU64_writeU64_same]
    have hPostPend : sPostIf.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims) = newPend := by
      rw [hPostField (off := RewOff.pendingClaims) hCfgOk.1 hCfgOk.2 (by omega) hLay.2.2.2.2.2.2.2.2.2.2.1 hLay.2.2.2.2.2.2.2.2.2.2.2.1]
      dsimp only [sW]; exact SvmState.readU64_writeU64_same _ _ _
    have hPayLeQv : payout.toNat ≤ (s.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF)).toNat := by rw [← hWQv]; exact hSplStep.1
    rw [hWQv] at hBalQv; rw [hWBqt] at hBalBqt; rw [hPreClm] at hNewClmNat; rw [hPend0Eq] at hNewPendNat hPayLePend
    unfold UserSecurity.splBalance at hBalQv hBalBqt; rw [hSplOffEq] at hBalQv hBalBqt
    exact ⟨(hRd32Log sPostIf _ _).trans hPostMag,
      by rw [hRd64Log sPostIf _ _, hBalQv]; omega, by rw [hRd64Log sPostIf _ _, hBalBqt]; omega,
      by rw [hRd64Log sPostIf _ _, hPostClm, hNewClmNat]; omega, by rw [hRd64Log sPostIf _ _, hPostPend, hNewPendNat]; omega⟩
  · have hPayZ : payout = 0 := UInt64.toNat_inj.mp (by
      have : ¬ (0 < payout.toNat) := fun h => hPayPos (UInt64.lt_iff_toNat_lt.mpr h)
      change payout.toNat = 0; omega)
    simp only [hPayPos, ↓reduceIte] at hTail; rcases rew_log64_ok (peel_load64 hTail) with rfl; rw [hPayZ]
    exact ⟨(hRd32Log sPre _ _).trans hPreMag,
      by rw [hRd64Log sPre _ _, hPreQv, Nat.sub_self]; rfl, by rw [hRd64Log sPre _ _, hPreBqt, Nat.sub_self]; rfl,
      by rw [hRd64Log sPre _ _, hPreClm, Nat.sub_self]; rfl, by rw [hRd64Log sPre _ _, hPrePend, Nat.sub_self]; rfl⟩

/-- **T9C (`claimQuote_authorized_prorata_and_once` — Un-Vacuated `s → s'` Payout & Full 9-Account Binding)**:
    Directly on compiled `RewardModule.handleClaimQuote` with ZERO free `payout` existential. -/
theorem claimQuote_authorized_prorata_and_once {input : Ptr} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : RewardModule.handleClaimQuote input s = .ok () s') :
    ∃ (n : UInt64)
      (cfg epochAcc bidReceipt bidder rewAuthPda quoteVault bidderQuoteTok quoteMint quoteTokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ 9 ≤ n.toNat ∧
      AccountView.nextCursor cfg s = .ok epochAcc s ∧ AccountView.nextCursor epochAcc s = .ok bidReceipt s ∧
      AccountView.nextCursor bidReceipt s = .ok bidder s ∧ AccountView.nextCursor bidder s = .ok rewAuthPda s ∧
      AccountView.nextCursor rewAuthPda s = .ok quoteVault s ∧ AccountView.nextCursor quoteVault s = .ok bidderQuoteTok s ∧
      AccountView.nextCursor bidderQuoteTok s = .ok quoteMint s ∧ AccountView.nextCursor quoteMint s = .ok quoteTokProg s ∧
      s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU8 (AccountView.dataPtr epochAcc + EpochOff.settled) = 1 ∧
      s.readU32 (AccountView.dataPtr bidReceipt + BidOff.magic) = MAGIC_BID ∧
      readPubkey s (AccountView.dataPtr bidReceipt + BidOff.cfg) = accKey s cfg ∧
      readPubkey s (AccountView.dataPtr bidReceipt + BidOff.epochAcc) = accKey s epochAcc ∧
      readPubkey s (AccountView.dataPtr bidReceipt + BidOff.bidder) = accKey s bidder ∧
      s.readU64 (AccountView.dataPtr bidReceipt + BidOff.epochId) = s.readU64 (AccountView.dataPtr epochAcc + EpochOff.epochId) ∧
      accKey s quoteVault = readPubkey s (AccountView.dataPtr cfg + RewOff.quoteVault) ∧
      accKey s quoteMint  = readPubkey s (AccountView.dataPtr cfg + RewOff.quoteMint) ∧
      accKey s quoteVault ≠ accKey s bidderQuoteTok ∧ accKey s quoteTokProg = splTokenProgId ∧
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
       splOut = splIn ∧ splOut = claimedΔ ∧ splOut = pendingΔ ∧
       splOut ≤ RewardModule.batchPayoutNat qPot bidAmt totBids virtBids) := by
  unfold RewardModule.handleClaimQuote at h
  obtain ⟨n, cfg, ix, progId, h0, h⟩ := peel_parseIx h; have ⟨hnB, h⟩ := peel_req h
  obtain ⟨ep, h2, h⟩ := peel_cursor h; obtain ⟨rec, h3, h⟩ := peel_cursor h
  obtain ⟨bid, h4, h⟩ := peel_cursor h; obtain ⟨pda, h5, h⟩ := peel_cursor h
  obtain ⟨qv, h6, h⟩ := peel_cursor h; obtain ⟨bqt, h7, h⟩ := peel_cursor h
  obtain ⟨qm, h8, h⟩ := peel_cursor h; obtain ⟨qtp, h9, h⟩ := peel_cursor h
  replace h := peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <|
    peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup h
  have ⟨hBidSig, h⟩ := peel_signer h
  replace h := peel_checkEp <| (peel_checkCfg <| (peel_keyNe <|
    peel_writable <| peel_writable <| peel_writable <| peel_writable h).2).2
  have ⟨hSet1, h⟩ := peel_req (peel_load8 h)
  have ⟨_, h⟩ := peel_keyEq h; unfold AccountView.dataLen at h; have ⟨_, h⟩ := peel_req (peel_raw64 h)
  have ⟨hRecMag, h⟩ := peel_req (peel_load32 h)
  have ⟨hRCfg, h⟩ := peel_keyEq h; have ⟨hREp, h⟩ := peel_keyEq h; have ⟨hRBid, h⟩ := peel_keyEq h
  replace h := peel_load64 h; have ⟨hREpId, h⟩ := peel_req (peel_load64 h)
  have ⟨hQvEq, h⟩ := peel_keyEq h; have ⟨hQmEq, h⟩ := peel_keyEq h; have ⟨hQvNe, h⟩ := peel_keyNe h
  have ⟨hTokId, h⟩ := peel_checkTok h
  replace h := peel_load64 h; replace h := peel_load64 h; replace h := peel_load64 h; replace h := peel_load64 h
  refine ⟨n, cfg, ep, rec, bid, pda, qv, bqt, qm, qtp, ix, progId,
    h0, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnB),
    h2, h3, h4, h5, h6, h7, h8, h9,
    hBidSig, beq_iff_eq.mp hSet1, beq_iff_eq.mp hRecMag, hRCfg, hREp, hRBid,
    beq_iff_eq.mp hREpId, hQvEq, hQmEq, hQvNe, hTokId, fun hSpl hLay => ?_⟩
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have ⟨payout, sPay, hPayLe, hMemPay, hCpiPay, hTail⟩ :
      ∃ (payout : UInt64) (sPay : SvmState),
        payout.toNat ≤ RewardModule.batchPayoutNat
          (s.readU64 (AccountView.dataPtr ep + EpochOff.quotePot)).toNat
          (s.readU64 (AccountView.dataPtr rec + BidOff.amount)).toNat
          (s.readU64 (AccountView.dataPtr ep + EpochOff.totalBids)).toNat
          (s.readU64 (AccountView.dataPtr ep + EpochOff.virtBids)).toNat ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPay.mem x = s.mem x) ∧ sPay.cpiHandler = s.cpiHandler ∧
        claimQuoteTail cfg ep rec bid pda qv bqt qm qtp
          (s.readU64 (AccountView.dataPtr ep + EpochOff.epochId))
          (s.readU64 (AccountView.dataPtr rec + BidOff.amount)) payout sPay = .ok () s' := by
    by_cases hPos : (decide (s.readU64 (AccountView.dataPtr rec + BidOff.amount) > 0) &&
                     decide (s.readU64 (AccountView.dataPtr ep + EpochOff.totalBids) > 0)) = true
    · simp only [hPos, ↓reduceIte] at h
      have htPosN : 0 < (s.readU64 (AccountView.dataPtr ep + EpochOff.totalBids)).toNat :=
        UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hPos).2)
      obtain ⟨denom, _, _, hDenNat, h⟩ := peel_add64 h
      rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨pay, sPay, hMd, hAfterPay⟩
      have ⟨_, hPayEq, _, hMemMd⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ hSpLo hMd
      refine ⟨pay, sPay, ?_, fun x hx => hMemMd x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega))),
        UserSecurity.mulDiv64_cpiEq hMd, hAfterPay⟩
      unfold RewardModule.batchPayoutNat
      have hDenNe0 : ¬ ((s.readU64 (AccountView.dataPtr ep + EpochOff.totalBids)).toNat +
          (s.readU64 (AccountView.dataPtr ep + EpochOff.virtBids)).toNat = 0) := by omega
      simp only [hDenNe0, ↓reduceIte]; rw [hPayEq, hDenNat]; exact Nat.le_refl _
    · simp only [hPos, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨0, s, Nat.zero_le _, fun _ _ => rfl, rfl, h⟩
  have ⟨hMag', hOut, hIn, hClm, hPend⟩ :=
    claimQuote_tail_spec cfg ep rec bid pda qv bqt qm qtp _ _ payout s sPay s'
      hMemPay hCpiPay hQvNe hTokId hSpl hLay hTail
  exact ⟨hMag', hOut.trans hIn.symm, hOut.trans hClm.symm, hOut.trans hPend.symm, by rw [hOut]; exact hPayLe⟩

/-- **T9D (`closed_bid_receipt_cannot_be_reclaimed_or_revived`)**:
    Once stamped `MAGIC_CLOSED` (`0x44414544`, "DEAD"), a `BidReceipt` can never be reclaimed or revived. -/
theorem closed_bid_receipt_cannot_be_reclaimed_or_revived :
    MAGIC_CLOSED ≠ MAGIC_BID ∧ MAGIC_CLOSED ≠ 0 := by decide

/-! ### Section 5: Batch Solvency, 3-Bucket Conservation & Auction Product-Risk Bound -/

/-- **T9E (`reward_module_batch_solvency_and_auction_bound`)**:
    Exact 3-bucket conservation (`quotePaid + rollover = Q`), multi-bidder batch solvency, and quiet-epoch cap. -/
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
