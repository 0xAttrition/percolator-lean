/-
  Specs for the compiled reward-module handlers in `Percolator/RewardModule.lean`.

  Init (`handleInitReward`) stamps `MAGIC_REWARD`, copies the percolator program, dex, and
  market, stores the reward-authority bump, and leaves the six share/reward totals at zero.
  Deposit/stake (`handleSubmitBid`) and claim (`handleClaimQuote`) require the bidder
  signature and the pinned config. There is no withdraw: `dispatch` succeeds only for
  opcodes 0–4. Quote-pot conservation is the module's `xy = k` identity, and the
  authority pubkey slots sit apart from the mutable u64 buckets.
-/
import LeanSVM.Verify.DoStep
import LeanSVM.Verify.Pure
import LeanSVM.Verify.Specs
import LeanSVM.Verify.Memory
import Percolator.RewardModule

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep
open Percolator Percolator.RewardModule

namespace Percolator.Verify.TypedRewardModuleSpecs

private theorem peel_parseIx {β : Type} {input : Ptr}
    {f : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr → SolanaM β} {r : β} {s s' : SvmState}
    (h : (parseIxOnly input >>= f) s = .ok r s') :
    ∃ n cfg ix progId, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      f (n, cfg, ix, progId) s = .ok r s' := by
  rcases (do_bind_pure_ok_iff (PureM.parseIxOnly input) f r s s').mp h with ⟨⟨n, cfg, ix, progId⟩, h1, k1⟩
  exact ⟨n, cfg, ix, progId, h1, k1⟩

private theorem peel_cursor {β : Type} {a : AccountView} {f : AccountView → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.nextCursor a >>= f) s = .ok r s') :
    ∃ a', AccountView.nextCursor a s = .ok a' s ∧ f a' s = .ok r s' :=
  (do_bind_pure_ok_iff (PureM.nextCursor a) f r s s').mp h

private theorem peel_req {β : Type} {c : Bool} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (SolanaM.require c err >>= f) s = .ok r s') : c = true ∧ f () s = .ok r s' :=
  (do_require_bind_ok c err f r s s').mp h

private theorem peel_nonDup {β : Type} {a : AccountView} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (RewardModule.requireNonDup a >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (do_bind_ok_iff (RewardModule.requireNonDup a) f r s s').mp h with ⟨⟨⟩, s1, h1, k1⟩
  have ⟨_, hs⟩ := (AccountView.requireNonDup_ok_iff a PErr.aliasedAccounts s s1).mp h1
  cases hs
  exact k1

private theorem peel_raw8 {β : Type} {p : Ptr} {f : UInt8 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (rawLoadU8 p >>= f) s = .ok r s') : f (s.readU8 p) s = .ok r s' := by
  rcases (do_bind_pure_ok_iff (PureM.rawLoadU8 p) f r s s').mp h with ⟨v, h1, k1⟩
  have ⟨hv, hs⟩ := do_rawReadU8_ok h1
  cases hs; cases hv; exact k1

private theorem peel_load8 {β : Type} {b o : UInt64} {f : UInt8 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU8 b o >>= f) s = .ok r s') : f (s.readU8 (b + o)) s = .ok r s' := by
  rcases (do_bind_pure_ok_iff (PureM.loadU8 b o) f r s s').mp h with ⟨v, h1, k1⟩
  have ⟨hv, hs⟩ := do_loadU8_ok h1
  cases hs; cases hv; exact k1

private theorem peel_load16 {β : Type} {b o : UInt64} {f : UInt16 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU16 b o >>= f) s = .ok r s') : f (s.readU16 (b + o)) s = .ok r s' := by
  rcases (do_bind_pure_ok_iff (PureM.loadU16 b o) f r s s').mp h with ⟨v, h1, k1⟩
  have ⟨hv, hs⟩ := do_loadU16_ok h1
  cases hs; cases hv; exact k1

private theorem peel_load32 {β : Type} {b o : UInt64} {f : UInt32 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU32 b o >>= f) s = .ok r s') : f (s.readU32 (b + o)) s = .ok r s' := by
  rcases (do_bind_pure_ok_iff (PureM.loadU32 b o) f r s s').mp h with ⟨v, h1, k1⟩
  have ⟨hv, hs⟩ := do_loadU32_ok h1
  cases hs; cases hv; exact k1

private theorem peel_load64 {β : Type} {b o : UInt64} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU64 b o >>= f) s = .ok r s') : f (s.readU64 (b + o)) s = .ok r s' := by
  rcases (do_bind_pure_ok_iff (PureM.loadU64 b o) f r s s').mp h with ⟨v, h1, k1⟩
  have ⟨hv, hs⟩ := do_loadU64_ok h1
  cases hs; cases hv; exact k1

private theorem peel_dataLen {β : Type} {a : AccountView} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.dataLen a >>= f) s = .ok r s') :
    f (s.readU64 (a + ABI.accDataLenOffset)) s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨v, s1, h1, k1⟩
  unfold AccountView.dataLen at h1
  have ⟨hv, hs⟩ := do_rawReadU64_ok h1
  cases hs; cases hv; exact k1

private theorem peel_signer {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (AccountView.isSigner a >>= fun b => SolanaM.require b err >>= f) s = .ok r s') :
    s.readU8 (a + ABI.accIsSignerOffset) ≠ 0 ∧ f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, s1, h1, k1⟩
  simp only [AccountView.isSigner] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩
  have ⟨hb, k2⟩ := peel_req k1
  exact ⟨bne_iff_ne.mp hb, k2⟩

private theorem peel_writable {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (AccountView.isWritable a >>= fun b => SolanaM.require b err >>= f) s = .ok r s') :
    f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, s1, h1, k1⟩
  simp only [AccountView.isWritable] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩
  have ⟨_, k2⟩ := peel_req k1
  exact k2

private theorem peel_keyEq {β : Type} {a b err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (pubkeyEq a b >>= fun eq => SolanaM.require eq err >>= f) s = .ok r s') :
    readPubkey s a = readPubkey s b ∧ f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, s1, h1, k1⟩
  rcases (pubkeyEq_ok_iff ..).mp h1 with ⟨rfl, rfl⟩
  have ⟨heq, k2⟩ := peel_req k1
  exact ⟨of_decide_eq_true heq, k2⟩

private theorem peel_keyNe {β : Type} {a b err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (pubkeyEq a b >>= fun eq => SolanaM.require (!eq) err >>= f) s = .ok r s') :
    f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, s1, h1, k1⟩
  rcases (pubkeyEq_ok_iff ..).mp h1 with ⟨rfl, rfl⟩
  have ⟨_, k2⟩ := peel_req k1
  exact k2

private theorem peel_tok {β : Type} {a : AccountView} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkTokenProg a >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s1, h1, k1⟩
  cases (checkTokenProg_sound a s s1 h1).1
  exact k1

private theorem peel_tok22 {β : Type} {a : AccountView} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkTokenOr2022Prog a >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s1, h1, k1⟩
  cases (checkTokenOr2022Prog_sound a s s1 h1).1
  exact k1

private theorem peel_initTok {β : Type} {a b c d : AccountView} {f : Unit → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (checkInitializedTokAcc a b c d >>= f) s = .ok r s') : f () s = .ok r s' := by
  unfold checkInitializedTokAcc at h
  simp only [bind_assoc] at h
  have ⟨_, h⟩ := peel_keyEq h
  replace h := peel_dataLen h
  have ⟨_, h⟩ := peel_req h
  have ⟨_, h⟩ := peel_keyEq h
  have ⟨_, h⟩ := peel_keyEq h
  replace h := peel_load32 h
  have ⟨_, h⟩ := peel_req h
  replace h := peel_load8 h
  have ⟨_, h⟩ := peel_req h
  replace h := peel_load32 h
  have ⟨_, h⟩ := peel_req h
  exact h

private theorem peel_isNative {β : Type} {m : AccountView} {f : Bool → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (isNativeMint m >>= f) s = .ok r s') :
    ∃ b, f b s = .ok r s' := by
  unfold isNativeMint at h
  simp only [bind_assoc] at h
  replace h := peel_load64 h
  replace h := peel_load64 h
  replace h := peel_load64 h
  replace h := peel_load64 h
  rw [pure_bind] at h
  exact ⟨_, h⟩

private theorem peel_cfg {β : Type} {cfg : AccountView} {prog : Ptr} {f : Unit → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (checkRewardCfg cfg prog >>= f) s = .ok r s') :
    readPubkey s (AccountView.ownerPtr cfg) = readPubkey s prog ∧
    s.readU64 (cfg + ABI.accDataLenOffset) = RewOff.size ∧
    s.readU32 (AccountView.dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧
    f () s = .ok r s' := by
  unfold checkRewardCfg at h
  simp only [bind_assoc] at h
  have ⟨hOwn, h⟩ := peel_keyEq h
  replace h := peel_dataLen h
  have ⟨hlen, h⟩ := peel_req h
  replace h := peel_load32 h
  have ⟨hm, h⟩ := peel_req h
  exact ⟨hOwn, beq_iff_eq.mp hlen, beq_iff_eq.mp hm, h⟩

private theorem peel_ep {β : Type} {ep cfg : AccountView} {prog : Ptr} {f : Unit → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (checkEpochAcc ep cfg prog >>= f) s = .ok r s') : f () s = .ok r s' := by
  unfold checkEpochAcc at h
  simp only [bind_assoc] at h
  have ⟨_, h⟩ := peel_keyEq h
  replace h := peel_dataLen h
  have ⟨_, h⟩ := peel_req h
  replace h := peel_load32 h
  have ⟨_, h⟩ := peel_req h
  have ⟨_, h⟩ := peel_keyEq h
  exact h

private theorem tlv_state (tmData mintLen off0 : UInt64) (s0 s'0 : SvmState)
    (h0 : checkToken2022MintTlvLoop tmData off0 mintLen s0 = .ok () s'0) : s'0 = s0 := by
  have recfun : ∀ n off s s', mintLen.toNat - off.toNat = n →
      checkToken2022MintTlvLoop tmData off mintLen s = .ok () s' → s' = s := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih off s s' hn hrun
    rw [checkToken2022MintTlvLoop.eq_def] at hrun
    by_cases hle : off + 4 ≤ mintLen
    · simp only [hle, ↓reduceDIte] at hrun
      replace hrun := peel_load16 hrun
      replace hrun := peel_load16 hrun
      rcases (do_ite_ok_iff _ _ _ _ _ _).mp hrun with ⟨_, hrun⟩ | ⟨_, hrun⟩
      · cases hrun; rfl
      · have ⟨_, hrun⟩ := peel_req hrun
        split at hrun
        · next hnext =>
            apply ih (mintLen.toNat - (off + 4 + (s.readU16 (tmData + (off + 2))).toUInt64).toNat)
              (by
                have hlt : off.toNat < (off + 4 + (s.readU16 (tmData + (off + 2))).toUInt64).toNat :=
                  UInt64.lt_iff_toNat_lt.mp hnext.1
                have hle' : (off + 4 + (s.readU16 (tmData + (off + 2))).toUInt64).toNat ≤ mintLen.toNat :=
                  UInt64.le_iff_toNat_le.mp hnext.2
                omega)
              (off + 4 + (s.readU16 (tmData + (off + 2))).toUInt64) s s' rfl hrun
        · exact (do_fail_ok_iff RErr.mintMismatch () s s').mp hrun |>.elim
    · simp only [hle, ↓reduceDIte] at hrun
      cases hrun
      rfl
  exact recfun (mintLen.toNat - off0.toNat) off0 s0 s'0 rfl h0

private theorem peel_tlv {β : Type} {tm off len : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkToken2022MintTlvLoop tm off len >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s1, h1, k1⟩
  cases tlv_state tm len off s s1 h1
  exact k1

private theorem accMem_writeU64 (s : SvmState) (a v x : UInt64)
    (ha : a.toNat + 8 ≤ STACK_MEM_HI.toNat) (hx : ACC_MEM_LO.toNat ≤ x.toNat) :
    (s.writeU64 a v).mem x = s.mem x := by
  have h8 : (8 : UInt64).toNat = 8 := by decide
  apply mem_writeU64_outside_span
  · have hS : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    omega
  · exact stack_span_disjoint_account (by simpa [h8] using ha) hx

private theorem accMem_writeU32 (s : SvmState) (a : UInt64) (v : UInt32) (x : UInt64)
    (ha : a.toNat + 4 ≤ STACK_MEM_HI.toNat) (hx : ACC_MEM_LO.toNat ≤ x.toNat) :
    (s.writeU32 a v).mem x = s.mem x := by
  have h4 : (4 : UInt64).toNat = 4 := by decide
  apply mem_writeU32_outside
  · have hS : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    omega
  · exact stack_span_disjoint_account (by simpa [h4] using ha) hx

private theorem accMem_writeU8 (s : SvmState) (a : UInt64) (v : UInt8) (x : UInt64)
    (ha : a.toNat + 1 ≤ STACK_MEM_HI.toNat) (hx : ACC_MEM_LO.toNat ≤ x.toNat) :
    (s.writeU8 a v).mem x = s.mem x := by
  have h1 : (1 : UInt64).toNat = 1 := by decide
  apply mem_writeU8_outside
  exact stack_span_disjoint_account (by simpa [h1] using ha) hx

private theorem stepU64 {origin : UInt64 → UInt8} {s0 t : SvmState} {a v : UInt64}
    (hmem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s0.mem x = origin x)
    (hst : t = s0.writeU64 a v) (ha : a.toNat + 8 ≤ STACK_MEM_HI.toNat) :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = origin x := by
  intro x hx; rw [hst, accMem_writeU64 s0 a v x ha hx, hmem x hx]

private theorem stepU32 {origin : UInt64 → UInt8} {s0 t : SvmState} {a : UInt64} {v : UInt32}
    (hmem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s0.mem x = origin x)
    (hst : t = s0.writeU32 a v) (ha : a.toNat + 4 ≤ STACK_MEM_HI.toNat) :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = origin x := by
  intro x hx; rw [hst, accMem_writeU32 s0 a v x ha hx, hmem x hx]

private theorem stepU8 {origin : UInt64 → UInt8} {s0 t : SvmState} {a : UInt64} {v : UInt8}
    (hmem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s0.mem x = origin x)
    (hst : t = s0.writeU8 a v) (ha : a.toNat + 1 ≤ STACK_MEM_HI.toNat) :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = origin x := by
  intro x hx; rw [hst, accMem_writeU8 s0 a v x ha hx, hmem x hx]

private theorem cOff (c o : UInt64) (h : c.toNat + 400 < 2 ^ 64) (ho : o.toNat ≤ 400) :
    (c + o).toNat = c.toNat + o.toNat :=
  u64_add_toNat_noWrap (by omega)

private theorem offDisj (c o1 l1 o2 l2 : UInt64) (h : c.toNat + 400 < 2 ^ 64)
    (ho1 : o1.toNat + l1.toNat ≤ 400) (ho2 : o2.toNat + l2.toNat ≤ 400)
    (hd : o1.toNat + l1.toNat ≤ o2.toNat ∨ o2.toNat + l2.toNat ≤ o1.toNat) :
    spansDisjoint (c + o1) l1 (c + o2) l2 := by
  unfold spansDisjoint
  rw [cOff c o1 h (by omega), cOff c o2 h (by omega)]
  omega

private theorem insideDisj (c a k w : UInt64) (ha1 : c.toNat ≤ a.toNat)
    (ha2 : a.toNat + w.toNat ≤ c.toNat + 400) (hd : spansDisjoint c 400 k 32) :
    spansDisjoint a w k 32 := by
  have h400 : (400 : UInt64).toNat = 400 := by decide
  have h32 : (32 : UInt64).toNat = 32 := by decide
  unfold spansDisjoint at hd ⊢
  rw [h400] at hd
  rw [h32] at hd ⊢
  rcases hd with h1 | h2
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem offKey (c o k w : UInt64) (h : c.toNat + 400 < 2 ^ 64)
    (ho : o.toNat + w.toNat ≤ 400) (hd : spansDisjoint c 400 k 32) :
    spansDisjoint (c + o) w k 32 := by
  have he := cOff c o h (by omega)
  exact insideDisj c (c + o) k w (by rw [he]; omega) (by rw [he]; omega) hd

private theorem u8_keeps_u32 (s : SvmState) (b r : UInt64) (v : UInt8)
    (hr : r.toNat + 4 ≤ 2 ^ 64) (hd : spansDisjoint b 1 r 4) :
    (s.writeU8 b v).readU32 r = s.readU32 r := by
  apply readU32_eq_of_memEqRange hr
  intro x hx
  exact mem_writeU8_outside s b x v (not_inSpan_of_spansDisjoint hd hx)

private theorem u8_keeps_pk (s : SvmState) (b r : UInt64) (v : UInt8)
    (hr : r.toNat + 32 ≤ 2 ^ 64) (hd : spansDisjoint b 1 r 32) :
    readPubkey (s.writeU8 b v) r = readPubkey s r := by
  apply readPubkey_eq_of_memEqRange hr
  intro x hx
  exact mem_writeU8_outside s b x v (not_inSpan_of_spansDisjoint hd hx)

private theorem u32_keeps_u8 (s : SvmState) (a r : UInt64) (v : UInt32)
    (ha : a.toNat + 4 ≤ 2 ^ 64) (hd : spansDisjoint a 4 r 1) :
    (s.writeU32 a v).readU8 r = s.readU8 r := by
  apply readU8_eq_of_memEqRange
  intro x hx
  exact mem_writeU32_outside s a x v ha (not_inSpan_of_spansDisjoint hd hx)

private theorem u32_keeps_pk (s : SvmState) (a r : UInt64) (v : UInt32)
    (hr : r.toNat + 32 ≤ 2 ^ 64) (ha : a.toNat + 4 ≤ 2 ^ 64) (hd : spansDisjoint a 4 r 32) :
    readPubkey (s.writeU32 a v) r = readPubkey s r := by
  apply readPubkey_eq_of_memEqRange hr
  intro x hx
  exact mem_writeU32_outside s a x v ha (not_inSpan_of_spansDisjoint hd hx)

private theorem pk_keeps_u32 (s : SvmState) (a r : UInt64) (v : Pubkey)
    (ha : a.toNat + 32 ≤ 2 ^ 64) (hr : r.toNat + 4 ≤ 2 ^ 64) (hd : spansDisjoint a 32 r 4) :
    (writePubkey s a v).readU32 r = s.readU32 r := by
  apply readU32_eq_of_memEqRange hr
  intro x hx
  exact mem_writePubkey_outside_span s a x v ha (not_inSpan_of_spansDisjoint hd hx)

private theorem pk_keeps_u8 (s : SvmState) (a r : UInt64) (v : Pubkey)
    (ha : a.toNat + 32 ≤ 2 ^ 64) (hd : spansDisjoint a 32 r 1) :
    (writePubkey s a v).readU8 r = s.readU8 r := by
  apply readU8_eq_of_memEqRange
  intro x hx
  exact mem_writePubkey_outside_span s a x v ha (not_inSpan_of_spansDisjoint hd hx)

private theorem pk_keeps_pk (s : SvmState) (a r : UInt64) (v : Pubkey)
    (ha : a.toNat + 32 ≤ 2 ^ 64) (hr : r.toNat + 32 ≤ 2 ^ 64) (hd : spansDisjoint a 32 r 32) :
    readPubkey (writePubkey s a v) r = readPubkey s r :=
  readPubkey_writePubkey_disjoint s a r v ha hr hd

private theorem u8_hi (s : SvmState) (b c : UInt64) (v : UInt8)
    (hb : b.toNat + 1 ≤ c.toNat + 352)
    (hz : ∀ x, c.toNat + 352 ≤ x.toNat → x.toNat < c.toNat + 400 → s.mem x = 0) :
    ∀ x, c.toNat + 352 ≤ x.toNat → x.toNat < c.toNat + 400 → (s.writeU8 b v).mem x = 0 := by
  intro x hx1 hx2
  have h1 : (1 : UInt64).toNat = 1 := by decide
  rw [mem_writeU8_outside s b x v (by intro hin; unfold inSpan at hin; rw [h1] at hin; omega)]
  exact hz x hx1 hx2

private theorem u32_hi (s : SvmState) (a : UInt64) (v : UInt32) (c : UInt64)
    (ha : a.toNat + 4 ≤ c.toNat + 352) (hn : a.toNat + 4 ≤ 2 ^ 64)
    (hz : ∀ x, c.toNat + 352 ≤ x.toNat → x.toNat < c.toNat + 400 → s.mem x = 0) :
    ∀ x, c.toNat + 352 ≤ x.toNat → x.toNat < c.toNat + 400 → (s.writeU32 a v).mem x = 0 := by
  intro x hx1 hx2
  have h4 : (4 : UInt64).toNat = 4 := by decide
  rw [mem_writeU32_outside s a x v hn (by intro hin; unfold inSpan at hin; rw [h4] at hin; omega)]
  exact hz x hx1 hx2

private theorem pk_hi (s : SvmState) (a : UInt64) (v : Pubkey) (c : UInt64)
    (ha : a.toNat + 32 ≤ c.toNat + 352) (hn : a.toNat + 32 ≤ 2 ^ 64)
    (hz : ∀ x, c.toNat + 352 ≤ x.toNat → x.toNat < c.toNat + 400 → s.mem x = 0) :
    ∀ x, c.toNat + 352 ≤ x.toNat → x.toNat < c.toNat + 400 → (writePubkey s a v).mem x = 0 := by
  intro x hx1 hx2
  have h32 : (32 : UInt64).toNat = 32 := by decide
  rw [mem_writePubkey_outside_span s a x v hn
    (by intro hin; unfold inSpan at hin; rw [h32] at hin; omega)]
  exact hz x hx1 hx2

private theorem peel_storeU8 {p o : UInt64} {v : UInt8} {f : Unit → SolanaM Unit}
    {s s' : SvmState} (h : (storeU8 p o v >>= f) s = .ok () s') :
    f () (s.writeU8 (p + o) v) = .ok () s' := by
  rcases (do_bind_ok_iff (storeU8 p o v) f () s s').mp h with ⟨⟨⟩, t, ht, k⟩
  simp only [storeU8_ok_iff] at ht
  subst ht
  exact k

private theorem peel_storeU32 {p o : UInt64} {v : UInt32} {f : Unit → SolanaM Unit}
    {s s' : SvmState} (h : (storeU32 p o v >>= f) s = .ok () s') :
    f () (s.writeU32 (p + o) v) = .ok () s' := by
  rcases (do_bind_ok_iff (storeU32 p o v) f () s s').mp h with ⟨⟨⟩, t, ht, k⟩
  simp only [storeU32_ok_iff] at ht
  subst ht
  exact k

private theorem peel_storeU64 {p o v : UInt64} {f : Unit → SolanaM Unit}
    {s s' : SvmState} (h : (storeU64 p o v >>= f) s = .ok () s') :
    f () (s.writeU64 (p + o) v) = .ok () s' := by
  rcases (do_bind_ok_iff (storeU64 p o v) f () s s').mp h with ⟨⟨⟩, t, ht, k⟩
  simp only [storeU64_ok_iff] at ht
  subst ht
  exact k

private theorem peel_copy {dst src : Ptr} {f : Unit → SolanaM Unit} {s s' : SvmState}
    (hDisj : spansDisjoint dst 32 src 32) (hd : dst.toNat + 32 ≤ 2 ^ 64)
    (hs : src.toNat + 32 ≤ 2 ^ 64) (h : (pubkeyCopy dst src >>= f) s = .ok () s') :
    f () (writePubkey s dst (readPubkey s src)) = .ok () s' := by
  rcases (do_bind_ok_iff (pubkeyCopy dst src) f () s s').mp h with ⟨⟨⟩, t, ht, k⟩
  have ht' := (pubkeyCopy_ok_iff dst src s t hDisj hd hs).mp ht
  subst ht'
  exact k

private theorem stepStoreU8 {origin : UInt64 → UInt8} {s0 s' : SvmState} {p o : UInt64} {v : UInt8}
    {f : Unit → SolanaM Unit}
    (hmem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s0.mem x = origin x)
    (ha : (p + o).toNat + 1 ≤ STACK_MEM_HI.toNat)
    (h : (storeU8 p o v >>= f) s0 = .ok () s') :
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → (s0.writeU8 (p + o) v).mem x = origin x) ∧
      f () (s0.writeU8 (p + o) v) = .ok () s' := by
  rcases (do_bind_ok_iff (storeU8 p o v) f () s0 s').mp h with ⟨⟨⟩, t, ht, k⟩
  simp only [storeU8_ok_iff] at ht
  subst ht
  refine ⟨fun x hx => ?_, k⟩
  rw [accMem_writeU8 s0 (p + o) v x ha hx, hmem x hx]

private theorem stepStoreU32 {origin : UInt64 → UInt8} {s0 s' : SvmState} {p o : UInt64} {v : UInt32}
    {f : Unit → SolanaM Unit}
    (hmem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s0.mem x = origin x)
    (ha : (p + o).toNat + 4 ≤ STACK_MEM_HI.toNat)
    (h : (storeU32 p o v >>= f) s0 = .ok () s') :
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → (s0.writeU32 (p + o) v).mem x = origin x) ∧
      f () (s0.writeU32 (p + o) v) = .ok () s' := by
  rcases (do_bind_ok_iff (storeU32 p o v) f () s0 s').mp h with ⟨⟨⟩, t, ht, k⟩
  simp only [storeU32_ok_iff] at ht
  subst ht
  refine ⟨fun x hx => ?_, k⟩
  rw [accMem_writeU32 s0 (p + o) v x ha hx, hmem x hx]

private theorem stepStoreU64 {origin : UInt64 → UInt8} {s0 s' : SvmState} {p o v : UInt64}
    {f : Unit → SolanaM Unit}
    (hmem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s0.mem x = origin x)
    (ha : (p + o).toNat + 8 ≤ STACK_MEM_HI.toNat)
    (h : (storeU64 p o v >>= f) s0 = .ok () s') :
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → (s0.writeU64 (p + o) v).mem x = origin x) ∧
      f () (s0.writeU64 (p + o) v) = .ok () s' := by
  rcases (do_bind_ok_iff (storeU64 p o v) f () s0 s').mp h with ⟨⟨⟩, t, ht, k⟩
  simp only [storeU64_ok_iff] at ht
  subst ht
  refine ⟨fun x hx => ?_, k⟩
  rw [accMem_writeU64 s0 (p + o) v x ha hx, hmem x hx]

private theorem after_sha {buf : UInt64} {pre s' : SvmState} {f : UInt64 → SolanaM Unit}
    {origin : UInt64 → UInt8}
    (hmem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → pre.mem x = origin x)
    (hTop : buf.toNat + 144 ≤ STACK_MEM_HI.toNat)
    (h : (sysSha256 (buf + 32) 5 (buf + 112) >>= f) pre = .ok () s') :
    ∃ s2, (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s2.mem x = origin x) ∧ f 0 s2 = .ok () s' := by
  rcases (do_bind_ok_iff (sysSha256 (buf + 32) 5 (buf + 112)) f () pre s').mp h with ⟨rc, s2, hsha, hk⟩
  have hnot :
      ¬ ((buf + 112) = 0 ∨
          ((5 : UInt64) ≠ 0 ∧ ((buf + 32) = 0 ∨ (buf + 32).toNat % 8 ≠ 0)) ∨
          (5 : UInt64) > 20000) := by
    intro hbad
    have herr := (sysSha256_spec (buf + 32) 5 (buf + 112) pre).1 hbad
    rw [herr] at hsha
    cases hsha
  have h5ne : (5 : UInt64) ≠ 0 := by decide
  have h5le : (5 : UInt64) ≤ 20000 := by decide
  have hout0 : buf + 112 ≠ 0 := fun h0 => hnot (Or.inl h0)
  have hvec0 : buf + 32 ≠ 0 := fun h0 => hnot (Or.inr (Or.inl ⟨h5ne, Or.inl h0⟩))
  have halign : (buf + 32).toNat % 8 = 0 := by
    by_cases hmod : (buf + 32).toNat % 8 = 0
    · exact hmod
    · exact False.elim (hnot (Or.inr (Or.inl ⟨h5ne, Or.inr hmod⟩)))
  have h112 : (112 : UInt64).toNat = 112 := by decide
  have hb112 : (buf + 112).toNat = buf.toNat + 112 := by
    rw [u64_add_toNat_noWrap (by
      have hS : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega), h112]
  have hnw : (buf + 112).toNat + 32 ≤ 2 ^ 64 := by
    rw [hb112]
    have hLe : STACK_MEM_HI.toNat ≤ 2 ^ 64 := by decide
    omega
  obtain ⟨sH, hok, _, hmemH⟩ :=
    (sysSha256_spec (buf + 32) 5 (buf + 112) pre).2 hout0 (Or.inr ⟨hvec0, halign⟩) h5le hnw
  refine ⟨s2, ?_, ?_⟩
  · intro x hx
    have hcut : (buf + 112).toNat + 32 ≤ x.toNat := by
      rw [hb112]
      have hA : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    have hsame := hsha.symm.trans hok
    cases hsame
    rw [hmemH x (Or.inr hcut), hmem x hx]
  · have hsame := hsha.symm.trans hok
    cases hsame
    exact hk

/-- `verifyRewAuthPda` writes only its 144-byte stack frame, then hashes that frame. -/
private theorem verify_acc_mem (cfg pda : AccountView) (bump : UInt8) (progId : Ptr)
    (s s' : SvmState) (hSp : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : verifyRewAuthPda cfg pda bump progId s = .ok () s') :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold verifyRewAuthPda at h
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, h⟩
  simp only [AccountView.isSigner] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩
  have ⟨_, h⟩ := peel_req h
  rcases (do_bind_ok_iff (stackAlloc 144) _ () _ _).mp h with ⟨buf, sA, ha, h⟩
  simp only [stackAlloc_ok_iff] at ha
  have hAlign : ((144 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 144 := by decide
  rw [hAlign] at ha
  obtain ⟨hbuf, hsA⟩ := ha
  subst hsA
  have h144 : (144 : UInt64).toNat = 144 := by decide
  have hSpU : (144 : UInt64).toNat ≤ s.stackSp.toNat := by rw [h144]; exact hSp
  have hSub : buf.toNat = s.stackSp.toNat - 144 := by
    rw [hbuf, u64_sub_toNat_noWrap hSpU, h144]
  have hTop : buf.toNat + 144 ≤ STACK_MEM_HI.toNat := by rw [hSub]; omega
  have hS : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have addLe (off : UInt64) (w : Nat) (hw : off.toNat + w ≤ 144) :
      (buf + off).toNat + w ≤ STACK_MEM_HI.toNat := by
    have he := u64_add_toNat_noWrap (a := buf) (b := off) (by omega)
    rw [he]; omega
  have add2 (o1 o2 : UInt64) (w : Nat) (hw : o1.toNat + o2.toNat + w ≤ 144) :
      ((buf + o1) + o2).toNat + w ≤ STACK_MEM_HI.toNat := by
    have h1 := u64_add_toNat_noWrap (a := buf) (b := o1) (by omega)
    have h2 := u64_add_toNat_noWrap (a := buf + o1) (b := o2) (by rw [h1]; omega)
    rw [h2, h1]; omega
  have hmem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ({s with stackSp := buf} : SvmState).mem x = s.mem x :=
    fun _ _ => rfl
  have ⟨hmem, h⟩ := stepStoreU32 hmem (addLe 0 4 (by decide)) h
  have ⟨hmem, h⟩ := stepStoreU8 hmem (addLe 4 1 (by decide)) h
  have ⟨hmem, h⟩ := stepStoreU64 hmem (addLe 8 8 (by decide)) h
  have ⟨hmem, h⟩ := stepStoreU64 hmem (addLe 16 8 (by decide)) h
  have ⟨hmem, h⟩ := stepStoreU32 hmem (addLe 24 4 (by decide)) h
  have ⟨hmem, h⟩ := stepStoreU8 hmem (addLe 28 1 (by decide)) h
  dsimp only at h
  have ⟨hmem, h⟩ := stepStoreU64 hmem (add2 32 0 8 (by decide)) h
  have ⟨hmem, h⟩ := stepStoreU64 hmem (add2 32 8 8 (by decide)) h
  have ⟨hmem, h⟩ := stepStoreU64 hmem (add2 32 16 8 (by decide)) h
  have ⟨hmem, h⟩ := stepStoreU64 hmem (add2 32 24 8 (by decide)) h
  have ⟨hmem, h⟩ := stepStoreU64 hmem (add2 32 32 8 (by decide)) h
  have ⟨hmem, h⟩ := stepStoreU64 hmem (add2 32 40 8 (by decide)) h
  have ⟨hmem, h⟩ := stepStoreU64 hmem (add2 32 48 8 (by decide)) h
  have ⟨hmem, h⟩ := stepStoreU64 hmem (add2 32 56 8 (by decide)) h
  have ⟨hmem, h⟩ := stepStoreU64 hmem (add2 32 64 8 (by decide)) h
  have ⟨hmem, h⟩ := stepStoreU64 hmem (add2 32 72 8 (by decide)) h
  obtain ⟨sH, hmem, h⟩ := after_sha hmem hTop h
  have ⟨_, h⟩ := peel_req h
  rcases (do_bind_ok_iff ..).mp h with ⟨_, sE, he, hr⟩
  rcases (pubkeyEq_ok_iff (buf + 112) (AccountView.keyPtr pda) _ sH sE).mp he with ⟨_, hsE⟩
  subst hsE
  have ⟨_, hs⟩ := (require_ok_iff _ RErr.recipientBad () sE s').mp hr
  cases hs
  exact hmem


private theorem u8_keeps_u8 (s : SvmState) (a b : UInt64) (v : UInt8) (hne : a.toNat ≠ b.toNat) :
    (s.writeU8 a v).readU8 b = s.readU8 b := by
  have hb : b ≠ a := by intro h; exact hne (by rw [h])
  exact readU8_writeU8_ne s a b v hb

private theorem u64_hi (s : SvmState) (a v c : UInt64)
    (ha : a.toNat + 8 ≤ c.toNat + 352) (hn : a.toNat + 8 ≤ 2 ^ 64)
    (hz : ∀ x, c.toNat + 352 ≤ x.toNat → x.toNat < c.toNat + 400 → s.mem x = 0) :
    ∀ x, c.toNat + 352 ≤ x.toNat → x.toNat < c.toNat + 400 → (s.writeU64 a v).mem x = 0 := by
  intro x hx1 hx2
  have h8 : (8 : UInt64).toNat = 8 := by decide
  rw [mem_writeU64_outside_span s a x v hn (by intro hin; unfold inSpan at hin; rw [h8] at hin; omega)]
  exact hz x hx1 hx2

private theorem ext_u8 {origin : UInt64 → UInt8} (s : SvmState) (c a : UInt64) (v : UInt8)
    (ha1 : c.toNat ≤ a.toNat) (ha2 : a.toNat + 1 ≤ c.toNat + 400)
    (hE : ∀ x, ¬ inSpan c 400 x → s.mem x = origin x) :
    ∀ x, ¬ inSpan c 400 x → (s.writeU8 a v).mem x = origin x := by
  intro x hx
  have h1 : (1 : UInt64).toNat = 1 := by decide
  have h400 : (400 : UInt64).toNat = 400 := by decide
  rw [mem_writeU8_outside s a x v (by
    intro hin; apply hx; unfold inSpan at hin ⊢; rw [h1] at hin; rw [h400]; omega)]
  exact hE x hx

private theorem ext_u32 {origin : UInt64 → UInt8} (s : SvmState) (c a : UInt64) (v : UInt32)
    (hn : a.toNat + 4 ≤ 2 ^ 64) (ha1 : c.toNat ≤ a.toNat) (ha2 : a.toNat + 4 ≤ c.toNat + 400)
    (hE : ∀ x, ¬ inSpan c 400 x → s.mem x = origin x) :
    ∀ x, ¬ inSpan c 400 x → (s.writeU32 a v).mem x = origin x := by
  intro x hx
  have h4 : (4 : UInt64).toNat = 4 := by decide
  have h400 : (400 : UInt64).toNat = 400 := by decide
  rw [mem_writeU32_outside s a x v hn (by
    intro hin; apply hx; unfold inSpan at hin ⊢; rw [h4] at hin; rw [h400]; omega)]
  exact hE x hx

private theorem ext_pk {origin : UInt64 → UInt8} (s : SvmState) (c a : UInt64) (k : Pubkey)
    (hn : a.toNat + 32 ≤ 2 ^ 64) (ha1 : c.toNat ≤ a.toNat) (ha2 : a.toNat + 32 ≤ c.toNat + 400)
    (hE : ∀ x, ¬ inSpan c 400 x → s.mem x = origin x) :
    ∀ x, ¬ inSpan c 400 x → (writePubkey s a k).mem x = origin x := by
  intro x hx
  have h32 : (32 : UInt64).toNat = 32 := by decide
  have h400 : (400 : UInt64).toNat = 400 := by decide
  rw [mem_writePubkey_outside_span s a x k hn (by
    intro hin; apply hx; unfold inSpan at hin ⊢; rw [h32] at hin; rw [h400]; omega)]
  exact hE x hx

private structure Pins (st : SvmState) (c : UInt64) (bump : UInt8) (kp kd km : Pubkey) : Prop where
  magic : st.readU32 (c + RewOff.magic) = MAGIC_REWARD
  pdaBump : st.readU8 (c + RewOff.pdaBump) = bump
  perc : readPubkey st (c + RewOff.percProg) = kp
  dex : readPubkey st (c + RewOff.dex) = kd
  mkt : readPubkey st (c + RewOff.market) = km
  hi : ∀ x, c.toNat + 352 ≤ x.toNat → x.toNat < c.toNat + 400 → st.mem x = 0


private theorem cAdd (c o : UInt64) (n : Nat) (hRoom : c.toNat + 400 < 2 ^ 64)
    (hn : o.toNat = n) (hle : n ≤ 400) : (c + o).toNat = c.toNat + n := by
  have ho : o.toNat ≤ 400 := by rw [hn]; exact hle
  rw [cOff c o hRoom ho, hn]

private theorem pins_transfer (st st' : SvmState) (c : UInt64) (bump : UInt8) (kp kd km : Pubkey)
    (hRoom : c.toNat + 400 < 2 ^ 64) (hp : Pins st c bump kp kd km)
    (hagree : ∀ x, x.toNat < c.toNat + 104 ∨ c.toNat + 352 ≤ x.toNat → st'.mem x = st.mem x) :
    Pins st' c bump kp kd km := by
  have n0 : (0 : UInt64).toNat = 0 := by decide
  have n1 : (1 : UInt64).toNat = 1 := by decide
  have n4 : (4 : UInt64).toNat = 4 := by decide
  have n8 : (8 : UInt64).toNat = 8 := by decide
  have n32 : (32 : UInt64).toNat = 32 := by decide
  have n40 : (40 : UInt64).toNat = 40 := by decide
  have n72 : (72 : UInt64).toNat = 72 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnw : (c + RewOff.magic).toNat + 4 ≤ 2 ^ 64 := by
      unfold RewOff.magic; rw [cAdd c 0 0 hRoom n0 (by decide)]; omega
    have heq := readU32_eq_of_memEqRange (s1 := st') (s2 := st) hnw (by
      intro x hx
      have hx' : x.toNat < c.toNat + 104 := by
        unfold RewOff.magic inSpan at hx
        rw [cAdd c 0 0 hRoom n0 (by decide), n4] at hx
        omega
      exact hagree x (Or.inl hx'))
    rw [heq]; exact hp.magic
  · have heq := readU8_eq_of_memEqRange (s1 := st') (s2 := st) (a := c + RewOff.pdaBump) (by
      intro x hx
      have hx' : x.toNat < c.toNat + 104 := by
        have hb : c + RewOff.pdaBump = c + 4 := by unfold RewOff.pdaBump; rfl
        rw [hb] at hx
        unfold inSpan at hx
        rw [cAdd c 4 4 hRoom n4 (by decide), n1] at hx
        omega
      exact hagree x (Or.inl hx'))
    rw [heq]; exact hp.pdaBump
  · have hnw : (c + RewOff.percProg).toNat + 32 ≤ 2 ^ 64 := by
      unfold RewOff.percProg; rw [cAdd c 8 8 hRoom n8 (by decide)]; omega
    have heq := readPubkey_eq_of_memEqRange (s1 := st') (s2 := st) hnw (by
      intro x hx
      have hx' : x.toNat < c.toNat + 104 := by
        have hb : c + RewOff.percProg = c + 8 := by unfold RewOff.percProg; rfl
        rw [hb] at hx
        unfold inSpan at hx
        rw [cAdd c 8 8 hRoom n8 (by decide), n32] at hx
        omega
      exact hagree x (Or.inl hx'))
    rw [heq]; exact hp.perc
  · have hnw : (c + RewOff.dex).toNat + 32 ≤ 2 ^ 64 := by
      unfold RewOff.dex; rw [cAdd c 40 40 hRoom n40 (by decide)]; omega
    have heq := readPubkey_eq_of_memEqRange (s1 := st') (s2 := st) hnw (by
      intro x hx
      have hx' : x.toNat < c.toNat + 104 := by
        have hb : c + RewOff.dex = c + 40 := by unfold RewOff.dex; rfl
        rw [hb] at hx
        unfold inSpan at hx
        rw [cAdd c 40 40 hRoom n40 (by decide), n32] at hx
        omega
      exact hagree x (Or.inl hx'))
    rw [heq]; exact hp.dex
  · have hnw : (c + RewOff.market).toNat + 32 ≤ 2 ^ 64 := by
      unfold RewOff.market; rw [cAdd c 72 72 hRoom n72 (by decide)]; omega
    have heq := readPubkey_eq_of_memEqRange (s1 := st') (s2 := st) hnw (by
      intro x hx
      have hx' : x.toNat < c.toNat + 104 := by
        have hb : c + RewOff.market = c + 72 := by unfold RewOff.market; rfl
        rw [hb] at hx
        unfold inSpan at hx
        rw [cAdd c 72 72 hRoom n72 (by decide), n32] at hx
        omega
      exact hagree x (Or.inl hx'))
    rw [heq]; exact hp.mkt
  · intro x hx1 hx2
    rw [hagree x (Or.inr hx1)]
    exact hp.hi x hx1 hx2

private theorem stepJunk {origin : UInt64 → UInt8} {f : Unit → SolanaM Unit} {s s' : SvmState}
    {o : UInt64} {v : UInt8} (c : UInt64) (bump : UInt8)
    (hRoom : c.toNat + 400 < 2 ^ 64) (ho : 5 ≤ o.toNat ∧ o.toNat ≤ 7)
    (hM : s.readU32 (c + RewOff.magic) = MAGIC_REWARD)
    (hB : s.readU8 (c + RewOff.pdaBump) = bump)
    (hH : ∀ x, c.toNat + 352 ≤ x.toNat → x.toNat < c.toNat + 400 → s.mem x = 0)
    (hE : ∀ x, ¬ inSpan c 400 x → s.mem x = origin x)
    (h : (storeU8 c o v >>= f) s = .ok () s') :
    ∃ s1, s1.readU32 (c + RewOff.magic) = MAGIC_REWARD ∧
      s1.readU8 (c + RewOff.pdaBump) = bump ∧
      (∀ x, c.toNat + 352 ≤ x.toNat → x.toNat < c.toNat + 400 → s1.mem x = 0) ∧
      (∀ x, ¬ inSpan c 400 x → s1.mem x = origin x) ∧ f () s1 = .ok () s' := by
  have n0 : (0 : UInt64).toNat = 0 := by decide
  have n1 : (1 : UInt64).toNat = 1 := by decide
  have n4 : (4 : UInt64).toNat = 4 := by decide
  have h := peel_storeU8 h
  refine ⟨s.writeU8 (c + o) v, ?_, ?_, ?_, ?_, h⟩
  · have ho1 : o.toNat + (1 : UInt64).toNat ≤ 400 := by rw [n1]; omega
    have ho2 : (0 : UInt64).toNat + (4 : UInt64).toNat ≤ 400 := by rw [n0, n4]; decide
    have hd : o.toNat + (1 : UInt64).toNat ≤ (0 : UInt64).toNat ∨
        (0 : UInt64).toNat + (4 : UInt64).toNat ≤ o.toNat := by
      rw [n0, n1, n4]; exact Or.inr (by omega)
    rw [u8_keeps_u32 s (c + o) (c + RewOff.magic) v
      (by unfold RewOff.magic; rw [cAdd c 0 0 hRoom n0 (by decide)]; omega)
      (by unfold RewOff.magic; exact offDisj c o 1 0 4 hRoom ho1 ho2 hd)]
    exact hM
  · have hkeep := u8_keeps_u8 s (c + o) (c + RewOff.pdaBump) v (by
      unfold RewOff.pdaBump
      rw [cAdd c o o.toNat hRoom rfl (by omega), cAdd c 4 4 hRoom n4 (by decide)]
      omega)
    unfold RewOff.pdaBump at hkeep ⊢
    rw [hkeep]
    exact hB
  · exact u8_hi s (c + o) c v (by
      rw [cAdd c o o.toNat hRoom rfl (by omega)]; omega) hH
  · exact ext_u8 s c (c + o) v
      (by rw [cAdd c o o.toNat hRoom rfl (by omega)]; omega)
      (by rw [cAdd c o o.toNat hRoom rfl (by omega)]; omega) hE

private theorem stepPk {origin : UInt64 → UInt8} {f : Unit → SolanaM Unit} {s s' : SvmState}
    {o src : UInt64} (c : UInt64) (bump : UInt8)
    (hRoom : c.toNat + 400 < 2 ^ 64)
    (hoLo : 8 ≤ o.toNat) (hoHi : o.toNat + 32 ≤ 104)
    (hM : s.readU32 (c + RewOff.magic) = MAGIC_REWARD)
    (hB : s.readU8 (c + RewOff.pdaBump) = bump)
    (hH : ∀ x, c.toNat + 352 ≤ x.toNat → x.toNat < c.toNat + 400 → s.mem x = 0)
    (hE : ∀ x, ¬ inSpan c 400 x → s.mem x = origin x)
    (hDisj : spansDisjoint c 400 src 32) (hSrc : src.toNat + 32 ≤ 2 ^ 64)
    (h : (pubkeyCopy (c + o) src >>= f) s = .ok () s') :
    ∃ s1, s1.readU32 (c + RewOff.magic) = MAGIC_REWARD ∧
      s1.readU8 (c + RewOff.pdaBump) = bump ∧
      readPubkey s1 (c + o) = readPubkey s src ∧
      (∀ r kOld, r.toNat + 32 ≤ o.toNat → readPubkey s (c + r) = kOld →
        readPubkey s1 (c + r) = kOld) ∧
      (∀ x, c.toNat + 352 ≤ x.toNat → x.toNat < c.toNat + 400 → s1.mem x = 0) ∧
      (∀ x, ¬ inSpan c 400 x → s1.mem x = origin x) ∧ f () s1 = .ok () s' := by
  have n0 : (0 : UInt64).toNat = 0 := by decide
  have n1 : (1 : UInt64).toNat = 1 := by decide
  have n4 : (4 : UInt64).toNat = 4 := by decide
  have n32 : (32 : UInt64).toNat = 32 := by decide
  have hnw : (c + o).toNat + 32 ≤ 2 ^ 64 := by
    rw [cAdd c o o.toNat hRoom rfl (by omega)]; omega
  have hoW : o.toNat + (32 : UInt64).toNat ≤ 400 := by rw [n32]; omega
  have h := peel_copy (offKey c o src 32 hRoom hoW hDisj) hnw hSrc h
  refine ⟨writePubkey s (c + o) (readPubkey s src), ?_, ?_, ?_, ?_, ?_, ?_, h⟩
  · have ho2 : (0 : UInt64).toNat + (4 : UInt64).toNat ≤ 400 := by rw [n0, n4]; decide
    have hd : o.toNat + (32 : UInt64).toNat ≤ (0 : UInt64).toNat ∨
        (0 : UInt64).toNat + (4 : UInt64).toNat ≤ o.toNat := by
      rw [n0, n4, n32]; exact Or.inr (by omega)
    rw [pk_keeps_u32 s (c + o) (c + RewOff.magic) (readPubkey s src) hnw
      (by unfold RewOff.magic; rw [cAdd c 0 0 hRoom n0 (by decide)]; omega)
      (by unfold RewOff.magic; exact offDisj c o 32 0 4 hRoom hoW ho2 hd)]
    exact hM
  · have ho2 : (4 : UInt64).toNat + (1 : UInt64).toNat ≤ 400 := by rw [n4, n1]; decide
    have hd : o.toNat + (32 : UInt64).toNat ≤ (4 : UInt64).toNat ∨
        (4 : UInt64).toNat + (1 : UInt64).toNat ≤ o.toNat := by
      rw [n1, n4, n32]; exact Or.inr (by omega)
    rw [pk_keeps_u8 s (c + o) (c + RewOff.pdaBump) (readPubkey s src) hnw
      (by unfold RewOff.pdaBump; exact offDisj c o 32 4 1 hRoom hoW ho2 hd)]
    exact hB
  · rw [readPubkey_writePubkey_same s (c + o) (readPubkey s src) hnw]
  · intro r kOld hr hOld
    have how : r.toNat + (32 : UInt64).toNat ≤ 400 := by rw [n32]; omega
    have ho2 : o.toNat + (32 : UInt64).toNat ≤ 400 := hoW
    have hd : o.toNat + (32 : UInt64).toNat ≤ r.toNat ∨
        r.toNat + (32 : UInt64).toNat ≤ o.toNat := by
      rw [n32]; exact Or.inr (by omega)
    rw [pk_keeps_pk s (c + o) (c + r) (readPubkey s src) hnw
      (by rw [cAdd c r r.toNat hRoom rfl (by omega)]; omega)
      (offDisj c o 32 r 32 hRoom ho2 how hd), hOld]
  · exact pk_hi s (c + o) (readPubkey s src) c
      (by rw [cAdd c o o.toNat hRoom rfl (by omega)]; omega) hnw hH
  · exact ext_pk s c (c + o) (readPubkey s src) hnw
      (by rw [cAdd c o o.toNat hRoom rfl (by omega)]; omega)
      (by rw [cAdd c o o.toNat hRoom rfl (by omega)]; omega) hE

private theorem stamp_header {origin : UInt64 → UInt8} {f : Unit → SolanaM Unit}
    {sZ s' : SvmState} (c pSrc dSrc mSrc : UInt64)
    (bump burnMode quoteDec targetDec : UInt8) (kp kd km : Pubkey)
    (hRoom : c.toNat + 400 < 2 ^ 64)
    (hH : ∀ x, c.toNat + 352 ≤ x.toNat → x.toNat < c.toNat + 400 → sZ.mem x = 0)
    (hE : ∀ x, ¬ inSpan c 400 x → sZ.mem x = origin x)
    (hKp : readPubkey sZ pSrc = kp) (hKd : readPubkey sZ dSrc = kd) (hKm : readPubkey sZ mSrc = km)
    (hDp : spansDisjoint c 400 pSrc 32) (hDd : spansDisjoint c 400 dSrc 32)
    (hDm : spansDisjoint c 400 mSrc 32)
    (hPp : pSrc.toNat + 32 ≤ 2 ^ 64) (hPd : dSrc.toNat + 32 ≤ 2 ^ 64)
    (hPm : mSrc.toNat + 32 ≤ 2 ^ 64)
    (h : (storeU32 c RewOff.magic MAGIC_REWARD >>= fun _ =>
          storeU8 c RewOff.pdaBump bump >>= fun _ =>
          storeU8 c RewOff.burnMode burnMode >>= fun _ =>
          storeU8 c RewOff.quoteDecimals quoteDec >>= fun _ =>
          storeU8 c RewOff.targetDecimals targetDec >>= fun _ =>
          pubkeyCopy (c + RewOff.percProg) pSrc >>= fun _ =>
          pubkeyCopy (c + RewOff.dex) dSrc >>= fun _ =>
          pubkeyCopy (c + RewOff.market) mSrc >>= f) sZ = .ok () s') :
    ∃ sK, Pins sK c bump kp kd km ∧ f () sK = .ok () s' := by
  have n0 : (0 : UInt64).toNat = 0 := by decide
  have n4 : (4 : UInt64).toNat = 4 := by decide
  have h := peel_storeU32 h
  have hM : (sZ.writeU32 (c + RewOff.magic) MAGIC_REWARD).readU32 (c + RewOff.magic) = MAGIC_REWARD :=
    readU32_writeU32_same _ _ _
  have hnwM : (c + RewOff.magic).toNat + 4 ≤ 2 ^ 64 := by
    unfold RewOff.magic; rw [cAdd c 0 0 hRoom n0 (by decide)]; omega
  have hH1 := u32_hi sZ (c + RewOff.magic) MAGIC_REWARD c
    (by unfold RewOff.magic; rw [cAdd c 0 0 hRoom n0 (by decide)]; omega) hnwM hH
  have hE1 := ext_u32 sZ c (c + RewOff.magic) MAGIC_REWARD hnwM
    (by unfold RewOff.magic; rw [cAdd c 0 0 hRoom n0 (by decide)]; omega)
    (by unfold RewOff.magic; rw [cAdd c 0 0 hRoom n0 (by decide)]; omega) hE
  have h := peel_storeU8 h
  let s1 := sZ.writeU32 (c + RewOff.magic) MAGIC_REWARD
  have hM1 : (s1.writeU8 (c + RewOff.pdaBump) bump).readU32 (c + RewOff.magic) = MAGIC_REWARD := by
    unfold RewOff.magic RewOff.pdaBump
    rw [u8_keeps_u32 s1 (c + 4) (c + 0) bump
      (by rw [cAdd c 0 0 hRoom n0 (by decide)]; omega)
      (offDisj c 4 1 0 4 hRoom (by decide) (by decide) (Or.inr (by decide)))]
    exact hM
  have hB1 : (s1.writeU8 (c + RewOff.pdaBump) bump).readU8 (c + RewOff.pdaBump) = bump :=
    readU8_writeU8_same _ _ _
  have hH2 := u8_hi s1 (c + RewOff.pdaBump) c bump
    (by unfold RewOff.pdaBump; rw [cAdd c 4 4 hRoom n4 (by decide)]; omega) hH1
  have hE2 := ext_u8 s1 c (c + RewOff.pdaBump) bump
    (by unfold RewOff.pdaBump; rw [cAdd c 4 4 hRoom n4 (by decide)]; omega)
    (by unfold RewOff.pdaBump; rw [cAdd c 4 4 hRoom n4 (by decide)]; omega) hE1
  have ⟨s3, hM3, hB3, hH3, hE3, h⟩ := stepJunk c bump hRoom
    (by unfold RewOff.burnMode; decide) hM1 hB1 hH2 hE2 h
  have ⟨s4, hM4, hB4, hH4, hE4, h⟩ := stepJunk c bump hRoom
    (by unfold RewOff.quoteDecimals; decide) hM3 hB3 hH3 hE3 h
  have ⟨s5, hM5, hB5, hH5, hE5, h⟩ := stepJunk c bump hRoom
    (by unfold RewOff.targetDecimals; decide) hM4 hB4 hH4 hE4 h
  have hPk : readPubkey s5 pSrc = kp := by
    rw [← hKp]; apply readPubkey_eq_of_memEqRange hPp
    intro x hx
    have hnot := not_inSpan_of_spansDisjoint hDp hx
    exact (hE5 x hnot).trans (hE x hnot).symm
  have ⟨s6, hM6, hB6, hPerc, _, hH6, hE6, h⟩ := stepPk c bump hRoom
    (by unfold RewOff.percProg; decide) (by unfold RewOff.percProg; decide)
    hM5 hB5 hH5 hE5 hDp hPp h
  have hPerc : readPubkey s6 (c + RewOff.percProg) = kp := by
    unfold RewOff.percProg at hPerc ⊢; rw [hPerc, hPk]
  have hDk : readPubkey s6 dSrc = kd := by
    rw [← hKd]; apply readPubkey_eq_of_memEqRange hPd
    intro x hx
    have hnot := not_inSpan_of_spansDisjoint hDd hx
    exact (hE6 x hnot).trans (hE x hnot).symm
  have ⟨s7, hM7, hB7, hDex, hPres7, hH7, hE7, h⟩ := stepPk c bump hRoom
    (by unfold RewOff.dex; decide) (by unfold RewOff.dex; decide)
    hM6 hB6 hH6 hE6 hDd hPd h
  have hDex : readPubkey s7 (c + RewOff.dex) = kd := by
    unfold RewOff.dex at hDex ⊢; rw [hDex, hDk]
  have hPerc7 : readPubkey s7 (c + RewOff.percProg) = kp :=
    hPres7 RewOff.percProg kp (by unfold RewOff.percProg RewOff.dex; decide) hPerc
  have hMk : readPubkey s7 mSrc = km := by
    rw [← hKm]; apply readPubkey_eq_of_memEqRange hPm
    intro x hx
    have hnot := not_inSpan_of_spansDisjoint hDm hx
    exact (hE7 x hnot).trans (hE x hnot).symm
  have ⟨s8, hM8, hB8, hMkt, hPres8, hH8, _, h⟩ := stepPk c bump hRoom
    (by unfold RewOff.market; decide) (by unfold RewOff.market; decide)
    hM7 hB7 hH7 hE7 hDm hPm h
  have hMkt : readPubkey s8 (c + RewOff.market) = km := by
    unfold RewOff.market at hMkt ⊢; rw [hMkt, hMk]
  have hPerc8 : readPubkey s8 (c + RewOff.percProg) = kp :=
    hPres8 RewOff.percProg kp (by unfold RewOff.percProg RewOff.market; decide) hPerc7
  have hDex8 : readPubkey s8 (c + RewOff.dex) = kd :=
    hPres8 RewOff.dex kd (by unfold RewOff.dex RewOff.market; decide) hDex
  exact ⟨s8, ⟨hM8, hB8, hPerc8, hDex8, hMkt, hH8⟩, h⟩

private theorem pins_u64 (st : SvmState) (c a v : UInt64) (bump : UInt8) (kp kd km : Pubkey)
    (hRoom : c.toNat + 400 < 2 ^ 64)
    (ha1 : c.toNat + 104 ≤ a.toNat) (ha2 : a.toNat + 8 ≤ c.toNat + 352)
    (hp : Pins st c bump kp kd km) : Pins (st.writeU64 a v) c bump kp kd km := by
  apply pins_transfer st (st.writeU64 a v) c bump kp kd km hRoom hp
  intro x hx
  have h8 : (8 : UInt64).toNat = 8 := by decide
  rw [mem_writeU64_outside_span st a x v (by omega) (by
    intro hin; unfold inSpan at hin; rw [h8] at hin
    rcases hx with hlo | hhi <;> omega)]

private theorem pins_zero (st : SvmState) (c o : UInt64) (bump : UInt8) (kp kd km : Pubkey)
    (hRoom : c.toNat + 400 < 2 ^ 64) (ho1 : 352 ≤ o.toNat) (ho2 : o.toNat + 8 ≤ 400)
    (hp : Pins st c bump kp kd km) : st.readU64 (c + o) = 0 := by
  have hc := cOff c o hRoom (by omega)
  apply readU64_of_mem_zero st (c + o) (by rw [hc]; omega)
  intro x hx1 hx2
  exact hp.hi x (by rw [hc] at hx1; omega) (by rw [hc] at hx2; omega)

private theorem copy_keeps {f : Unit → SolanaM Unit} {st s' : SvmState}
    (c dst src : UInt64) (bump : UInt8) (kp kd km : Pubkey)
    (hRoom : c.toNat + 400 < 2 ^ 64)
    (ha1 : c.toNat + 104 ≤ dst.toNat) (ha2 : dst.toNat + 32 ≤ c.toNat + 352)
    (hp : Pins st c bump kp kd km)
    (h : (pubkeyCopy dst src >>= f) st = .ok () s') :
    ∃ st1, Pins st1 c bump kp kd km ∧ f () st1 = .ok () s' := by
  rcases (do_bind_ok_iff (pubkeyCopy dst src) f () st s').mp h with ⟨⟨⟩, st1, hc, hk⟩
  have ⟨_, hout⟩ := pubkeyCopy_preserves_outside dst src st st1 (by omega) hc
  refine ⟨st1, ?_, hk⟩
  apply pins_transfer st st1 c bump kp kd km hRoom hp
  intro x hx
  apply hout
  rcases hx with hlo | hhi
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem u64_keeps {f : Unit → SolanaM Unit} {st s' : SvmState}
    (c o v : UInt64) (bump : UInt8) (kp kd km : Pubkey)
    (hRoom : c.toNat + 400 < 2 ^ 64)
    (ha1 : c.toNat + 104 ≤ (c + o).toNat) (ha2 : (c + o).toNat + 8 ≤ c.toNat + 352)
    (hp : Pins st c bump kp kd km)
    (h : (storeU64 c o v >>= f) st = .ok () s') :
    ∃ st1, Pins st1 c bump kp kd km ∧ f () st1 = .ok () s' := by
  have h := peel_storeU64 h
  exact ⟨st.writeU64 (c + o) v, pins_u64 st c (c + o) v bump kp kd km hRoom ha1 ha2 hp, h⟩

private theorem authority_slots_disjoint :
    spansDisjoint RewOff.percProg 32 RewOff.pendingClaims 8 ∧
    spansDisjoint RewOff.dex 32 RewOff.pendingClaims 8 ∧
    spansDisjoint RewOff.market 32 RewOff.pendingClaims 8 ∧
    spansDisjoint RewOff.percProg 32 RewOff.activeQuote 8 ∧
    spansDisjoint RewOff.dex 32 RewOff.rolloverQuote 8 ∧
    spansDisjoint RewOff.market 32 RewOff.totalQuoteSpent 8 ∧
    spansDisjoint RewOff.market 32 RewOff.totalTargetBurned 8 ∧
    spansDisjoint RewOff.percProg 32 RewOff.activeEpochId 8 := by
  unfold spansDisjoint RewOff.percProg RewOff.dex RewOff.market RewOff.pendingClaims
    RewOff.activeQuote RewOff.rolloverQuote RewOff.totalQuoteSpent RewOff.totalTargetBurned
    RewOff.activeEpochId
  decide

/-- Deposit (`handleSubmitBid`) and claim (`handleClaimQuote`) require the bidder signature
    and the pinned reward config. Dispatch accepts only opcodes 0–4, so a withdraw cannot
    succeed. `epochQuotePaidNat + epochRolloverNat = Q`, every finite bid list is solvent,
    and the authority pubkey slots are disjoint from the mutable quote buckets. -/
theorem rewardModule_deposit_claim_conserved
    (input : Ptr) (s sBid sClaim sDisp : SvmState) :
    (handleSubmitBid input s = .ok () sBid →
      ∃ bidder cfg epochAcc bidReceipt,
        AccountView.nextCursor cfg s = .ok epochAcc s ∧
        AccountView.nextCursor epochAcc s = .ok bidReceipt s ∧
        AccountView.nextCursor bidReceipt s = .ok bidder s ∧
        s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
        s.readU32 (AccountView.dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧
        0 < s.readU64 (AccountView.dataPtr cfg + RewOff.activeQuote) ∧
        s.readU8 (AccountView.dataPtr epochAcc + EpochOff.settled) = 0 ∧
        readPubkey s (AccountView.keyPtr epochAcc) =
          readPubkey s (AccountView.dataPtr cfg + RewOff.activeEpochAcc)) ∧
    (handleClaimQuote input s = .ok () sClaim →
      ∃ bidder cfg epochAcc bidReceipt quoteVault,
        s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
        s.readU8 (AccountView.dataPtr epochAcc + EpochOff.settled) = 1 ∧
        s.readU32 (AccountView.dataPtr bidReceipt + BidOff.magic) = MAGIC_BID ∧
        readPubkey s (AccountView.dataPtr bidReceipt + BidOff.bidder) =
          readPubkey s (AccountView.keyPtr bidder) ∧
        readPubkey s (AccountView.keyPtr quoteVault) =
          readPubkey s (AccountView.dataPtr cfg + RewOff.quoteVault) ∧
        s.readU32 (AccountView.dataPtr cfg + RewOff.magic) = MAGIC_REWARD) ∧
    (dispatch input s = .ok () sDisp →
      ∃ ix : LeanSVM.ByteSlice, s.readU8 ix.ptr = 0 ∨ s.readU8 ix.ptr = 1 ∨ s.readU8 ix.ptr = 2 ∨
            s.readU8 ix.ptr = 3 ∨ s.readU8 ix.ptr = 4) ∧
    (∀ Q B Bv, epochQuotePaidNat Q B Bv ≤ Q ∧
      epochQuotePaidNat Q B Bv + epochRolloverNat Q B Bv = Q) ∧
    (∀ Q Bv (bids : List Nat),
      (bids.map (fun b => batchPayoutNat Q b bids.sum Bv)).sum ≤
        epochQuotePaidNat Q bids.sum Bv ∧
      epochQuotePaidNat Q bids.sum Bv ≤ Q) ∧
    (spansDisjoint RewOff.percProg 32 RewOff.pendingClaims 8 ∧
     spansDisjoint RewOff.dex 32 RewOff.pendingClaims 8 ∧
     spansDisjoint RewOff.market 32 RewOff.pendingClaims 8 ∧
     spansDisjoint RewOff.percProg 32 RewOff.activeQuote 8 ∧
     spansDisjoint RewOff.dex 32 RewOff.rolloverQuote 8 ∧
     spansDisjoint RewOff.market 32 RewOff.totalQuoteSpent 8 ∧
     spansDisjoint RewOff.market 32 RewOff.totalTargetBurned 8 ∧
     spansDisjoint RewOff.percProg 32 RewOff.activeEpochId 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, authority_slots_disjoint⟩
  · intro h
    unfold handleSubmitBid at h
    obtain ⟨_, cfg, _, progId, _, h⟩ := peel_parseIx h
    have ⟨_, h⟩ := peel_req h
    obtain ⟨epochAcc, hEpC, h⟩ := peel_cursor h
    obtain ⟨bidReceipt, hRecC, h⟩ := peel_cursor h
    obtain ⟨bidder, hBidC, h⟩ := peel_cursor h
    obtain ⟨_, _, h⟩ := peel_cursor h
    obtain ⟨_, _, h⟩ := peel_cursor h
    obtain ⟨_, _, h⟩ := peel_cursor h
    obtain ⟨_, _, h⟩ := peel_cursor h
    replace h := peel_nonDup h; replace h := peel_nonDup h; replace h := peel_nonDup h
    replace h := peel_nonDup h; replace h := peel_nonDup h; replace h := peel_nonDup h
    replace h := peel_nonDup h; replace h := peel_nonDup h
    have ⟨hSig, h⟩ := peel_signer h
    replace h := peel_writable h
    replace h := peel_writable h
    have ⟨_, _, hMag, h⟩ := peel_cfg h
    replace h := peel_ep h
    replace h := peel_load64 h
    have ⟨hOpen, h⟩ := peel_req h
    have ⟨hPin, h⟩ := peel_keyEq h
    replace h := peel_load8 h
    have ⟨hSet, _⟩ := peel_req h
    exact ⟨bidder, cfg, epochAcc, bidReceipt, hEpC, hRecC, hBidC, hSig, hMag, of_decide_eq_true hOpen, beq_iff_eq.mp hSet, hPin⟩
  · intro h
    unfold handleClaimQuote at h
    obtain ⟨_, cfg, _, progId, _, h⟩ := peel_parseIx h
    have ⟨_, h⟩ := peel_req h
    obtain ⟨epochAcc, _, h⟩ := peel_cursor h
    obtain ⟨bidReceipt, _, h⟩ := peel_cursor h
    obtain ⟨bidder, _, h⟩ := peel_cursor h
    obtain ⟨_, _, h⟩ := peel_cursor h
    obtain ⟨quoteVault, _, h⟩ := peel_cursor h
    obtain ⟨_, _, h⟩ := peel_cursor h
    obtain ⟨_, _, h⟩ := peel_cursor h
    obtain ⟨_, _, h⟩ := peel_cursor h
    replace h := peel_nonDup h; replace h := peel_nonDup h; replace h := peel_nonDup h
    replace h := peel_nonDup h; replace h := peel_nonDup h; replace h := peel_nonDup h
    replace h := peel_nonDup h; replace h := peel_nonDup h; replace h := peel_nonDup h
    have ⟨hSig, h⟩ := peel_signer h
    replace h := peel_writable h; replace h := peel_writable h
    replace h := peel_writable h; replace h := peel_writable h
    replace h := peel_keyNe h
    have ⟨_, _, hMag, h⟩ := peel_cfg h
    replace h := peel_ep h
    replace h := peel_load8 h
    have ⟨hSet, h⟩ := peel_req h
    have ⟨_, h⟩ := peel_keyEq h
    replace h := peel_dataLen h
    have ⟨_, h⟩ := peel_req h
    replace h := peel_load32 h
    have ⟨hBid, h⟩ := peel_req h
    have ⟨_, h⟩ := peel_keyEq h
    have ⟨_, h⟩ := peel_keyEq h
    have ⟨hWho, h⟩ := peel_keyEq h
    replace h := peel_load64 h
    replace h := peel_load64 h
    have ⟨_, h⟩ := peel_req h
    have ⟨hVault, _⟩ := peel_keyEq h
    exact ⟨bidder, cfg, epochAcc, bidReceipt, quoteVault, hSig, beq_iff_eq.mp hSet,
      beq_iff_eq.mp hBid, hWho, hVault, hMag⟩
  · intro h
    unfold dispatch at h
    obtain ⟨_, _, ix, _, _, h⟩ := peel_parseIx h
    have ⟨_, h⟩ := peel_req h
    replace h := peel_load8 h
    have hop : s.readU8 (ix.ptr + 0) = s.readU8 ix.ptr := by
      have : ix.ptr + 0 = ix.ptr := by
        apply UInt64.toBitVec_inj.mp; exact BitVec.add_zero _
      rw [this]
    rw [hop] at h
    rcases (do_ite_ok_iff _ _ _ _ _ _).mp h with ⟨he, _⟩ | ⟨_, h⟩
    · exact ⟨ix, Or.inl (beq_iff_eq.mp he)⟩
    rcases (do_ite_ok_iff _ _ _ _ _ _).mp h with ⟨he, _⟩ | ⟨_, h⟩
    · exact ⟨ix, Or.inr (Or.inl (beq_iff_eq.mp he))⟩
    rcases (do_ite_ok_iff _ _ _ _ _ _).mp h with ⟨he, _⟩ | ⟨_, h⟩
    · exact ⟨ix, Or.inr (Or.inr (Or.inl (beq_iff_eq.mp he)))⟩
    rcases (do_ite_ok_iff _ _ _ _ _ _).mp h with ⟨he, _⟩ | ⟨_, h⟩
    · exact ⟨ix, Or.inr (Or.inr (Or.inr (Or.inl (beq_iff_eq.mp he))))⟩
    rcases (do_ite_ok_iff _ _ _ _ _ _).mp h with ⟨he, _⟩ | ⟨_, h⟩
    · exact ⟨ix, Or.inr (Or.inr (Or.inr (Or.inr (beq_iff_eq.mp he))))⟩
    · exact (do_fail_ok_iff PErr.invalidInstruction () s sDisp).mp h |>.elim
  · intro Q B Bv; exact epochQuotePaid_le_pot Q B Bv
  · intro Q Bv bids; simpa using batch_solvency_all_bidders_claimable Q Bv bids


private theorem copyAt {f : Unit → SolanaM Unit} {st s' : SvmState}
    (c o src : UInt64) (n : Nat) (bump : UInt8) (kp kd km : Pubkey)
    (hRoom : c.toNat + 400 < 2 ^ 64) (hn : o.toNat = n) (hlo : 104 ≤ n) (hhi : n + 32 ≤ 352)
    (hp : Pins st c bump kp kd km) (h : (pubkeyCopy (c + o) src >>= f) st = .ok () s') :
    ∃ st1, Pins st1 c bump kp kd km ∧ f () st1 = .ok () s' := by
  have hc := cAdd c o n hRoom hn (by omega)
  exact copy_keeps c (c + o) src bump kp kd km hRoom (by rw [hc]; omega) (by rw [hc]; omega) hp h

private theorem finish3 (c : UInt64) (bump : UInt8) (kp kd km : Pubkey)
    (epochSlots minBatchQuote initReserveRateE6 : UInt64) (st s' : SvmState)
    (hRoom : c.toNat + 400 < 2 ^ 64) (hp : Pins st c bump kp kd km)
    (h : (storeU64 c RewOff.epochSlots epochSlots >>= fun _ =>
          storeU64 c RewOff.minBatchQuote minBatchQuote >>= fun _ =>
          storeU64 c RewOff.reserveRateE6 initReserveRateE6) st = .ok () s') :
    Pins s' c bump kp kd km := by
  have n328 : RewOff.epochSlots.toNat = 328 := by unfold RewOff.epochSlots; decide
  have n336 : RewOff.minBatchQuote.toNat = 336 := by unfold RewOff.minBatchQuote; decide
  have n344 : RewOff.reserveRateE6.toNat = 344 := by unfold RewOff.reserveRateE6; decide
  have ⟨st, hp, h⟩ := u64_keeps c RewOff.epochSlots epochSlots bump kp kd km hRoom
    (by rw [cAdd c RewOff.epochSlots 328 hRoom n328 (by decide)]; omega)
    (by rw [cAdd c RewOff.epochSlots 328 hRoom n328 (by decide)]; omega) hp h
  have ⟨st, hp, h⟩ := u64_keeps c RewOff.minBatchQuote minBatchQuote bump kp kd km hRoom
    (by rw [cAdd c RewOff.minBatchQuote 336 hRoom n336 (by decide)]; omega)
    (by rw [cAdd c RewOff.minBatchQuote 336 hRoom n336 (by decide)]; omega) hp h
  have hs := (storeU64_ok_iff c RewOff.reserveRateE6 initReserveRateE6 () st s').mp h
  rw [hs]
  exact pins_u64 st c (c + RewOff.reserveRateE6) initReserveRateE6 bump kp kd km hRoom
    (by rw [cAdd c RewOff.reserveRateE6 344 hRoom n344 (by decide)]; omega)
    (by rw [cAdd c RewOff.reserveRateE6 344 hRoom n344 (by decide)]; omega) hp

private theorem stamp_tail (c : UInt64) (bump burnMode : UInt8) (kp kd km : Pubkey)
    (quoteMint quoteVault targetEscrow effTargetMint effTargetTokProg targetTokProg rewAuthPda : AccountView)
    (epochSlots minBatchQuote initReserveRateE6 n : UInt64) (st s' : SvmState)
    (hRoom : c.toNat + 400 < 2 ^ 64) (hp : Pins st c bump kp kd km)
    (h : (do
        pubkeyCopy (c + RewOff.quoteMint) (AccountView.keyPtr quoteMint)
        pubkeyCopy (c + RewOff.quoteVault) (AccountView.keyPtr quoteVault)
        pubkeyCopy (c + RewOff.targetMint) (AccountView.keyPtr effTargetMint)
        pubkeyCopy (c + RewOff.targetEscrow) (AccountView.keyPtr targetEscrow)
        pubkeyCopy (c + RewOff.targetTokProg) (AccountView.keyPtr effTargetTokProg)
        if burnMode == 1 then
          SolanaM.require (n >= 13) Err.notEnoughAccountKeys
          let burnSinkTok ← AccountView.nextCursor targetTokProg
          RewardModule.requireNonDup burnSinkTok
          checkInitializedTokAcc burnSinkTok effTargetTokProg effTargetMint rewAuthPda
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok)
            (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok)
            (AccountView.keyPtr quoteVault))) PErr.aliasedAccounts
          pubkeyCopy (c + RewOff.burnSinkTok) (AccountView.keyPtr burnSinkTok)
        storeU64 c RewOff.epochSlots epochSlots
        storeU64 c RewOff.minBatchQuote minBatchQuote
        storeU64 c RewOff.reserveRateE6 initReserveRateE6) st = .ok () s') :
    Pins s' c bump kp kd km := by
  have n104 : RewOff.quoteMint.toNat = 104 := by unfold RewOff.quoteMint; decide
  have n136 : RewOff.quoteVault.toNat = 136 := by unfold RewOff.quoteVault; decide
  have n168 : RewOff.targetMint.toNat = 168 := by unfold RewOff.targetMint; decide
  have n200 : RewOff.targetEscrow.toNat = 200 := by unfold RewOff.targetEscrow; decide
  have n232 : RewOff.targetTokProg.toNat = 232 := by unfold RewOff.targetTokProg; decide
  have n264 : RewOff.burnSinkTok.toNat = 264 := by unfold RewOff.burnSinkTok; decide
  have ⟨st, hp, h⟩ := copyAt c RewOff.quoteMint (AccountView.keyPtr quoteMint) 104 bump kp kd km
    hRoom n104 (by decide) (by decide) hp h
  have ⟨st, hp, h⟩ := copyAt c RewOff.quoteVault (AccountView.keyPtr quoteVault) 136 bump kp kd km
    hRoom n136 (by decide) (by decide) hp h
  have ⟨st, hp, h⟩ := copyAt c RewOff.targetMint (AccountView.keyPtr effTargetMint) 168 bump kp kd km
    hRoom n168 (by decide) (by decide) hp h
  have ⟨st, hp, h⟩ := copyAt c RewOff.targetEscrow (AccountView.keyPtr targetEscrow) 200 bump kp kd km
    hRoom n200 (by decide) (by decide) hp h
  have ⟨st, hp, h⟩ := copyAt c RewOff.targetTokProg (AccountView.keyPtr effTargetTokProg) 232
    bump kp kd km hRoom n232 (by decide) (by decide) hp h
  have finish (st : SvmState) (hp : Pins st c bump kp kd km)
      (h : (storeU64 c RewOff.epochSlots epochSlots >>= fun _ =>
            storeU64 c RewOff.minBatchQuote minBatchQuote >>= fun _ =>
            storeU64 c RewOff.reserveRateE6 initReserveRateE6) st = .ok () s') :
      Pins s' c bump kp kd km := finish3 c bump kp kd km epochSlots minBatchQuote initReserveRateE6 st s' hRoom hp h
  rcases (do_ite_ok_iff _ _ _ _ _ _).mp h with ⟨_, h⟩ | ⟨_, h⟩
  · have ⟨_, h⟩ := peel_req h
    obtain ⟨burnSinkTok, _, h⟩ := peel_cursor h
    have h := peel_nonDup h
    have h := peel_initTok h
    have h := peel_keyNe h
    have h := peel_keyNe h
    have ⟨st, hp, h⟩ := copyAt c RewOff.burnSinkTok (AccountView.keyPtr burnSinkTok) 264
      bump kp kd km hRoom n264 (by decide) (by decide) hp h
    exact finish st hp h
  · exact finish st hp h

private theorem init_commit
    (cfg rewAuthPda percProg dex mkt quoteMint quoteVault targetEscrow
      effTargetMint effTargetTokProg targetTokProg : AccountView)
    (bump burnMode quoteDec targetDec : UInt8)
    (epochSlots minBatchQuote initReserveRateE6 n : UInt64) (progId : Ptr)
    (s s' : SvmState) (hSp : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRoom : (AccountView.dataPtr cfg).toNat + 400 < 2 ^ 64)
    (hDp : spansDisjoint (AccountView.dataPtr cfg) 400 (AccountView.keyPtr percProg) 32)
    (hDd : spansDisjoint (AccountView.dataPtr cfg) 400 (AccountView.keyPtr dex) 32)
    (hDm : spansDisjoint (AccountView.dataPtr cfg) 400 (AccountView.keyPtr mkt) 32)
    (hAp : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr percProg).toNat)
    (hAd : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr dex).toNat)
    (hAm : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr mkt).toNat)
    (hPp : (AccountView.keyPtr percProg).toNat + 32 ≤ 2 ^ 64)
    (hPd : (AccountView.keyPtr dex).toNat + 32 ≤ 2 ^ 64)
    (hPm : (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64)
    (h : (do
        verifyRewAuthPda cfg rewAuthPda bump progId
        SolanaM.require (burnMode <= 1) RErr.badBurnMode
        if burnMode == 0 then
          SolanaM.require (!(← isNativeMint effTargetMint)) RErr.badBurnMode
          SolanaM.require ((← loadU32 (AccountView.dataPtr effTargetMint) 46) == 0) RErr.mintMismatch
        SolanaM.require (epochSlots >= MIN_EPOCH_SLOTS && epochSlots <= MAX_EPOCH_SLOTS) PErr.invalidParams
        SolanaM.require (minBatchQuote >= 1) PErr.invalidParams
        SolanaM.require (initReserveRateE6 >= MIN_RATE_E6 && initReserveRateE6 <= MAX_RATE_E6) PErr.invalidParams
        let cData := AccountView.dataPtr cfg
        zeroWords cData 0 (RewOff.size >>> 3)
        storeU32 cData RewOff.magic MAGIC_REWARD
        storeU8 cData RewOff.pdaBump bump
        storeU8 cData RewOff.burnMode burnMode
        storeU8 cData RewOff.quoteDecimals quoteDec
        storeU8 cData RewOff.targetDecimals targetDec
        pubkeyCopy (cData + RewOff.percProg) (AccountView.keyPtr percProg)
        pubkeyCopy (cData + RewOff.dex) (AccountView.keyPtr dex)
        pubkeyCopy (cData + RewOff.market) (AccountView.keyPtr mkt)
        pubkeyCopy (cData + RewOff.quoteMint) (AccountView.keyPtr quoteMint)
        pubkeyCopy (cData + RewOff.quoteVault) (AccountView.keyPtr quoteVault)
        pubkeyCopy (cData + RewOff.targetMint) (AccountView.keyPtr effTargetMint)
        pubkeyCopy (cData + RewOff.targetEscrow) (AccountView.keyPtr targetEscrow)
        pubkeyCopy (cData + RewOff.targetTokProg) (AccountView.keyPtr effTargetTokProg)
        if burnMode == 1 then
          SolanaM.require (n >= 13) Err.notEnoughAccountKeys
          let burnSinkTok ← AccountView.nextCursor targetTokProg
          RewardModule.requireNonDup burnSinkTok
          checkInitializedTokAcc burnSinkTok effTargetTokProg effTargetMint rewAuthPda
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok)
            (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok)
            (AccountView.keyPtr quoteVault))) PErr.aliasedAccounts
          pubkeyCopy (cData + RewOff.burnSinkTok) (AccountView.keyPtr burnSinkTok)
        storeU64 cData RewOff.epochSlots epochSlots
        storeU64 cData RewOff.minBatchQuote minBatchQuote
        storeU64 cData RewOff.reserveRateE6 initReserveRateE6) s = .ok () s') :
    s'.readU32 (AccountView.dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧
    s'.readU8 (AccountView.dataPtr cfg + RewOff.pdaBump) = bump ∧
    readPubkey s' (AccountView.dataPtr cfg + RewOff.percProg) = readPubkey s (AccountView.keyPtr percProg) ∧
    readPubkey s' (AccountView.dataPtr cfg + RewOff.dex) = readPubkey s (AccountView.keyPtr dex) ∧
    readPubkey s' (AccountView.dataPtr cfg + RewOff.market) = readPubkey s (AccountView.keyPtr mkt) ∧
    s'.readU64 (AccountView.dataPtr cfg + RewOff.activeEpochId) = 0 ∧
    s'.readU64 (AccountView.dataPtr cfg + RewOff.activeQuote) = 0 ∧
    s'.readU64 (AccountView.dataPtr cfg + RewOff.rolloverQuote) = 0 ∧
    s'.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims) = 0 ∧
    s'.readU64 (AccountView.dataPtr cfg + RewOff.totalQuoteSpent) = 0 ∧
    s'.readU64 (AccountView.dataPtr cfg + RewOff.totalTargetBurned) = 0 := by
  rcases (do_bind_ok_iff (verifyRewAuthPda cfg rewAuthPda bump progId) _ () s s').mp h
    with ⟨_, sV, hv, h⟩
  have hMem := verify_acc_mem cfg rewAuthPda bump progId s sV hSp hHi hv
  have ⟨_, h⟩ := peel_req h
  have h : (do
        SolanaM.require (epochSlots >= MIN_EPOCH_SLOTS && epochSlots <= MAX_EPOCH_SLOTS) PErr.invalidParams
        SolanaM.require (minBatchQuote >= 1) PErr.invalidParams
        SolanaM.require (initReserveRateE6 >= MIN_RATE_E6 && initReserveRateE6 <= MAX_RATE_E6) PErr.invalidParams
        let cData := AccountView.dataPtr cfg
        zeroWords cData 0 (RewOff.size >>> 3)
        storeU32 cData RewOff.magic MAGIC_REWARD
        storeU8 cData RewOff.pdaBump bump
        storeU8 cData RewOff.burnMode burnMode
        storeU8 cData RewOff.quoteDecimals quoteDec
        storeU8 cData RewOff.targetDecimals targetDec
        pubkeyCopy (cData + RewOff.percProg) (AccountView.keyPtr percProg)
        pubkeyCopy (cData + RewOff.dex) (AccountView.keyPtr dex)
        pubkeyCopy (cData + RewOff.market) (AccountView.keyPtr mkt)
        pubkeyCopy (cData + RewOff.quoteMint) (AccountView.keyPtr quoteMint)
        pubkeyCopy (cData + RewOff.quoteVault) (AccountView.keyPtr quoteVault)
        pubkeyCopy (cData + RewOff.targetMint) (AccountView.keyPtr effTargetMint)
        pubkeyCopy (cData + RewOff.targetEscrow) (AccountView.keyPtr targetEscrow)
        pubkeyCopy (cData + RewOff.targetTokProg) (AccountView.keyPtr effTargetTokProg)
        if burnMode == 1 then
          SolanaM.require (n >= 13) Err.notEnoughAccountKeys
          let burnSinkTok ← AccountView.nextCursor targetTokProg
          RewardModule.requireNonDup burnSinkTok
          checkInitializedTokAcc burnSinkTok effTargetTokProg effTargetMint rewAuthPda
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok)
            (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok)
            (AccountView.keyPtr quoteVault))) PErr.aliasedAccounts
          pubkeyCopy (cData + RewOff.burnSinkTok) (AccountView.keyPtr burnSinkTok)
        storeU64 cData RewOff.epochSlots epochSlots
        storeU64 cData RewOff.minBatchQuote minBatchQuote
        storeU64 cData RewOff.reserveRateE6 initReserveRateE6) sV = .ok () s' := by
    by_cases hB0 : (burnMode == 0) = true
    · simp only [hB0, ↓reduceIte] at h
      obtain ⟨_, h⟩ := peel_isNative h
      have ⟨_, h⟩ := peel_req h
      replace h := peel_load32 h
      have ⟨_, h⟩ := peel_req h
      exact h
    · simp only [hB0, Bool.false_eq_true, ↓reduceIte] at h
      exact h
  have ⟨_, h⟩ := peel_req h
  have ⟨_, h⟩ := peel_req h
  have ⟨_, h⟩ := peel_req h
  dsimp only at h
  let c := AccountView.dataPtr cfg
  have h50 : (RewOff.size >>> 3).toNat = 50 := by unfold RewOff.size; decide
  have n0 : (0 : UInt64).toNat = 0 := by decide
  have hvalid : c.toNat + (0 : UInt64).toNat + (RewOff.size >>> 3).toNat * 8 < 2 ^ 64 := by
    rw [n0, h50]; omega
  rcases (do_bind_ok_iff (zeroWords c 0 (RewOff.size >>> 3)) _ () sV s').mp h with ⟨_, sZ, hzW, h⟩
  obtain ⟨_, hzero, hout⟩ := zeroWords_exact c 0 (RewOff.size >>> 3) sV sZ hvalid hzW
  have hHiZ : ∀ x, c.toNat + 352 ≤ x.toNat → x.toNat < c.toNat + 400 → sZ.mem x = 0 := by
    intro x hx1 hx2
    exact hzero x (by rw [n0]; omega) (by rw [n0, h50]; omega)
  have h400 : (400 : UInt64).toNat = 400 := by decide
  have h32 : (32 : UInt64).toNat = 32 := by decide
  have keyRead (src : UInt64) (hd : spansDisjoint c 400 src 32)
      (hs : src.toNat + 32 ≤ 2 ^ 64) (hA : ACC_MEM_LO.toNat ≤ src.toNat) :
      readPubkey sZ src = readPubkey s src := by
    apply readPubkey_eq_of_memEqRange hs
    intro x hx
    have hnot := not_inSpan_of_spansDisjoint hd hx
    have hxout : x.toNat < c.toNat + (0 : UInt64).toNat ∨
        c.toNat + (0 : UInt64).toNat + (RewOff.size >>> 3).toNat * 8 ≤ x.toNat := by
      unfold inSpan at hnot; rw [h400] at hnot; rw [n0, h50]; omega
    have hxA : ACC_MEM_LO.toNat ≤ x.toNat := by
      unfold inSpan at hx; rw [h32] at hx; omega
    rw [hout x hxout, hMem x hxA]
  have ⟨sK, hp, h⟩ := stamp_header (origin := sZ.mem) c
    (AccountView.keyPtr percProg) (AccountView.keyPtr dex) (AccountView.keyPtr mkt)
    bump burnMode quoteDec targetDec
    (readPubkey s (AccountView.keyPtr percProg)) (readPubkey s (AccountView.keyPtr dex))
    (readPubkey s (AccountView.keyPtr mkt)) hRoom hHiZ (fun _ _ => rfl)
    (keyRead _ hDp hPp hAp) (keyRead _ hDd hPd hAd) (keyRead _ hDm hPm hAm)
    hDp hDd hDm hPp hPd hPm h
  have hp := stamp_tail c bump burnMode
    (readPubkey s (AccountView.keyPtr percProg)) (readPubkey s (AccountView.keyPtr dex))
    (readPubkey s (AccountView.keyPtr mkt)) quoteMint quoteVault targetEscrow effTargetMint
    effTargetTokProg targetTokProg rewAuthPda epochSlots minBatchQuote initReserveRateE6 n
    sK s' hRoom hp h
  have z (o : UInt64) (k : Nat) (hk : o.toNat = k) (hk0 : 352 ≤ k) (hk1 : k + 8 ≤ 400) :
      s'.readU64 (c + o) = 0 :=
    pins_zero s' c o bump (readPubkey s (AccountView.keyPtr percProg))
      (readPubkey s (AccountView.keyPtr dex)) (readPubkey s (AccountView.keyPtr mkt))
      hRoom (by rw [hk]; exact hk0) (by rw [hk]; exact hk1) hp
  refine ⟨hp.magic, hp.pdaBump, hp.perc, hp.dex, hp.mkt,
    z RewOff.activeEpochId 352 (by unfold RewOff.activeEpochId; decide) (by decide) (by decide),
    z RewOff.activeQuote 360 (by unfold RewOff.activeQuote; decide) (by decide) (by decide),
    z RewOff.rolloverQuote 368 (by unfold RewOff.rolloverQuote; decide) (by decide) (by decide),
    z RewOff.pendingClaims 376 (by unfold RewOff.pendingClaims; decide) (by decide) (by decide),
    z RewOff.totalQuoteSpent 384 (by unfold RewOff.totalQuoteSpent; decide) (by decide) (by decide),
    z RewOff.totalTargetBurned 392 (by unfold RewOff.totalTargetBurned; decide) (by decide) (by decide)⟩



/-- Zeta one pure `let` so the next instruction is the head of the continuation. -/
private theorem peel_pure_let {α β : Type} {x : α} {k : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (let y := x; k y) s = .ok r s') : k x s = .ok r s' := h

/-- Dex and market pins recorded before `verifyRewAuthPda`, plus the post-stamp
    under the layout side conditions (config span in range, authority keys outside
    that span and inside account memory). -/
abbrev InitStamp (s s' : SvmState) (cfg dex mkt percProg rewAuthPda quoteMint : AccountView)
    (ix : LeanSVM.ByteSlice) : Prop :=
  readPubkey s (AccountView.ownerPtr dex) = readPubkey s (AccountView.keyPtr percProg) ∧
  s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
  s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX ∧
  readPubkey s (AccountView.ownerPtr mkt) = readPubkey s (AccountView.keyPtr percProg) ∧
  s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
  s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
  readPubkey s (AccountView.keyPtr dex) =
    readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
  readPubkey s (AccountView.keyPtr quoteMint) =
    readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
  readPubkey s (AccountView.keyPtr rewAuthPda) =
    readPubkey s (AccountView.dataPtr mkt + MktOff.rewardRecipient) ∧
  ((AccountView.dataPtr cfg).toNat + 400 < 2 ^ 64 →
   spansDisjoint (AccountView.dataPtr cfg) 400 (AccountView.keyPtr percProg) 32 →
   spansDisjoint (AccountView.dataPtr cfg) 400 (AccountView.keyPtr dex) 32 →
   spansDisjoint (AccountView.dataPtr cfg) 400 (AccountView.keyPtr mkt) 32 →
   ACC_MEM_LO.toNat ≤ (AccountView.keyPtr percProg).toNat →
   ACC_MEM_LO.toNat ≤ (AccountView.keyPtr dex).toNat →
   ACC_MEM_LO.toNat ≤ (AccountView.keyPtr mkt).toNat →
   (AccountView.keyPtr percProg).toNat + 32 ≤ 2 ^ 64 →
   (AccountView.keyPtr dex).toNat + 32 ≤ 2 ^ 64 →
   (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64 →
   s'.readU32 (AccountView.dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧
   s'.readU8 (AccountView.dataPtr cfg + RewOff.pdaBump) = s.readU8 (ix.ptr + 1) ∧
   readPubkey s' (AccountView.dataPtr cfg + RewOff.percProg) =
     readPubkey s (AccountView.keyPtr percProg) ∧
   readPubkey s' (AccountView.dataPtr cfg + RewOff.dex) = readPubkey s (AccountView.keyPtr dex) ∧
   readPubkey s' (AccountView.dataPtr cfg + RewOff.market) =
     readPubkey s (AccountView.keyPtr mkt) ∧
   s'.readU64 (AccountView.dataPtr cfg + RewOff.activeEpochId) = 0 ∧
   s'.readU64 (AccountView.dataPtr cfg + RewOff.activeQuote) = 0 ∧
   s'.readU64 (AccountView.dataPtr cfg + RewOff.rolloverQuote) = 0 ∧
   s'.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims) = 0 ∧
   s'.readU64 (AccountView.dataPtr cfg + RewOff.totalQuoteSpent) = 0 ∧
   s'.readU64 (AccountView.dataPtr cfg + RewOff.totalTargetBurned) = 0)

private theorem from_dex
    (cfg percProg dex mkt rewAuthPda quoteMint quoteVault targetEscrow targetTokProg effTargetMint effTargetTokProg : AccountView)
    (n : UInt64) (progId : Ptr) (ix : LeanSVM.ByteSlice) (s s' : SvmState)
    (hSp : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
        SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
        SolanaM.require ((← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
        let dData := AccountView.dataPtr dex
        let mData := AccountView.dataPtr mkt
        SolanaM.require (← pubkeyEq (AccountView.keyPtr dex) (mData + MktOff.dex)) RErr.dexMismatch
        SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteMint) (dData + DexOff.quoteMint)) RErr.mintMismatch
        SolanaM.require (← pubkeyEq (AccountView.keyPtr rewAuthPda) (mData + MktOff.rewardRecipient)) RErr.recipientBad
        checkInitializedTokAcc quoteVault quoteTokProg quoteMint rewAuthPda
        checkInitializedTokAcc targetEscrow effTargetTokProg effTargetMint rewAuthPda
        SolanaM.require ((← loadU64 (AccountView.dataPtr quoteVault) 64) == 0) RErr.vaultMismatch
        SolanaM.require ((← loadU64 (AccountView.dataPtr targetEscrow) 64) == 0) RErr.vaultMismatch
        SolanaM.require (!(← pubkeyEq (AccountView.keyPtr quoteVault) (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts
        let bump              ← loadU8  ix.ptr 1
        let burnMode          ← loadU8  ix.ptr 2
        let epochSlots        ← loadU64 ix.ptr 4
        let minBatchQuote     ← loadU64 ix.ptr 12
        let initReserveRateE6 ← loadU64 ix.ptr 20
        verifyRewAuthPda cfg rewAuthPda bump progId
        SolanaM.require (burnMode <= 1) RErr.badBurnMode
        if burnMode == 0 then
          SolanaM.require (!(← isNativeMint effTargetMint)) RErr.badBurnMode
          SolanaM.require ((← loadU32 (AccountView.dataPtr effTargetMint) 46) == 0) RErr.mintMismatch
        SolanaM.require (epochSlots >= MIN_EPOCH_SLOTS && epochSlots <= MAX_EPOCH_SLOTS) PErr.invalidParams
        SolanaM.require (minBatchQuote >= 1) PErr.invalidParams
        SolanaM.require (initReserveRateE6 >= MIN_RATE_E6 && initReserveRateE6 <= MAX_RATE_E6) PErr.invalidParams
        let cData := AccountView.dataPtr cfg
        zeroWords cData 0 (RewOff.size >>> 3)
        storeU32 cData RewOff.magic MAGIC_REWARD
        storeU8  cData RewOff.pdaBump bump
        storeU8  cData RewOff.burnMode burnMode
        storeU8  cData RewOff.quoteDecimals (s.readU8 (AccountView.dataPtr quoteMint + 44))
        storeU8  cData RewOff.targetDecimals (s.readU8 (AccountView.dataPtr effTargetMint + 44))
        pubkeyCopy (cData + RewOff.percProg)      (AccountView.keyPtr percProg)
        pubkeyCopy (cData + RewOff.dex)           (AccountView.keyPtr dex)
        pubkeyCopy (cData + RewOff.market)        (AccountView.keyPtr mkt)
        pubkeyCopy (cData + RewOff.quoteMint)     (AccountView.keyPtr quoteMint)
        pubkeyCopy (cData + RewOff.quoteVault)    (AccountView.keyPtr quoteVault)
        pubkeyCopy (cData + RewOff.targetMint)    (AccountView.keyPtr effTargetMint)
        pubkeyCopy (cData + RewOff.targetEscrow)  (AccountView.keyPtr targetEscrow)
        pubkeyCopy (cData + RewOff.targetTokProg) (AccountView.keyPtr effTargetTokProg)
        if burnMode == 1 then
          SolanaM.require (n >= 13) Err.notEnoughAccountKeys
          let burnSinkTok ← AccountView.nextCursor targetTokProg
          RewardModule.requireNonDup burnSinkTok
          checkInitializedTokAcc burnSinkTok effTargetTokProg effTargetMint rewAuthPda
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) (AccountView.keyPtr quoteVault))) PErr.aliasedAccounts
          pubkeyCopy (cData + RewOff.burnSinkTok) (AccountView.keyPtr burnSinkTok)
        storeU64 cData RewOff.epochSlots epochSlots
        storeU64 cData RewOff.minBatchQuote minBatchQuote
        storeU64 cData RewOff.reserveRateE6 initReserveRateE6
      ) s = .ok () s') :
    InitStamp s s' cfg dex mkt percProg rewAuthPda quoteMint ix := by
  have ⟨hDexOwn, h⟩ := peel_keyEq h
  replace h := peel_dataLen h
  have ⟨hDexLen, h⟩ := peel_req h
  replace h := peel_load32 h
  have ⟨hDexMag, h⟩ := peel_req h
  have ⟨hMktOwn, h⟩ := peel_keyEq h
  replace h := peel_dataLen h
  have ⟨hMktLen, h⟩ := peel_req h
  replace h := peel_load32 h
  have ⟨hMktMag, h⟩ := peel_req h
  replace h := peel_pure_let h
  replace h := peel_pure_let h
  have ⟨hDexKey, h⟩ := peel_keyEq h
  have ⟨hMintKey, h⟩ := peel_keyEq h
  have ⟨hAuthKey, h⟩ := peel_keyEq h
  replace h := peel_initTok h
  replace h := peel_initTok h
  replace h := peel_load64 h
  have ⟨_, h⟩ := peel_req h
  replace h := peel_load64 h
  have ⟨_, h⟩ := peel_req h
  replace h := peel_keyNe h
  replace h := peel_load8 h
  replace h := peel_load8 h
  replace h := peel_load64 h
  replace h := peel_load64 h
  replace h := peel_load64 h
  refine ⟨hDexOwn, beq_iff_eq.mp hDexLen, beq_iff_eq.mp hDexMag,
    hMktOwn, beq_iff_eq.mp hMktLen, beq_iff_eq.mp hMktMag,
    hDexKey, hMintKey, hAuthKey, ?_⟩
  intro hRoom hDp hDd hDm hAp hAd hAm hPp hPd hPm
  exact init_commit cfg rewAuthPda percProg dex mkt quoteMint quoteVault targetEscrow
    effTargetMint effTargetTokProg targetTokProg
    (s.readU8 (ix.ptr + 1)) (s.readU8 (ix.ptr + 2))
    (s.readU8 (AccountView.dataPtr quoteMint + 44))
    (s.readU8 (AccountView.dataPtr effTargetMint + 44))
    (s.readU64 (ix.ptr + 4)) (s.readU64 (ix.ptr + 12)) (s.readU64 (ix.ptr + 20))
    n progId s s' hSp hHi hRoom hDp hDd hDm hAp hAd hAm hPp hPd hPm h

private theorem from_len
    (cfg percProg dex mkt rewAuthPda quoteMint quoteVault targetEscrow targetTokProg effTargetMint effTargetTokProg : AccountView)
    (n : UInt64) (progId : Ptr) (ix : LeanSVM.ByteSlice) (s s' : SvmState)
    (hSp : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
        if (s.readU64 (effTargetMint + ABI.accDataLenOffset)) > 82 then
          SolanaM.require ((s.readU64 (effTargetMint + ABI.accDataLenOffset)) >= 166) Err.invalidAccountData
          let tmData := AccountView.dataPtr effTargetMint
          SolanaM.require ((← loadU8 tmData 165) == 1) RErr.mintMismatch
          checkToken2022MintTlvLoop tmData 166 (s.readU64 (effTargetMint + ABI.accDataLenOffset))
        let targetDec ← loadU8 (AccountView.dataPtr effTargetMint) 44
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
        SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
        SolanaM.require ((← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
        let dData := AccountView.dataPtr dex
        let mData := AccountView.dataPtr mkt
        SolanaM.require (← pubkeyEq (AccountView.keyPtr dex) (mData + MktOff.dex)) RErr.dexMismatch
        SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteMint) (dData + DexOff.quoteMint)) RErr.mintMismatch
        SolanaM.require (← pubkeyEq (AccountView.keyPtr rewAuthPda) (mData + MktOff.rewardRecipient)) RErr.recipientBad
        checkInitializedTokAcc quoteVault quoteTokProg quoteMint rewAuthPda
        checkInitializedTokAcc targetEscrow effTargetTokProg effTargetMint rewAuthPda
        SolanaM.require ((← loadU64 (AccountView.dataPtr quoteVault) 64) == 0) RErr.vaultMismatch
        SolanaM.require ((← loadU64 (AccountView.dataPtr targetEscrow) 64) == 0) RErr.vaultMismatch
        SolanaM.require (!(← pubkeyEq (AccountView.keyPtr quoteVault) (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts
        let bump              ← loadU8  ix.ptr 1
        let burnMode          ← loadU8  ix.ptr 2
        let epochSlots        ← loadU64 ix.ptr 4
        let minBatchQuote     ← loadU64 ix.ptr 12
        let initReserveRateE6 ← loadU64 ix.ptr 20
        verifyRewAuthPda cfg rewAuthPda bump progId
        SolanaM.require (burnMode <= 1) RErr.badBurnMode
        if burnMode == 0 then
          SolanaM.require (!(← isNativeMint effTargetMint)) RErr.badBurnMode
          SolanaM.require ((← loadU32 (AccountView.dataPtr effTargetMint) 46) == 0) RErr.mintMismatch
        SolanaM.require (epochSlots >= MIN_EPOCH_SLOTS && epochSlots <= MAX_EPOCH_SLOTS) PErr.invalidParams
        SolanaM.require (minBatchQuote >= 1) PErr.invalidParams
        SolanaM.require (initReserveRateE6 >= MIN_RATE_E6 && initReserveRateE6 <= MAX_RATE_E6) PErr.invalidParams
        let cData := AccountView.dataPtr cfg
        zeroWords cData 0 (RewOff.size >>> 3)
        storeU32 cData RewOff.magic MAGIC_REWARD
        storeU8  cData RewOff.pdaBump bump
        storeU8  cData RewOff.burnMode burnMode
        storeU8  cData RewOff.quoteDecimals (s.readU8 (AccountView.dataPtr quoteMint + 44))
        storeU8  cData RewOff.targetDecimals targetDec
        pubkeyCopy (cData + RewOff.percProg)      (AccountView.keyPtr percProg)
        pubkeyCopy (cData + RewOff.dex)           (AccountView.keyPtr dex)
        pubkeyCopy (cData + RewOff.market)        (AccountView.keyPtr mkt)
        pubkeyCopy (cData + RewOff.quoteMint)     (AccountView.keyPtr quoteMint)
        pubkeyCopy (cData + RewOff.quoteVault)    (AccountView.keyPtr quoteVault)
        pubkeyCopy (cData + RewOff.targetMint)    (AccountView.keyPtr effTargetMint)
        pubkeyCopy (cData + RewOff.targetEscrow)  (AccountView.keyPtr targetEscrow)
        pubkeyCopy (cData + RewOff.targetTokProg) (AccountView.keyPtr effTargetTokProg)
        if burnMode == 1 then
          SolanaM.require (n >= 13) Err.notEnoughAccountKeys
          let burnSinkTok ← AccountView.nextCursor targetTokProg
          RewardModule.requireNonDup burnSinkTok
          checkInitializedTokAcc burnSinkTok effTargetTokProg effTargetMint rewAuthPda
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) (AccountView.keyPtr quoteVault))) PErr.aliasedAccounts
          pubkeyCopy (cData + RewOff.burnSinkTok) (AccountView.keyPtr burnSinkTok)
        storeU64 cData RewOff.epochSlots epochSlots
        storeU64 cData RewOff.minBatchQuote minBatchQuote
        storeU64 cData RewOff.reserveRateE6 initReserveRateE6
      ) s = .ok () s') :
    InitStamp s s' cfg dex mkt percProg rewAuthPda quoteMint ix := by
  rcases (do_ite_ok_iff _ _ _ _ _ _).mp h with ⟨_, h⟩ | ⟨_, h⟩
  · have ⟨_, h⟩ := peel_req h
    replace h := peel_pure_let h
    replace h := peel_load8 h
    have ⟨_, h⟩ := peel_req h
    replace h := peel_tlv h
    replace h := peel_load8 h
    exact from_dex cfg percProg dex mkt rewAuthPda quoteMint quoteVault targetEscrow
      targetTokProg effTargetMint effTargetTokProg n progId ix s s' hSp hHi h
  · replace h := peel_load8 h
    exact from_dex cfg percProg dex mkt rewAuthPda quoteMint quoteVault targetEscrow
      targetTokProg effTargetMint effTargetTokProg n progId ix s s' hSp hHi h

private theorem from_mints
    (cfg percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg targetEscrow targetTokProg effTargetMint effTargetTokProg : AccountView)
    (n : UInt64) (progId : Ptr) (ix : LeanSVM.ByteSlice) (s s' : SvmState)
    (hSp : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr quoteMint) (AccountView.keyPtr quoteTokProg)) RErr.mintMismatch
        SolanaM.require ((← AccountView.dataLen quoteMint) == 82) Err.invalidAccountData
        let quoteDec ← loadU8 (AccountView.dataPtr quoteMint) 44
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr effTargetMint) (AccountView.keyPtr effTargetTokProg)) RErr.mintMismatch
        let targetMintLen ← AccountView.dataLen effTargetMint
        SolanaM.require (targetMintLen >= 82) Err.invalidAccountData
        if targetMintLen > 82 then
          SolanaM.require (targetMintLen >= 166) Err.invalidAccountData
          let tmData := AccountView.dataPtr effTargetMint
          SolanaM.require ((← loadU8 tmData 165) == 1) RErr.mintMismatch
          checkToken2022MintTlvLoop tmData 166 targetMintLen
        let targetDec ← loadU8 (AccountView.dataPtr effTargetMint) 44
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
        SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
        SolanaM.require ((← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
        let dData := AccountView.dataPtr dex
        let mData := AccountView.dataPtr mkt
        SolanaM.require (← pubkeyEq (AccountView.keyPtr dex) (mData + MktOff.dex)) RErr.dexMismatch
        SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteMint) (dData + DexOff.quoteMint)) RErr.mintMismatch
        SolanaM.require (← pubkeyEq (AccountView.keyPtr rewAuthPda) (mData + MktOff.rewardRecipient)) RErr.recipientBad
        checkInitializedTokAcc quoteVault quoteTokProg quoteMint rewAuthPda
        checkInitializedTokAcc targetEscrow effTargetTokProg effTargetMint rewAuthPda
        SolanaM.require ((← loadU64 (AccountView.dataPtr quoteVault) 64) == 0) RErr.vaultMismatch
        SolanaM.require ((← loadU64 (AccountView.dataPtr targetEscrow) 64) == 0) RErr.vaultMismatch
        SolanaM.require (!(← pubkeyEq (AccountView.keyPtr quoteVault) (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts
        let bump              ← loadU8  ix.ptr 1
        let burnMode          ← loadU8  ix.ptr 2
        let epochSlots        ← loadU64 ix.ptr 4
        let minBatchQuote     ← loadU64 ix.ptr 12
        let initReserveRateE6 ← loadU64 ix.ptr 20
        verifyRewAuthPda cfg rewAuthPda bump progId
        SolanaM.require (burnMode <= 1) RErr.badBurnMode
        if burnMode == 0 then
          SolanaM.require (!(← isNativeMint effTargetMint)) RErr.badBurnMode
          SolanaM.require ((← loadU32 (AccountView.dataPtr effTargetMint) 46) == 0) RErr.mintMismatch
        SolanaM.require (epochSlots >= MIN_EPOCH_SLOTS && epochSlots <= MAX_EPOCH_SLOTS) PErr.invalidParams
        SolanaM.require (minBatchQuote >= 1) PErr.invalidParams
        SolanaM.require (initReserveRateE6 >= MIN_RATE_E6 && initReserveRateE6 <= MAX_RATE_E6) PErr.invalidParams
        let cData := AccountView.dataPtr cfg
        zeroWords cData 0 (RewOff.size >>> 3)
        storeU32 cData RewOff.magic MAGIC_REWARD
        storeU8  cData RewOff.pdaBump bump
        storeU8  cData RewOff.burnMode burnMode
        storeU8  cData RewOff.quoteDecimals quoteDec
        storeU8  cData RewOff.targetDecimals targetDec
        pubkeyCopy (cData + RewOff.percProg)      (AccountView.keyPtr percProg)
        pubkeyCopy (cData + RewOff.dex)           (AccountView.keyPtr dex)
        pubkeyCopy (cData + RewOff.market)        (AccountView.keyPtr mkt)
        pubkeyCopy (cData + RewOff.quoteMint)     (AccountView.keyPtr quoteMint)
        pubkeyCopy (cData + RewOff.quoteVault)    (AccountView.keyPtr quoteVault)
        pubkeyCopy (cData + RewOff.targetMint)    (AccountView.keyPtr effTargetMint)
        pubkeyCopy (cData + RewOff.targetEscrow)  (AccountView.keyPtr targetEscrow)
        pubkeyCopy (cData + RewOff.targetTokProg) (AccountView.keyPtr effTargetTokProg)
        if burnMode == 1 then
          SolanaM.require (n >= 13) Err.notEnoughAccountKeys
          let burnSinkTok ← AccountView.nextCursor targetTokProg
          RewardModule.requireNonDup burnSinkTok
          checkInitializedTokAcc burnSinkTok effTargetTokProg effTargetMint rewAuthPda
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) (AccountView.keyPtr quoteVault))) PErr.aliasedAccounts
          pubkeyCopy (cData + RewOff.burnSinkTok) (AccountView.keyPtr burnSinkTok)
        storeU64 cData RewOff.epochSlots epochSlots
        storeU64 cData RewOff.minBatchQuote minBatchQuote
        storeU64 cData RewOff.reserveRateE6 initReserveRateE6
      ) s = .ok () s') :
    InitStamp s s' cfg dex mkt percProg rewAuthPda quoteMint ix := by
  have ⟨_, h⟩ := peel_keyEq h
  replace h := peel_dataLen h
  have ⟨_, h⟩ := peel_req h
  replace h := peel_load8 h
  have ⟨_, h⟩ := peel_keyEq h
  replace h := peel_dataLen h
  have ⟨_, h⟩ := peel_req h
  exact from_len cfg percProg dex mkt rewAuthPda quoteMint quoteVault targetEscrow
    targetTokProg effTargetMint effTargetTokProg n progId ix s s' hSp hHi h

private theorem from_qtok
    (cfg percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg targetEscrow targetTokProg effTargetMint effTargetTokProg : AccountView)
    (n : UInt64) (progId : Ptr) (ix : LeanSVM.ByteSlice) (s s' : SvmState)
    (hSp : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
        SolanaM.require ((← rawLoadU8 quoteTokProg) == ABI.nonDupMarker) PErr.aliasedAccounts
        SolanaM.require ((← rawLoadU8 quoteMint)    == ABI.nonDupMarker) PErr.aliasedAccounts
        checkTokenProg quoteTokProg
        if (s.readU8 targetTokProg) == ABI.nonDupMarker then
          checkTokenOr2022Prog effTargetTokProg
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr quoteMint) (AccountView.keyPtr quoteTokProg)) RErr.mintMismatch
        SolanaM.require ((← AccountView.dataLen quoteMint) == 82) Err.invalidAccountData
        let quoteDec ← loadU8 (AccountView.dataPtr quoteMint) 44
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr effTargetMint) (AccountView.keyPtr effTargetTokProg)) RErr.mintMismatch
        let targetMintLen ← AccountView.dataLen effTargetMint
        SolanaM.require (targetMintLen >= 82) Err.invalidAccountData
        if targetMintLen > 82 then
          SolanaM.require (targetMintLen >= 166) Err.invalidAccountData
          let tmData := AccountView.dataPtr effTargetMint
          SolanaM.require ((← loadU8 tmData 165) == 1) RErr.mintMismatch
          checkToken2022MintTlvLoop tmData 166 targetMintLen
        let targetDec ← loadU8 (AccountView.dataPtr effTargetMint) 44
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
        SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
        SolanaM.require ((← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
        let dData := AccountView.dataPtr dex
        let mData := AccountView.dataPtr mkt
        SolanaM.require (← pubkeyEq (AccountView.keyPtr dex) (mData + MktOff.dex)) RErr.dexMismatch
        SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteMint) (dData + DexOff.quoteMint)) RErr.mintMismatch
        SolanaM.require (← pubkeyEq (AccountView.keyPtr rewAuthPda) (mData + MktOff.rewardRecipient)) RErr.recipientBad
        checkInitializedTokAcc quoteVault quoteTokProg quoteMint rewAuthPda
        checkInitializedTokAcc targetEscrow effTargetTokProg effTargetMint rewAuthPda
        SolanaM.require ((← loadU64 (AccountView.dataPtr quoteVault) 64) == 0) RErr.vaultMismatch
        SolanaM.require ((← loadU64 (AccountView.dataPtr targetEscrow) 64) == 0) RErr.vaultMismatch
        SolanaM.require (!(← pubkeyEq (AccountView.keyPtr quoteVault) (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts
        let bump              ← loadU8  ix.ptr 1
        let burnMode          ← loadU8  ix.ptr 2
        let epochSlots        ← loadU64 ix.ptr 4
        let minBatchQuote     ← loadU64 ix.ptr 12
        let initReserveRateE6 ← loadU64 ix.ptr 20
        verifyRewAuthPda cfg rewAuthPda bump progId
        SolanaM.require (burnMode <= 1) RErr.badBurnMode
        if burnMode == 0 then
          SolanaM.require (!(← isNativeMint effTargetMint)) RErr.badBurnMode
          SolanaM.require ((← loadU32 (AccountView.dataPtr effTargetMint) 46) == 0) RErr.mintMismatch
        SolanaM.require (epochSlots >= MIN_EPOCH_SLOTS && epochSlots <= MAX_EPOCH_SLOTS) PErr.invalidParams
        SolanaM.require (minBatchQuote >= 1) PErr.invalidParams
        SolanaM.require (initReserveRateE6 >= MIN_RATE_E6 && initReserveRateE6 <= MAX_RATE_E6) PErr.invalidParams
        let cData := AccountView.dataPtr cfg
        zeroWords cData 0 (RewOff.size >>> 3)
        storeU32 cData RewOff.magic MAGIC_REWARD
        storeU8  cData RewOff.pdaBump bump
        storeU8  cData RewOff.burnMode burnMode
        storeU8  cData RewOff.quoteDecimals quoteDec
        storeU8  cData RewOff.targetDecimals targetDec
        pubkeyCopy (cData + RewOff.percProg)      (AccountView.keyPtr percProg)
        pubkeyCopy (cData + RewOff.dex)           (AccountView.keyPtr dex)
        pubkeyCopy (cData + RewOff.market)        (AccountView.keyPtr mkt)
        pubkeyCopy (cData + RewOff.quoteMint)     (AccountView.keyPtr quoteMint)
        pubkeyCopy (cData + RewOff.quoteVault)    (AccountView.keyPtr quoteVault)
        pubkeyCopy (cData + RewOff.targetMint)    (AccountView.keyPtr effTargetMint)
        pubkeyCopy (cData + RewOff.targetEscrow)  (AccountView.keyPtr targetEscrow)
        pubkeyCopy (cData + RewOff.targetTokProg) (AccountView.keyPtr effTargetTokProg)
        if burnMode == 1 then
          SolanaM.require (n >= 13) Err.notEnoughAccountKeys
          let burnSinkTok ← AccountView.nextCursor targetTokProg
          RewardModule.requireNonDup burnSinkTok
          checkInitializedTokAcc burnSinkTok effTargetTokProg effTargetMint rewAuthPda
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) (AccountView.keyPtr quoteVault))) PErr.aliasedAccounts
          pubkeyCopy (cData + RewOff.burnSinkTok) (AccountView.keyPtr burnSinkTok)
        storeU64 cData RewOff.epochSlots epochSlots
        storeU64 cData RewOff.minBatchQuote minBatchQuote
        storeU64 cData RewOff.reserveRateE6 initReserveRateE6
      ) s = .ok () s') :
    InitStamp s s' cfg dex mkt percProg rewAuthPda quoteMint ix := by
  replace h := peel_raw8 h
  have ⟨_, h⟩ := peel_req h
  replace h := peel_raw8 h
  have ⟨_, h⟩ := peel_req h
  replace h := peel_tok h
  rcases (do_ite_ok_iff _ _ _ _ _ _).mp h with ⟨_, h⟩ | ⟨_, h⟩
  · replace h := peel_tok22 h
    exact from_mints cfg percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg
      targetEscrow targetTokProg effTargetMint effTargetTokProg n progId ix s s' hSp hHi h
  · exact from_mints cfg percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg
      targetEscrow targetTokProg effTargetMint effTargetTokProg n progId ix s s' hSp hHi h

private theorem from_tprog
    (cfg percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg targetEscrow targetTokProg effTargetMint : AccountView)
    (n : UInt64) (progId : Ptr) (ix : LeanSVM.ByteSlice) (s s' : SvmState)
    (hSp : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
        let tProgDup ← rawLoadU8 targetTokProg
        let effTargetTokProg := if tProgDup == ABI.nonDupMarker then targetTokProg else quoteTokProg
        if tProgDup != ABI.nonDupMarker then
          SolanaM.require (tProgDup == 8) PErr.aliasedAccounts
        SolanaM.require ((← rawLoadU8 quoteTokProg) == ABI.nonDupMarker) PErr.aliasedAccounts
        SolanaM.require ((← rawLoadU8 quoteMint)    == ABI.nonDupMarker) PErr.aliasedAccounts
        checkTokenProg quoteTokProg
        if tProgDup == ABI.nonDupMarker then
          checkTokenOr2022Prog effTargetTokProg
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr quoteMint) (AccountView.keyPtr quoteTokProg)) RErr.mintMismatch
        SolanaM.require ((← AccountView.dataLen quoteMint) == 82) Err.invalidAccountData
        let quoteDec ← loadU8 (AccountView.dataPtr quoteMint) 44
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr effTargetMint) (AccountView.keyPtr effTargetTokProg)) RErr.mintMismatch
        let targetMintLen ← AccountView.dataLen effTargetMint
        SolanaM.require (targetMintLen >= 82) Err.invalidAccountData
        if targetMintLen > 82 then
          SolanaM.require (targetMintLen >= 166) Err.invalidAccountData
          let tmData := AccountView.dataPtr effTargetMint
          SolanaM.require ((← loadU8 tmData 165) == 1) RErr.mintMismatch
          checkToken2022MintTlvLoop tmData 166 targetMintLen
        let targetDec ← loadU8 (AccountView.dataPtr effTargetMint) 44
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
        SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
        SolanaM.require ((← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
        let dData := AccountView.dataPtr dex
        let mData := AccountView.dataPtr mkt
        SolanaM.require (← pubkeyEq (AccountView.keyPtr dex) (mData + MktOff.dex)) RErr.dexMismatch
        SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteMint) (dData + DexOff.quoteMint)) RErr.mintMismatch
        SolanaM.require (← pubkeyEq (AccountView.keyPtr rewAuthPda) (mData + MktOff.rewardRecipient)) RErr.recipientBad
        checkInitializedTokAcc quoteVault quoteTokProg quoteMint rewAuthPda
        checkInitializedTokAcc targetEscrow effTargetTokProg effTargetMint rewAuthPda
        SolanaM.require ((← loadU64 (AccountView.dataPtr quoteVault) 64) == 0) RErr.vaultMismatch
        SolanaM.require ((← loadU64 (AccountView.dataPtr targetEscrow) 64) == 0) RErr.vaultMismatch
        SolanaM.require (!(← pubkeyEq (AccountView.keyPtr quoteVault) (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts
        let bump              ← loadU8  ix.ptr 1
        let burnMode          ← loadU8  ix.ptr 2
        let epochSlots        ← loadU64 ix.ptr 4
        let minBatchQuote     ← loadU64 ix.ptr 12
        let initReserveRateE6 ← loadU64 ix.ptr 20
        verifyRewAuthPda cfg rewAuthPda bump progId
        SolanaM.require (burnMode <= 1) RErr.badBurnMode
        if burnMode == 0 then
          SolanaM.require (!(← isNativeMint effTargetMint)) RErr.badBurnMode
          SolanaM.require ((← loadU32 (AccountView.dataPtr effTargetMint) 46) == 0) RErr.mintMismatch
        SolanaM.require (epochSlots >= MIN_EPOCH_SLOTS && epochSlots <= MAX_EPOCH_SLOTS) PErr.invalidParams
        SolanaM.require (minBatchQuote >= 1) PErr.invalidParams
        SolanaM.require (initReserveRateE6 >= MIN_RATE_E6 && initReserveRateE6 <= MAX_RATE_E6) PErr.invalidParams
        let cData := AccountView.dataPtr cfg
        zeroWords cData 0 (RewOff.size >>> 3)
        storeU32 cData RewOff.magic MAGIC_REWARD
        storeU8  cData RewOff.pdaBump bump
        storeU8  cData RewOff.burnMode burnMode
        storeU8  cData RewOff.quoteDecimals quoteDec
        storeU8  cData RewOff.targetDecimals targetDec
        pubkeyCopy (cData + RewOff.percProg)      (AccountView.keyPtr percProg)
        pubkeyCopy (cData + RewOff.dex)           (AccountView.keyPtr dex)
        pubkeyCopy (cData + RewOff.market)        (AccountView.keyPtr mkt)
        pubkeyCopy (cData + RewOff.quoteMint)     (AccountView.keyPtr quoteMint)
        pubkeyCopy (cData + RewOff.quoteVault)    (AccountView.keyPtr quoteVault)
        pubkeyCopy (cData + RewOff.targetMint)    (AccountView.keyPtr effTargetMint)
        pubkeyCopy (cData + RewOff.targetEscrow)  (AccountView.keyPtr targetEscrow)
        pubkeyCopy (cData + RewOff.targetTokProg) (AccountView.keyPtr effTargetTokProg)
        if burnMode == 1 then
          SolanaM.require (n >= 13) Err.notEnoughAccountKeys
          let burnSinkTok ← AccountView.nextCursor targetTokProg
          RewardModule.requireNonDup burnSinkTok
          checkInitializedTokAcc burnSinkTok effTargetTokProg effTargetMint rewAuthPda
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) (AccountView.keyPtr quoteVault))) PErr.aliasedAccounts
          pubkeyCopy (cData + RewOff.burnSinkTok) (AccountView.keyPtr burnSinkTok)
        storeU64 cData RewOff.epochSlots epochSlots
        storeU64 cData RewOff.minBatchQuote minBatchQuote
        storeU64 cData RewOff.reserveRateE6 initReserveRateE6
      ) s = .ok () s') :
    InitStamp s s' cfg dex mkt percProg rewAuthPda quoteMint ix := by
  replace h := peel_raw8 h
  replace h := peel_pure_let h
  let effTargetTokProg :=
    if s.readU8 targetTokProg == ABI.nonDupMarker then targetTokProg else quoteTokProg
  rcases (do_ite_ok_iff _ _ _ _ _ _).mp h with ⟨_, h⟩ | ⟨_, h⟩
  · have ⟨_, h⟩ := peel_req h
    exact from_qtok cfg percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg
      targetEscrow targetTokProg effTargetMint effTargetTokProg n progId ix s s' hSp hHi h
  · exact from_qtok cfg percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg
      targetEscrow targetTokProg effTargetMint effTargetTokProg n progId ix s s' hSp hHi h

private theorem from_mint
    (cfg percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg targetMint targetEscrow targetTokProg : AccountView)
    (n : UInt64) (progId : Ptr) (ix : LeanSVM.ByteSlice) (s s' : SvmState)
    (hSp : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
        let tMintDup ← rawLoadU8 targetMint
        let effTargetMint := if tMintDup == ABI.nonDupMarker then targetMint else quoteMint
        if tMintDup != ABI.nonDupMarker then
          SolanaM.require (tMintDup == 6) PErr.aliasedAccounts
        let tProgDup ← rawLoadU8 targetTokProg
        let effTargetTokProg := if tProgDup == ABI.nonDupMarker then targetTokProg else quoteTokProg
        if tProgDup != ABI.nonDupMarker then
          SolanaM.require (tProgDup == 8) PErr.aliasedAccounts
        SolanaM.require ((← rawLoadU8 quoteTokProg) == ABI.nonDupMarker) PErr.aliasedAccounts
        SolanaM.require ((← rawLoadU8 quoteMint)    == ABI.nonDupMarker) PErr.aliasedAccounts
        checkTokenProg quoteTokProg
        if tProgDup == ABI.nonDupMarker then
          checkTokenOr2022Prog effTargetTokProg
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr quoteMint) (AccountView.keyPtr quoteTokProg)) RErr.mintMismatch
        SolanaM.require ((← AccountView.dataLen quoteMint) == 82) Err.invalidAccountData
        let quoteDec ← loadU8 (AccountView.dataPtr quoteMint) 44
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr effTargetMint) (AccountView.keyPtr effTargetTokProg)) RErr.mintMismatch
        let targetMintLen ← AccountView.dataLen effTargetMint
        SolanaM.require (targetMintLen >= 82) Err.invalidAccountData
        if targetMintLen > 82 then
          SolanaM.require (targetMintLen >= 166) Err.invalidAccountData
          let tmData := AccountView.dataPtr effTargetMint
          SolanaM.require ((← loadU8 tmData 165) == 1) RErr.mintMismatch
          checkToken2022MintTlvLoop tmData 166 targetMintLen
        let targetDec ← loadU8 (AccountView.dataPtr effTargetMint) 44
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
        SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
        SolanaM.require ((← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
        let dData := AccountView.dataPtr dex
        let mData := AccountView.dataPtr mkt
        SolanaM.require (← pubkeyEq (AccountView.keyPtr dex) (mData + MktOff.dex)) RErr.dexMismatch
        SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteMint) (dData + DexOff.quoteMint)) RErr.mintMismatch
        SolanaM.require (← pubkeyEq (AccountView.keyPtr rewAuthPda) (mData + MktOff.rewardRecipient)) RErr.recipientBad
        checkInitializedTokAcc quoteVault quoteTokProg quoteMint rewAuthPda
        checkInitializedTokAcc targetEscrow effTargetTokProg effTargetMint rewAuthPda
        SolanaM.require ((← loadU64 (AccountView.dataPtr quoteVault) 64) == 0) RErr.vaultMismatch
        SolanaM.require ((← loadU64 (AccountView.dataPtr targetEscrow) 64) == 0) RErr.vaultMismatch
        SolanaM.require (!(← pubkeyEq (AccountView.keyPtr quoteVault) (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts
        let bump              ← loadU8  ix.ptr 1
        let burnMode          ← loadU8  ix.ptr 2
        let epochSlots        ← loadU64 ix.ptr 4
        let minBatchQuote     ← loadU64 ix.ptr 12
        let initReserveRateE6 ← loadU64 ix.ptr 20
        verifyRewAuthPda cfg rewAuthPda bump progId
        SolanaM.require (burnMode <= 1) RErr.badBurnMode
        if burnMode == 0 then
          SolanaM.require (!(← isNativeMint effTargetMint)) RErr.badBurnMode
          SolanaM.require ((← loadU32 (AccountView.dataPtr effTargetMint) 46) == 0) RErr.mintMismatch
        SolanaM.require (epochSlots >= MIN_EPOCH_SLOTS && epochSlots <= MAX_EPOCH_SLOTS) PErr.invalidParams
        SolanaM.require (minBatchQuote >= 1) PErr.invalidParams
        SolanaM.require (initReserveRateE6 >= MIN_RATE_E6 && initReserveRateE6 <= MAX_RATE_E6) PErr.invalidParams
        let cData := AccountView.dataPtr cfg
        zeroWords cData 0 (RewOff.size >>> 3)
        storeU32 cData RewOff.magic MAGIC_REWARD
        storeU8  cData RewOff.pdaBump bump
        storeU8  cData RewOff.burnMode burnMode
        storeU8  cData RewOff.quoteDecimals quoteDec
        storeU8  cData RewOff.targetDecimals targetDec
        pubkeyCopy (cData + RewOff.percProg)      (AccountView.keyPtr percProg)
        pubkeyCopy (cData + RewOff.dex)           (AccountView.keyPtr dex)
        pubkeyCopy (cData + RewOff.market)        (AccountView.keyPtr mkt)
        pubkeyCopy (cData + RewOff.quoteMint)     (AccountView.keyPtr quoteMint)
        pubkeyCopy (cData + RewOff.quoteVault)    (AccountView.keyPtr quoteVault)
        pubkeyCopy (cData + RewOff.targetMint)    (AccountView.keyPtr effTargetMint)
        pubkeyCopy (cData + RewOff.targetEscrow)  (AccountView.keyPtr targetEscrow)
        pubkeyCopy (cData + RewOff.targetTokProg) (AccountView.keyPtr effTargetTokProg)
        if burnMode == 1 then
          SolanaM.require (n >= 13) Err.notEnoughAccountKeys
          let burnSinkTok ← AccountView.nextCursor targetTokProg
          RewardModule.requireNonDup burnSinkTok
          checkInitializedTokAcc burnSinkTok effTargetTokProg effTargetMint rewAuthPda
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) (AccountView.keyPtr quoteVault))) PErr.aliasedAccounts
          pubkeyCopy (cData + RewOff.burnSinkTok) (AccountView.keyPtr burnSinkTok)
        storeU64 cData RewOff.epochSlots epochSlots
        storeU64 cData RewOff.minBatchQuote minBatchQuote
        storeU64 cData RewOff.reserveRateE6 initReserveRateE6
      ) s = .ok () s') :
    InitStamp s s' cfg dex mkt percProg rewAuthPda quoteMint ix := by
  replace h := peel_raw8 h
  replace h := peel_pure_let h
  let effTargetMint :=
    if s.readU8 targetMint == ABI.nonDupMarker then targetMint else quoteMint
  rcases (do_ite_ok_iff _ _ _ _ _ _).mp h with ⟨_, h⟩ | ⟨_, h⟩
  · have ⟨_, h⟩ := peel_req h
    exact from_tprog cfg percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg
      targetEscrow targetTokProg effTargetMint n progId ix s s' hSp hHi h
  · exact from_tprog cfg percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg
      targetEscrow targetTokProg effTargetMint n progId ix s s' hSp hHi h


/-- `handleInitReward` requires the config signer, pins the config to this program,
    a fresh zero magic, and genuine percolator dex/market authorities, then stamps
    `MAGIC_REWARD`, the reward-authority bump, and the perc/dex/market pubkeys, and
    leaves the six share and reward totals at zero. -/
theorem rewardModule_init_pins_authorities
    (input : Ptr) (s s' : SvmState)
    (hSp : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleInitReward input s = .ok () s') :
    ∃ (cfg dex mkt percProg rewAuthPda quoteMint : AccountView) (progId : Ptr) (ix : LeanSVM.ByteSlice),
      s.readU8 (cfg + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr cfg) = readPubkey s progId ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = RewOff.size ∧
      s.readU32 (AccountView.dataPtr cfg + 0) = 0 ∧
      InitStamp s s' cfg dex mkt percProg rewAuthPda quoteMint ix := by
  unfold handleInitReward at h
  obtain ⟨n, cfg, ix, progId, _, h⟩ := peel_parseIx h
  have ⟨_, h⟩ := peel_req h
  obtain ⟨_, _, h⟩ := peel_cursor h
  obtain ⟨percProg, _, h⟩ := peel_cursor h
  obtain ⟨dex, _, h⟩ := peel_cursor h
  obtain ⟨mkt, _, h⟩ := peel_cursor h
  obtain ⟨rewAuthPda, _, h⟩ := peel_cursor h
  obtain ⟨quoteMint, _, h⟩ := peel_cursor h
  obtain ⟨quoteVault, _, h⟩ := peel_cursor h
  obtain ⟨quoteTokProg, _, h⟩ := peel_cursor h
  obtain ⟨targetMint, _, h⟩ := peel_cursor h
  obtain ⟨targetEscrow, _, h⟩ := peel_cursor h
  obtain ⟨targetTokProg, _, h⟩ := peel_cursor h
  replace h := peel_nonDup h
  replace h := peel_nonDup h
  replace h := peel_nonDup h
  replace h := peel_nonDup h
  replace h := peel_nonDup h
  replace h := peel_nonDup h
  replace h := peel_nonDup h
  replace h := peel_nonDup h
  have ⟨hSig, h⟩ := peel_signer h
  replace h := peel_writable h
  have ⟨hOwn, h⟩ := peel_keyEq h
  replace h := peel_dataLen h
  have ⟨hLen, h⟩ := peel_req h
  replace h := peel_load32 h
  have ⟨hFresh, h⟩ := peel_req h
  have stamp := from_mint cfg percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg
    targetMint targetEscrow targetTokProg n progId ix s s' hSp hHi h
  exact ⟨cfg, dex, mkt, percProg, rewAuthPda, quoteMint, progId, ix,
    hSig, hOwn, beq_iff_eq.mp hLen, beq_iff_eq.mp hFresh, stamp⟩

#print axioms rewardModule_init_pins_authorities
#print axioms rewardModule_deposit_claim_conserved

end Percolator.Verify.TypedRewardModuleSpecs
