/-
  Percolator.Verify.T11InsuranceModule
  Formally verifies `Percolator.InsuranceModule` (`insurance_module.so`) and proves the
  headline unconditional worst-case LP cash-floor trace theorem across arbitrary interleaved
  Core + InsuranceModule transitions (deposits, donations, panic withdrawals, bounded
  `maxFrontBps` fronting, senior repayments, and terminal bankruptcy `ResolveMarket`).

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat/recDepth bumps, 0 warnings.
-/
import Percolator.Verify.Assumptions
import Percolator.InsuranceModule

namespace Percolator.Verify.T11

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Input
open Percolator Percolator.InsuranceModule Percolator.Verify

/-! ### Section 1: `DoStep` Peeling & SHA-256 PDA Verification Helpers -/

/-- Pointer range `[p, p + len)` resides in Agave account/input memory (`≥ STACK_MEM_HI`) without 64-bit wrap. -/
def inAccMem (p : Ptr) (len : Nat) : Prop :=
  STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + len < 2 ^ 64

private theorem inAccMem_sub {p off : UInt64} {len w : Nat}
    (hM : inAccMem p len) (hFit : off.toNat + w ≤ len) : inAccMem (p + off) w := by
  have hAdd := u64_add_toNat_noWrap (a := p) (b := off) (by have := hM.2; omega)
  exact ⟨by have := hM.1; omega, by have := hM.2; omega⟩

private theorem peel_parseIx {β : Type} {input : Ptr} {f : _ → SolanaM β} {r : β} {s s' : SvmState}
    (h : (parseIxOnly input >>= f) s = .ok r s') :
    ∃ n acc0 ix progId, parseIxOnly input s = .ok (n, acc0, ix, progId) s ∧ f (n, acc0, ix, progId) s = .ok r s' := by
  rcases (do_bind_pure_ok_iff (PureM.parseIxOnly input) f r s s').mp h with ⟨⟨n, a, ix, p⟩, h1, k1⟩; exact ⟨n, a, ix, p, h1, k1⟩

private theorem peel_cursor {β : Type} {a : AccountView} {f : AccountView → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.nextCursor a >>= f) s = .ok r s') : ∃ a', AccountView.nextCursor a s = .ok a' s ∧ f a' s = .ok r s' :=
  (do_bind_pure_ok_iff (PureM.nextCursor a) f r s s').mp h

private theorem peel_req {β : Type} {c : Bool} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (SolanaM.require c err >>= f) s = .ok r s') : c = true ∧ f () s = .ok r s' := (do_require_bind_ok c err f r s s').mp h

private theorem peel_load8 {β : Type} {b o : UInt64} {f : UInt8 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU8 b o >>= f) s = .ok r s') : f (s.readU8 (b + o)) s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases do_readU8_ok h1 with ⟨rfl, rfl⟩; exact k1

private theorem peel_load32 {β : Type} {b o : UInt64} {f : UInt32 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU32 b o >>= f) s = .ok r s') : f (s.readU32 (b + o)) s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases do_readU32_ok h1 with ⟨rfl, rfl⟩; exact k1

private theorem peel_load64 {β : Type} {b o : UInt64} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU64 b o >>= f) s = .ok r s') : f (s.readU64 (b + o)) s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases do_readU64_ok h1 with ⟨rfl, rfl⟩; exact k1

private theorem peel_raw64 {β : Type} {p : Ptr} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (rawLoadU64 p >>= f) s = .ok r s') : f (s.readU64 p) s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases do_rawReadU64_ok h1 with ⟨rfl, rfl⟩; exact k1

private theorem peel_nonDup {β : Type} {a : AccountView} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (InsuranceModule.requireNonDup a >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩
  rcases (AccountView.requireNonDup_ok_iff a PErr.aliasedAccounts _ _).mp h1 with ⟨_, rfl⟩; exact k1

private theorem peel_signer {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.isSigner a >>= fun b => SolanaM.require b err >>= f) s = .ok r s') :
    s.readU8 (a + ABI.accIsSignerOffset) ≠ 0 ∧ f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩
  simp only [AccountView.isSigner, bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; have ⟨hb, k2⟩ := peel_req k1; exact ⟨bne_iff_ne.mp hb, k2⟩

private theorem peel_notSigner {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.isSigner a >>= fun b => SolanaM.require (!b) err >>= f) s = .ok r s') :
    s.readU8 (a + ABI.accIsSignerOffset) = 0 ∧ f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩
  simp only [AccountView.isSigner, bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; have ⟨hb, k2⟩ := peel_req k1; exact ⟨by simpa using hb, k2⟩

private theorem peel_writable {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.isWritable a >>= fun b => SolanaM.require b err >>= f) s = .ok r s') :
    s.readU8 (a + ABI.accIsWritableOffset) ≠ 0 ∧ f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩
  simp only [AccountView.isWritable, bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; have ⟨hb, k2⟩ := peel_req k1; exact ⟨bne_iff_ne.mp hb, k2⟩

private theorem peel_keyEq {β : Type} {a b err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (pubkeyEq a b >>= fun eq => SolanaM.require eq err >>= f) s = .ok r s') :
    readPubkey s a = readPubkey s b ∧ f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases (pubkeyEq_ok_iff ..).mp h1 with ⟨rfl, rfl⟩
  have ⟨heq, k2⟩ := peel_req k1; exact ⟨of_decide_eq_true heq, k2⟩

private theorem peel_checkInsPool {β : Type} {pool : AccountView} {progId : Ptr} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkInsPool pool progId >>= f) s = .ok r s') :
    accOwner s pool = readPubkey s progId ∧ InsPoolOff.size.toNat ≤ (s.readU64 (pool + ABI.accDataLenOffset)).toNat ∧
    s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧ f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩; unfold checkInsPool AccountView.dataLen at h1
  have ⟨hOwn, h1⟩ := peel_keyEq h1; have ⟨hLenB, h1⟩ := peel_req (peel_raw64 h1)
  rcases (do_bind_ok_iff ..).mp h1 with ⟨_, _, hm, hr⟩
  rcases do_readU32_ok hm with ⟨rfl, rfl⟩; rcases (do_require_ok_iff ..).mp hr with ⟨hMagB, rfl⟩
  exact ⟨hOwn, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLenB), beq_iff_eq.mp hMagB, k1⟩

private theorem peel_store8 {β : Type} {b o : UInt64} {v : UInt8} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (storeU8 b o v >>= f) s = .ok r s') : f () (s.writeU8 (b + o) v) = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩; rw [storeU8_ok_iff] at h1; subst h1; exact k1

private theorem peel_store32 {β : Type} {b o : UInt64} {v : UInt32} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (storeU32 b o v >>= f) s = .ok r s') : f () (s.writeU32 (b + o) v) = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩; rw [storeU32_ok_iff] at h1; subst h1; exact k1

private theorem peel_store64 {β : Type} {b o v : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (storeU64 b o v >>= f) s = .ok r s') : f () (s.writeU64 (b + o) v) = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩; rw [storeU64_ok_iff] at h1; subst h1; exact k1

private theorem ins_getClockSlot_eq (r : UInt64) (s s' : SvmState)
    (h : InsuranceModule.getClockSlot s = .ok r s') : LeanSVM.getClockSlot s = .ok r s' := by
  unfold InsuranceModule.getClockSlot at h; unfold LeanSVM.getClockSlot LeanSVM.getClock
  simp only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] at h ⊢; exact h

private theorem pubkeyCopy_stackSp (dst src : Ptr) (s s' : SvmState) (h : pubkeyCopy dst src s = .ok () s') : s'.stackSp = s.stackSp := by
  unfold pubkeyCopy at h; simp only [bind_ok_iff, rawLoadU64_ok_iff, rawStoreU64_ok_iff] at h
  rcases h with ⟨_, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, rfl⟩; rfl

private theorem zeroWords_stackSp (base off nWords : UInt64) (s s' : SvmState)
    (h : LeanSVM.CPI.zeroWords base off nWords s = .ok () s') : s'.stackSp = s.stackSp := by
  suffices ∀ n : Nat, ∀ (o nw : UInt64), nw.toNat = n →
      ∀ s s', LeanSVM.CPI.zeroWords base o nw s = .ok () s' → s'.stackSp = s.stackSp from this nWords.toNat off nWords rfl s s' h
  intro n; induction n with
  | zero =>
    intro o nw hnw s s' hok; have h0 : nw = 0 := UInt64.toNat_inj.mp hnw; subst h0
    unfold LeanSVM.CPI.zeroWords at hok; simp only [beq_self_eq_true, ↓reduceDIte, pure_ok_iff] at hok; exact congrArg SvmState.stackSp hok.2
  | succ k ih =>
    intro o nw hnw s s' hok; have hne : ¬ (nw == 0) = true := fun h0 => by have := beq_iff_eq.mp h0; subst this; simp at hnw
    unfold LeanSVM.CPI.zeroWords at hok; simp only [hne] at hok; have h1 : (1 : UInt64).toNat = 1 := rfl
    exact ih (o + 8) (nw - 1) (by rw [u64_sub_toNat_noWrap (by omega), h1]; omega) (s.writeU64 (base + o) 0) s' (peel_store64 hok)

private theorem byte_of_u32 (b0 b1 b2 b3 : UInt8) :
    let v : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    v.toUInt8 = b0 ∧ (v >>> 8).toUInt8 = b1 ∧ (v >>> 16).toUInt8 = b2 ∧ (v >>> 24).toUInt8 = b3 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 8 + i < 24 by omega, show 8 + i < 32 by omega, show ¬ (8 + i < 8) by omega]
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega, show 16 + i < 24 by omega, show 16 + i < 32 by omega,
          BitVec.getLsbD_of_ge b0.toBitVec (16 + i) (by omega), BitVec.getLsbD_of_ge b1.toBitVec (16 + i - 8) (by omega)]
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega, show 24 + i < 32 by omega,
          BitVec.getLsbD_of_ge b0.toBitVec (24 + i) (by omega), BitVec.getLsbD_of_ge b1.toBitVec (24 + i - 8) (by omega),
          BitVec.getLsbD_of_ge b2.toBitVec (24 + i - 16) (by omega)]

private theorem u32_of_u64 (lo hi : UInt32) :
    let v : UInt64 := lo.toUInt64 ||| (hi.toUInt64 <<< 32)
    v.toUInt32 = lo ∧ (v >>> 32).toUInt32 = hi := by
  dsimp only; refine ⟨?_, ?_⟩
  · apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i h; simp [h]
  · apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i h; simp [h, show ¬ (32 + i < 32) by omega, show 32 + i < 64 by omega]

private theorem u64_toUInt8_shift (v : UInt64) :
    v.toUInt8 = v.toUInt32.toUInt8 ∧ (v >>> 8).toUInt8 = (v.toUInt32 >>> 8).toUInt8 ∧
    (v >>> 16).toUInt8 = (v.toUInt32 >>> 16).toUInt8 ∧ (v >>> 24).toUInt8 = (v.toUInt32 >>> 24).toUInt8 ∧
    (v >>> 32).toUInt8 = (v >>> 32).toUInt32.toUInt8 ∧ (v >>> 40).toUInt8 = ((v >>> 32).toUInt32 >>> 8).toUInt8 ∧
    (v >>> 48).toUInt8 = ((v >>> 32).toUInt32 >>> 16).toUInt8 ∧ (v >>> 56).toUInt8 = ((v >>> 32).toUInt32 >>> 24).toUInt8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 32 by omega, show 16 + i < 32 by omega, show 24 + i < 32 by omega,
          show 32 + (8 + i) = 40 + i by omega, show 32 + (16 + i) = 48 + i by omega, show 32 + (24 + i) = 56 + i by omega])

private theorem readBytes_4_eq_u32ToLeBytes (s : SvmState) (p : UInt64) : s.readBytes p 4 = u32ToLeBytes (s.readU32 p) := by
  have hb := byte_of_u32 (s.mem p) (s.mem (p + 1)) (s.mem (p + 2)) (s.mem (p + 3))
  simp only [SvmState.readBytes, SvmState.readU8, u32ToLeBytes, SvmState.readU32, u64_add_assoc]; rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]; rfl

private theorem readBytes_8_eq_u64ToLeBytes (s : SvmState) (p : UInt64) : s.readBytes p 8 = u64ToLeBytes (s.readU64 p) := by
  have h32 := u32_of_u64 (s.readU32 p) (s.readU32 (p + 4)); have hs := u64_toUInt8_shift (s.readU64 p)
  have hbL := byte_of_u32 (s.mem p) (s.mem (p + 1)) (s.mem (p + 2)) (s.mem (p + 3))
  have hbH := byte_of_u32 (s.mem (p + 4)) (s.mem (p + 5)) (s.mem (p + 6)) (s.mem (p + 7))
  simp only [SvmState.readBytes, SvmState.readU8, u64ToLeBytes, u64_add_assoc]
  rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2,
      show s.readU64 p = (s.readU32 p).toUInt64 ||| ((s.readU32 (p + 4)).toUInt64 <<< 32) from rfl, h32.1, h32.2]
  simp only [SvmState.readU32, u64_add_assoc, show (4 : UInt64) + 1 = 5 from rfl,
    show (4 : UInt64) + 2 = 6 from rfl, show (4 : UInt64) + 3 = 7 from rfl] at hbL hbH ⊢
  rw [hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, hbH.1, hbH.2.1, hbH.2.2.1, hbH.2.2.2]; rfl

private theorem readBytes_add (s : SvmState) (p : UInt64) :
    ∀ n m : Nat, s.readBytes p (n + m) = s.readBytes p n ++ s.readBytes (p + UInt64.ofNat n) m
  | 0, m => by simp [SvmState.readBytes]
  | n + 1, m => by
    rw [show n + 1 + m = (n + m) + 1 by omega]; simp only [SvmState.readBytes, List.cons_append, readBytes_add s (p + 1) n m]
    congr 2; rw [u64_add_assoc]; congr 1; apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat']; omega

private theorem readBytes_32_eq_pubkeyToBytes (s : SvmState) (p : UInt64) : s.readBytes p 32 = pubkeyToBytes (readPubkey s p) := by
  have h1 := readBytes_add s p 8 24; have h2 := readBytes_add s (p + 8) 8 16; have h3 := readBytes_add s (p + 16) 8 8
  simp only [show (8 : Nat) + 24 = 32 from rfl, show (8 : Nat) + 16 = 24 from rfl, show (8 : Nat) + 8 = 16 from rfl,
    show UInt64.ofNat 8 = 8 from rfl, u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl, show (16 : UInt64) + 8 = 24 from rfl] at h1 h2 h3
  rw [h1, h2, h3, readBytes_8_eq_u64ToLeBytes, readBytes_8_eq_u64ToLeBytes, readBytes_8_eq_u64ToLeBytes, readBytes_8_eq_u64ToLeBytes]
  simp only [pubkeyToBytes, readPubkey, List.append_assoc]

private theorem readBytes_eq_of_memEq {s1 s2 : SvmState} :
    ∀ (n : Nat) (p : UInt64), p.toNat + n ≤ 2 ^ 64 →
    (∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + n → s1.mem x = s2.mem x) → s1.readBytes p n = s2.readBytes p n
  | 0, _, _, _ => rfl
  | 1, p, _, hEq => by simp [SvmState.readBytes, SvmState.readU8, hEq p (Nat.le_refl _) (by omega)]
  | k + 2, p, hNW, hEq => by
    simp only [SvmState.readBytes, SvmState.readU8]; rw [hEq p (Nat.le_refl _) (by omega)]; congr 1
    have hP1 : (p + 1).toNat = p.toNat + 1 := by rw [u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)]; rfl
    exact readBytes_eq_of_memEq (k + 1) (p + 1) (by omega) (fun x hLo hHi => hEq x (by omega) (by omega))

private def pdaSeedSt (s : SvmState) (buf : UInt64) (bump : UInt8) : SvmState :=
  ((((({ s with stackSp := buf }.writeU64 (buf + 0) TAG_INS_POOL).writeU8 (buf + 8) bump).writeU64
    (buf + 16) 0x446d6172676f7250).writeU64 (buf + 24) 0x6441646576697265).writeU32 (buf + 32) 0x73657264).writeU8 (buf + 36) 0x73

private def pdaVecSt (sA : SvmState) (buf mktKeyPtr progId : UInt64) : SvmState :=
  ((((((((((sA.writeU64 (buf + 40 + 0) buf).writeU64 (buf + 40 + 8) 8).writeU64 (buf + 40 + 16) mktKeyPtr).writeU64
    (buf + 40 + 24) 32).writeU64 (buf + 40 + 32) (buf + 8)).writeU64 (buf + 40 + 40) 1).writeU64
    (buf + 40 + 48) progId).writeU64 (buf + 40 + 56) 32).writeU64 (buf + 40 + 64) (buf + 16)).writeU64 (buf + 40 + 72) 21)

private theorem buf_add_eq {buf : UInt64} (hBufHi : buf.toNat + 160 ≤ STACK_MEM_HI.toNat)
    (k : UInt64) (kn : Nat) (hk : k.toNat = kn) (hle : kn ≤ 160) : (buf + k).toNat = buf.toNat + kn := by
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  rw [u64_add_toNat_noWrap (by omega), hk]

private theorem mem_w64_b {s : SvmState} {buf x v k : UInt64} {kn : Nat} (hB : buf.toNat + 160 ≤ STACK_MEM_HI.toNat)
    (hk : k.toNat = kn) (hle : kn + 8 ≤ 160) (hO : x.toNat < buf.toNat + kn ∨ buf.toNat + kn + 8 ≤ x.toNat) :
    (s.writeU64 (buf + k) v).mem x = s.mem x := by
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hP := buf_add_eq hB k kn hk (by omega)
  exact mem_writeU64_outside_span s _ x v (by omega) (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)

private theorem mem_w32_b {s : SvmState} {buf x k : UInt64} {v : UInt32} {kn : Nat} (hB : buf.toNat + 160 ≤ STACK_MEM_HI.toNat)
    (hk : k.toNat = kn) (hle : kn + 4 ≤ 160) (hO : x.toNat < buf.toNat + kn ∨ buf.toNat + kn + 4 ≤ x.toNat) :
    (s.writeU32 (buf + k) v).mem x = s.mem x := by
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hP := buf_add_eq hB k kn hk (by omega)
  exact mem_writeU32_outside s _ x v (by omega) (by unfold inSpan; have : (4 : UInt64).toNat = 4 := rfl; omega)

private theorem mem_w8_b {s : SvmState} {buf x k : UInt64} {v : UInt8} {kn : Nat} (hB : buf.toNat + 160 ≤ STACK_MEM_HI.toNat)
    (hk : k.toNat = kn) (hle : kn ≤ 160) (hNe : x.toNat ≠ buf.toNat + kn) : (s.writeU8 (buf + k) v).mem x = s.mem x := by
  have hP := buf_add_eq hB k kn hk hle; exact mem_writeU8_ne s _ x v (fun heq => hNe (by rw [← hP, heq]))

private theorem pdaVecSt_eq_flat (sA : SvmState) (buf mktKeyPtr progId : UInt64) :
    pdaVecSt sA buf mktKeyPtr progId =
    ((((((((((sA.writeU64 (buf + 40) buf).writeU64 (buf + 48) 8).writeU64 (buf + 56) mktKeyPtr).writeU64
      (buf + 64) 32).writeU64 (buf + 72) (buf + 8)).writeU64 (buf + 80) 1).writeU64
      (buf + 88) progId).writeU64 (buf + 96) 32).writeU64 (buf + 104) (buf + 16)).writeU64 (buf + 112) 21) := by
  unfold pdaVecSt; simp only [u64_add_assoc, show (40 : UInt64) + 0 = 40 from rfl, show (40 : UInt64) + 8 = 48 from rfl,
    show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 24 = 64 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
    show (40 : UInt64) + 40 = 80 from rfl, show (40 : UInt64) + 48 = 88 from rfl, show (40 : UInt64) + 56 = 96 from rfl,
    show (40 : UInt64) + 64 = 104 from rfl, show (40 : UInt64) + 72 = 112 from rfl]

private theorem pdaVecSt_mem_outside (sA : SvmState) (buf mktKeyPtr progId x : UInt64)
    (hB : buf.toNat + 160 ≤ STACK_MEM_HI.toNat) (hx : x.toNat < buf.toNat + 40 ∨ buf.toNat + 120 ≤ x.toNat) :
    (pdaVecSt sA buf mktKeyPtr progId).mem x = sA.mem x := by
  rw [pdaVecSt_eq_flat, mem_w64_b hB (kn := 112) rfl (by decide) (by omega), mem_w64_b hB (kn := 104) rfl (by decide) (by omega),
      mem_w64_b hB (kn := 96) rfl (by decide) (by omega), mem_w64_b hB (kn := 88) rfl (by decide) (by omega),
      mem_w64_b hB (kn := 80) rfl (by decide) (by omega), mem_w64_b hB (kn := 72) rfl (by decide) (by omega),
      mem_w64_b hB (kn := 64) rfl (by decide) (by omega), mem_w64_b hB (kn := 56) rfl (by decide) (by omega),
      mem_w64_b hB (kn := 48) rfl (by decide) (by omega), mem_w64_b hB (kn := 40) rfl (by decide) (by omega)]

private theorem pdaSeedSt_mem_outside (s : SvmState) (buf : UInt64) (bump : UInt8) (x : UInt64)
    (hB : buf.toNat + 160 ≤ STACK_MEM_HI.toNat) (hx : STACK_MEM_HI.toNat ≤ x.toNat) :
    (pdaSeedSt s buf bump).mem x = s.mem x := by
  unfold pdaSeedSt; rw [mem_w8_b hB (kn := 36) rfl (by decide) (by omega), mem_w32_b hB (kn := 32) rfl (by decide) (by omega),
      mem_w64_b hB (kn := 24) rfl (by decide) (by omega), mem_w64_b hB (kn := 16) rfl (by decide) (by omega),
      mem_w8_b hB (kn := 8) rfl (by decide) (by omega), mem_w64_b hB (kn := 0) rfl (by decide) (by omega)]

private theorem pdaVecSt_readSliceVec (s : SvmState) (buf mktKeyPtr progId : UInt64) (bump : UInt8)
    (hB : buf.toNat + 160 ≤ STACK_MEM_HI.toNat) (hMktMem : inAccMem mktKeyPtr 32) (hProgMem : inAccMem progId 32) :
    (pdaVecSt (pdaSeedSt s buf bump) buf mktKeyPtr progId).readSliceVec (buf + 40) 5 =
      (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (readPubkey s mktKeyPtr) ++ [bump]) ++
      pubkeyToBytes (readPubkey s progId) ++ pdaMarkerBytes := by
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hRd64 : ∀ (st : SvmState) (k1 k2 v : UInt64), k1.toNat + 8 ≤ 160 → k2.toNat + 8 ≤ 160 →
      (k1.toNat + 8 ≤ k2.toNat ∨ k2.toNat + 8 ≤ k1.toNat) → (st.writeU64 (buf + k1) v).readU64 (buf + k2) = st.readU64 (buf + k2) :=
    fun st k1 k2 v hk1 hk2 hD => by
      have h1 := buf_add_eq hB k1 k1.toNat rfl (by omega); have h2 := buf_add_eq hB k2 k2.toNat rfl (by omega)
      refine readU64_writeU64_disjoint_span st _ _ v (by omega) (by omega) ?_; unfold spansDisjoint; have : (8 : UInt64).toNat = 8 := rfl; omega
  have hV : let sW := pdaVecSt (pdaSeedSt s buf bump) buf mktKeyPtr progId
      sW.readU64 (buf + 40) = buf ∧ sW.readU64 (buf + 48) = 8 ∧ sW.readU64 (buf + 56) = mktKeyPtr ∧ sW.readU64 (buf + 64) = 32 ∧
      sW.readU64 (buf + 72) = buf + 8 ∧ sW.readU64 (buf + 80) = 1 ∧ sW.readU64 (buf + 88) = progId ∧
      sW.readU64 (buf + 96) = 32 ∧ sW.readU64 (buf + 104) = buf + 16 ∧ sW.readU64 (buf + 112) = 21 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      rw [pdaVecSt_eq_flat]; repeat rw [hRd64 _ _ _ _ (by decide) (by decide) (by decide)]
      exact SvmState.readU64_writeU64_same _ _ _)
  have hWOut : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → (pdaVecSt (pdaSeedSt s buf bump) buf mktKeyPtr progId).mem x = s.mem x :=
    fun x hx => by rw [pdaVecSt_mem_outside _ _ _ _ x hB (Or.inr (by omega)), pdaSeedSt_mem_outside s buf bump x hB hx]
  have hSl0 : (pdaVecSt (pdaSeedSt s buf bump) buf mktKeyPtr progId).readBytes buf 8 = u64ToLeBytes TAG_INS_POOL := by
    rw [readBytes_eq_of_memEq 8 buf (by omega) (fun x _ hH => pdaVecSt_mem_outside _ _ _ _ x hB (Or.inl (by omega))),
        readBytes_8_eq_u64ToLeBytes]; congr 1; unfold pdaSeedSt
    rw [readU64_eq_of_memEqRange (s2 := { s with stackSp := buf }.writeU64 (buf + 0) TAG_INS_POOL) (by omega) (fun x hx => by
          unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
          rw [mem_w8_b hB (kn := 36) rfl (by decide) (by omega), mem_w32_b hB (kn := 32) rfl (by decide) (by omega),
              mem_w64_b hB (kn := 24) rfl (by decide) (by omega), mem_w64_b hB (kn := 16) rfl (by decide) (by omega),
              mem_w8_b hB (kn := 8) rfl (by decide) (by omega)]), u64_add_0, SvmState.readU64_writeU64_same]
  have hSl1 : (pdaVecSt (pdaSeedSt s buf bump) buf mktKeyPtr progId).readBytes mktKeyPtr 32 = pubkeyToBytes (readPubkey s mktKeyPtr) := by
    rw [readBytes_eq_of_memEq 32 _ (Nat.le_of_lt hMktMem.2) (fun x hL _ => hWOut x (by have := hMktMem.1; omega)), readBytes_32_eq_pubkeyToBytes]
  have hSl2 : (pdaVecSt (pdaSeedSt s buf bump) buf mktKeyPtr progId).readBytes (buf + 8) 1 = [bump] := by
    have h8 := buf_add_eq hB 8 8 rfl (by decide); simp only [SvmState.readBytes, SvmState.readU8]
    rw [pdaVecSt_mem_outside _ _ _ _ (buf + 8) hB (Or.inl (by omega))]; unfold pdaSeedSt
    rw [mem_w8_b hB (kn := 36) rfl (by decide) (by omega), mem_w32_b hB (kn := 32) rfl (by decide) (by omega),
        mem_w64_b hB (kn := 24) rfl (by decide) (by omega), mem_w64_b hB (kn := 16) rfl (by decide) (by omega), mem_writeU8_same]
  have hSl3 : (pdaVecSt (pdaSeedSt s buf bump) buf mktKeyPtr progId).readBytes progId 32 = pubkeyToBytes (readPubkey s progId) := by
    rw [readBytes_eq_of_memEq 32 _ (Nat.le_of_lt hProgMem.2) (fun x hL _ => hWOut x (by have := hProgMem.1; omega)), readBytes_32_eq_pubkeyToBytes]
  have hSl4 : (pdaVecSt (pdaSeedSt s buf bump) buf mktKeyPtr progId).readBytes (buf + 16) 21 = pdaMarkerBytes := by
    have h16 := buf_add_eq hB 16 16 rfl (by decide); have h24 := buf_add_eq hB 24 24 rfl (by decide); have h32 := buf_add_eq hB 32 32 rfl (by decide)
    rw [readBytes_eq_of_memEq 21 _ (by omega) (fun x _ hH => pdaVecSt_mem_outside _ _ _ _ x hB (Or.inl (by omega)))]
    have hSp1 := readBytes_add (pdaSeedSt s buf bump) (buf + 16) 8 13
    have hSp2 := readBytes_add (pdaSeedSt s buf bump) (buf + 24) 8 5; have hSp3 := readBytes_add (pdaSeedSt s buf bump) (buf + 32) 4 1
    simp only [show (8 : Nat) + 13 = 21 from rfl, show (8 : Nat) + 5 = 13 from rfl, show (4 : Nat) + 1 = 5 from rfl,
      show UInt64.ofNat 8 = 8 from rfl, show UInt64.ofNat 4 = 4 from rfl, u64_add_assoc,
      show (16 : UInt64) + 8 = 24 from rfl, show (24 : UInt64) + 8 = 32 from rfl, show (32 : UInt64) + 4 = 36 from rfl] at hSp1 hSp2 hSp3
    rw [hSp1, hSp2, hSp3, readBytes_8_eq_u64ToLeBytes, readBytes_8_eq_u64ToLeBytes, readBytes_4_eq_u32ToLeBytes]
    have hM0 : (pdaSeedSt s buf bump).readU64 (buf + 16) = 0x446d6172676f7250 := by
      unfold pdaSeedSt; rw [readU64_eq_of_memEqRange (s2 := (({ s with stackSp := buf }.writeU64 (buf + 0) TAG_INS_POOL).writeU8 (buf + 8) bump).writeU64 (buf + 16) 0x446d6172676f7250) (by omega)
        (fun x hx => by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; rw [mem_w8_b hB (kn := 36) rfl (by decide) (by omega), mem_w32_b hB (kn := 32) rfl (by decide) (by omega), mem_w64_b hB (kn := 24) rfl (by decide) (by omega)]), SvmState.readU64_writeU64_same]
    have hM1 : (pdaSeedSt s buf bump).readU64 (buf + 24) = 0x6441646576697265 := by
      unfold pdaSeedSt; rw [readU64_eq_of_memEqRange (s2 := ((({ s with stackSp := buf }.writeU64 (buf + 0) TAG_INS_POOL).writeU8 (buf + 8) bump).writeU64 (buf + 16) 0x446d6172676f7250).writeU64 (buf + 24) 0x6441646576697265) (by omega)
        (fun x hx => by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; rw [mem_w8_b hB (kn := 36) rfl (by decide) (by omega), mem_w32_b hB (kn := 32) rfl (by decide) (by omega)]), SvmState.readU64_writeU64_same]
    have hM2 : (pdaSeedSt s buf bump).readU32 (buf + 32) = 0x73657264 := by
      unfold pdaSeedSt; rw [readU32_eq_of_memEqRange (s2 := (((({ s with stackSp := buf }.writeU64 (buf + 0) TAG_INS_POOL).writeU8 (buf + 8) bump).writeU64 (buf + 16) 0x446d6172676f7250).writeU64 (buf + 24) 0x6441646576697265).writeU32 (buf + 32) 0x73657264) (by omega)
        (fun x hx => by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; exact mem_w8_b hB (kn := 36) rfl (by decide) (by omega)), readU32_writeU32_same]
    have hM3 : (pdaSeedSt s buf bump).readBytes (buf + 36) 1 = [0x73] := by simp only [SvmState.readBytes, SvmState.readU8, pdaSeedSt, mem_writeU8_same]
    have hMk : u64ToLeBytes 0x446d6172676f7250 ++ u64ToLeBytes 0x6441646576697265 ++ u32ToLeBytes 0x73657264 ++ [0x73] = pdaMarkerBytes := by decide
    rw [hM0, hM1, hM2, hM3]; simpa [List.append_assoc] using hMk
  simp only [SvmState.readSliceVec, u64_add_assoc, show (40 : UInt64) + 8 = 48 from rfl, show (40 : UInt64) + 16 = 56 from rfl,
    show (56 : UInt64) + 8 = 64 from rfl, show (56 : UInt64) + 16 = 72 from rfl, show (72 : UInt64) + 8 = 80 from rfl,
    show (72 : UInt64) + 16 = 88 from rfl, show (88 : UInt64) + 8 = 96 from rfl, show (88 : UInt64) + 16 = 104 from rfl,
    show (104 : UInt64) + 8 = 112 from rfl, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2.1,
    hV.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.2,
    show (8 : UInt64).toNat = 8 from rfl, show (32 : UInt64).toNat = 32 from rfl, show (1 : UInt64).toNat = 1 from rfl,
    show (21 : UInt64).toNat = 21 from rfl, hSl0, hSl1, hSl2, hSl3, hSl4, List.append_nil, List.append_assoc]

private theorem verifyInsPoolPda_ok {pool mkt : AccountView} {bump : UInt8} {progId : Ptr} {s s' : SvmState}
    (hSpLo : 160 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : verifyInsPoolPda pool mkt bump progId s = .ok () s') :
    s.readU8 (pool + ABI.accIsSignerOffset) = 0 ∧ memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
    (inAccMem (AccountView.keyPtr pool) 32 → inAccMem (AccountView.keyPtr mkt) 32 → inAccMem progId 32 →
     pdaDerive (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (accKey s mkt) ++ [bump])
       (pubkeyToBytes (readPubkey s progId)) = pubkeyToBytes (accKey s pool)) := by
  unfold verifyInsPoolPda at h; have ⟨hNotSig, h⟩ := peel_notSigner h
  rcases (do_bind_ok_iff ..).mp h with ⟨buf, s0, hAl, h⟩; rcases (stackAlloc_ok_iff 160 buf s s0).mp hAl with ⟨hBufEq, hs0Eq⟩
  have h160 : ((160 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 160 := by decide
  rw [h160] at hBufEq; subst hs0Eq
  have hBufNat : buf.toNat = s.stackSp.toNat - 160 := by rw [hBufEq, u64_sub_toNat_noWrap (by have : (160 : UInt64).toNat = 160 := rfl; omega)]; rfl
  have hBufHi : buf.toNat + 160 ≤ STACK_MEM_HI.toNat := by omega
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  replace h := peel_store64 h; replace h := peel_store8 h; replace h := peel_store64 h; replace h := peel_store64 h
  replace h := peel_store32 h; replace h := peel_store8 h; replace h := peel_store64 h; replace h := peel_store64 h
  replace h := peel_store64 h; replace h := peel_store64 h; replace h := peel_store64 h; replace h := peel_store64 h
  replace h := peel_store64 h; replace h := peel_store64 h; replace h := peel_store64 h; replace h := peel_store64 h
  rcases (do_bind_ok_iff (sysSha256 (buf + 40) 5 (buf + 120)) _ () _ s').mp h with ⟨rc, s2, hSha, h⟩
  change sysSha256 (buf + 40) 5 (buf + 120) (pdaVecSt (pdaSeedSt s buf bump) buf (AccountView.keyPtr mkt) progId) = .ok rc s2 at hSha
  have h120 := buf_add_eq hBufHi 120 120 rfl (by decide); have h40 := buf_add_eq hBufHi 40 40 rfl (by decide)
  have hOutNe : buf + 120 ≠ 0 := fun h0 => by have := congrArg UInt64.toNat h0; rw [h120] at this; change buf.toNat + 120 = 0 at this; omega
  have hVecNe : buf + 40 ≠ 0 := fun h0 => by have := congrArg UInt64.toNat h0; rw [h40] at this; change buf.toNat + 40 = 0 at this; omega
  have ⟨s2', hSha', hDig, hShaOut⟩ := (sysSha256_spec (buf + 40) 5 (buf + 120)
    (pdaVecSt (pdaSeedSt s buf bump) buf (AccountView.keyPtr mkt) progId)).2 hOutNe (Or.inr hVecNe) (by decide) (by omega)
  rw [hSha'] at hSha; cases hSha; have ⟨_, h⟩ := peel_req h
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, hEqM, hReqM⟩; rcases (pubkeyEq_ok_iff ..).mp hEqM with ⟨rfl, rfl⟩
  rcases (do_require_ok_iff ..).mp hReqM with ⟨hPkB, rfl⟩
  have hOutAll : memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := fun x hx => by
    have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt hx
    rw [hShaOut x (Or.inr (by omega)), pdaVecSt_mem_outside _ _ _ _ x hBufHi (Or.inr (by omega)), pdaSeedSt_mem_outside s buf bump x hBufHi hGe]
  refine ⟨hNotSig, hOutAll, fun hPoolMem hMktMem hProgMem => ?_⟩
  have hPoolKeyPres : accKey s' pool = accKey s pool :=
    readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt hPoolMem.2) hOutAll (fun x hx => by unfold inSpan at hx; have := hPoolMem.1; omega)
  have hVecBytes := pdaVecSt_readSliceVec s buf (AccountView.keyPtr mkt) progId bump hBufHi hMktMem hProgMem
  unfold pdaDerive
  change Sha256.hash ((u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (readPubkey s (AccountView.keyPtr mkt)) ++ [bump]) ++
    pubkeyToBytes (readPubkey s progId) ++ pdaMarkerBytes) = pubkeyToBytes (accKey s pool)
  rw [← hVecBytes, show (5 : Nat) = (5 : UInt64).toNat from rfl, ← hDig, readBytes_32_eq_pubkeyToBytes, of_decide_eq_true hPkB]
  exact congrArg pubkeyToBytes hPoolKeyPres

/-! ### Section 2: Compiled Handler Security Specs on `Percolator.InsuranceModule` -/

/-- **T11A (`compiled_initPool_checks`)**:
    Every succeeding `handleInitPool` verifies `parseStrict5`, `pool` writable & owned by `progId` &
    fresh (`magic = 0`) & non-signer (`isSigner = 0`), exact SHA-256 PDA `pdaDerive ... = pool.key`,
    and genuine Core `mkt`/`dex` with `mkt.insuranceAuth = pool.key` and `dex.quoteMint = quoteMint.key`. -/
theorem compiled_initPool_checks {input : Ptr} {s s' : SvmState}
    (hSpLo : 160 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleInitPool input s = .ok () s') :
    ∃ (pool mkt dex quoteMint percProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict5 input PErr.aliasedAccounts s = .ok (pool, mkt, dex, quoteMint, percProg, ix, progId) s ∧
      10 ≤ ix.len.toNat ∧ s.readU8 (pool + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s pool = readPubkey s progId ∧ InsPoolOff.size.toNat ≤ (s.readU64 (pool + ABI.accDataLenOffset)).toNat ∧
      s.readU32 (AccountView.dataPtr pool + 0) = 0 ∧ s.readU8 (pool + ABI.accIsSignerOffset) = 0 ∧
      (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem mkt (88 + MktOff.size.toNat) →
       inAccMem dex (88 + DexOff.size.toNat) → inAccMem quoteMint 88 → inAccMem percProg 88 → inAccMem progId 32 →
       let bump := s.readU8 (ix.ptr + 1)
       pdaDerive (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (accKey s mkt) ++ [bump])
         (pubkeyToBytes (readPubkey s progId)) = pubkeyToBytes (accKey s pool) ∧
       accOwner s mkt = accKey s percProg ∧ s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
       readPubkey s (AccountView.dataPtr mkt + MktOff.dex) = accKey s dex ∧
       readPubkey s (AccountView.dataPtr mkt + MktOff.insuranceAuth) = accKey s pool ∧
       accOwner s dex = accKey s percProg ∧ s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX ∧
       readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) = accKey s quoteMint) := by
  unfold InsuranceModule.handleInitPool at h
  rcases (do_bind_pure_ok_iff (PureM.parseStrict5 input PErr.aliasedAccounts) _ _ s s').mp h with
    ⟨⟨pool, mkt, dex, quoteMint, percProg, ix, progId⟩, hP5, h⟩
  have ⟨hIxLenB, h⟩ := peel_req h; have ⟨hPoolWrt, h⟩ := peel_writable h; have ⟨hPoolOwn, h⟩ := peel_keyEq h
  unfold AccountView.dataLen at h; have ⟨hPoolLenB, h⟩ := peel_req (peel_raw64 h); have ⟨hMag0B, h⟩ := peel_req (peel_load32 h)
  replace h := peel_load8 h; replace h := peel_load64 h
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s1, hPda, h⟩; have ⟨hNotSig, hS1Out, hPdaDer⟩ := verifyInsPoolPda_ok hSpLo hSpHi hPda
  have ⟨hMktOwn1, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_req (peel_raw64 h); have ⟨hMktMag1B, h⟩ := peel_req (peel_load32 h)
  have ⟨hMktDex1, h⟩ := peel_keyEq h; have ⟨hMktAuth1, h⟩ := peel_keyEq h
  have ⟨hDexOwn1, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_req (peel_raw64 h)
  have ⟨hDexMag1B, h⟩ := peel_req (peel_load32 h); have ⟨hDexMint1, _⟩ := peel_keyEq h
  refine ⟨pool, mkt, dex, quoteMint, percProg, ix, progId, hP5, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIxLenB),
    hPoolWrt, hPoolOwn, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hPoolLenB), beq_iff_eq.mp hMag0B, hNotSig,
    fun hPlM hMkM hDxM hQmM hPpM hPrM => ?_⟩
  have hPkEq : ∀ {p : Ptr}, inAccMem p 32 → readPubkey s1 p = readPubkey s p := fun hM =>
    readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt hM.2) hS1Out (fun x hx => by unfold inSpan at hx; have := hM.1; omega)
  have hU32Eq : ∀ {p : Ptr}, inAccMem p 4 → s1.readU32 p = s.readU32 p := fun hM =>
    readU32_eq_of_mem_eq_outside (Nat.le_of_lt hM.2) hS1Out (fun x hx => by unfold inSpan at hx; have := hM.1; omega)
  have hPlKey : inAccMem (AccountView.keyPtr pool) 32 := inAccMem_sub hPlM (by decide)
  have hMkKey : inAccMem (AccountView.keyPtr mkt) 32 := inAccMem_sub hMkM (by decide)
  have hDxKey : inAccMem (AccountView.keyPtr dex) 32 := inAccMem_sub hDxM (by decide)
  have hQmKey : inAccMem (AccountView.keyPtr quoteMint) 32 := inAccMem_sub hQmM (by decide)
  have hPpKey : inAccMem (AccountView.keyPtr percProg) 32 := inAccMem_sub hPpM (by decide)
  have hMkDat : inAccMem (AccountView.dataPtr mkt) MktOff.size.toNat := inAccMem_sub hMkM (by decide)
  have hDxDat : inAccMem (AccountView.dataPtr dex) DexOff.size.toNat := inAccMem_sub hDxM (by decide)
  have hMkOwn : inAccMem (AccountView.ownerPtr mkt) 32 := inAccMem_sub hMkM (by decide)
  have hDxOwn : inAccMem (AccountView.ownerPtr dex) 32 := inAccMem_sub hDxM (by decide)
  refine ⟨hPdaDer hPlKey hMkKey hPrM, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [accOwner, accKey, hPkEq hMkOwn, hPkEq hPpKey] using hMktOwn1
  · have hM := hU32Eq (inAccMem_sub (off := MktOff.magic) hMkDat (by decide)); simpa [hM] using beq_iff_eq.mp hMktMag1B
  · have hD := hPkEq (inAccMem_sub (off := MktOff.dex) hMkDat (by decide)); simpa [accKey, hD, hPkEq hDxKey] using hMktDex1
  · have hA := hPkEq (inAccMem_sub (off := MktOff.insuranceAuth) hMkDat (by decide)); simpa [accKey, hA, hPkEq hPlKey] using hMktAuth1
  · simpa [accOwner, accKey, hPkEq hDxOwn, hPkEq hPpKey] using hDexOwn1
  · have hM := hU32Eq (inAccMem_sub (off := DexOff.magic) hDxDat (by decide)); simpa [hM] using beq_iff_eq.mp hDexMag1B
  · have hQ := hPkEq (inAccMem_sub (off := DexOff.quoteMint) hDxDat (by decide)); simpa [accKey, hQ, hPkEq hQmKey] using hDexMint1

/-- **T11B (`compiled_deposit_pricing_and_cpi`)**:
    Every succeeding `handleDeposit` verifies `owner` signer, `amount > 0`, live `pool`, `mkt` pinned
    to `pool.market`/`pool.percolatorProg`, combined NAV `I + F`, first-deposit dead-share lock
    (`amount > 1_000`, `minted = amount - 1_000`, `newTotSh = I + F + amount`), and subsequent floor
    pricing `minted = floor(amount * totSh / (I + F)) > 0` (`newTotSh = totSh + minted`) even when `F > 0`. -/
theorem compiled_deposit_pricing_and_cpi {input : Ptr} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 8)
    (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (minted newTotSh : UInt64),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok srcTok s ∧ AccountView.nextCursor srcTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s pool = readPubkey s progId ∧ s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
      accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      accOwner s mkt = accKey s percProg ∧ s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      0 < (s.readU64 (ix.ptr + 1)).toNat ∧
      (let amount := s.readU64 (ix.ptr + 1)
       let ins := s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)
       let fronted := s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)
       ins.toNat + fronted.toNat < 2 ^ 64 ∧
       ((AccountView.dataPtr receipt).toNat + InsRecOff.size.toNat ≤ 2 ^ 64 →
        (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ 2 ^ 64 →
        spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
        let totSh := s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)
        let nav := ins.toNat + fronted.toNat
        (totSh = 0 ∧ DEAD_INS_SHARES.toNat < amount.toNat ∧ minted.toNat = amount.toNat - DEAD_INS_SHARES.toNat ∧
          newTotSh.toNat = nav + amount.toNat ∧ DEAD_INS_SHARES.toNat + minted.toNat ≤ newTotSh.toNat) ∨
        (0 < totSh.toNat ∧ 0 < nav ∧ 0 < minted.toNat ∧
          minted.toNat = (amount.toNat * totSh.toNat) / nav ∧ newTotSh.toNat = totSh.toNat + minted.toNat))) := by
  unfold InsuranceModule.handleDeposit at h
  obtain ⟨n, pool, ix, progId, h0, h⟩ := peel_parseIx h
  have ⟨hNIxB, h⟩ := peel_req h; have ⟨hNB, hIxB⟩ := (Bool.and_eq_true _ _).mp hNIxB
  obtain ⟨receipt, h1, h⟩ := peel_cursor h; obtain ⟨owner, h2, h⟩ := peel_cursor h; obtain ⟨dex, h3, h⟩ := peel_cursor h
  obtain ⟨mkt, h4, h⟩ := peel_cursor h; obtain ⟨srcTok, h5, h⟩ := peel_cursor h; obtain ⟨mint, h6, h⟩ := peel_cursor h
  obtain ⟨vaultPda, h7, h⟩ := peel_cursor h; obtain ⟨tokProg, h8, h⟩ := peel_cursor h; obtain ⟨percProg, h9, h⟩ := peel_cursor h
  replace h := peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <|
    peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup h
  have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h; have ⟨hOwnSig, h⟩ := peel_signer h
  have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h
  have ⟨hPoolOwn, _, hPoolMag, h⟩ := peel_checkInsPool h
  rcases (do_bind_pure_ok_iff (PureM.checkTokenProg tokProg) _ _ s s').mp h with ⟨⟨⟩, _, h⟩
  have ⟨hAmtPosB, h⟩ := peel_req (peel_load64 h)
  have ⟨hPP, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h; have ⟨hMk, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h; have ⟨hMkOwn, h⟩ := peel_keyEq h
  unfold AccountView.dataLen at h; have ⟨_, h⟩ := peel_req (peel_raw64 h)
  have ⟨hMkMagB, h⟩ := peel_req (peel_load32 h); have ⟨_, h⟩ := peel_req (peel_load8 h)
  replace h := peel_load64 h; replace h := peel_load64 h
  rcases (do_bind_ok_iff ..).mp h with ⟨nav, sNav, hNav, h⟩
  rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hNav with ⟨hNavNW, rfl, hNavNat, hNavSt⟩; subst sNav
  have ⟨_, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_req (peel_raw64 h); replace h := peel_load32 h
  let amount := s.readU64 (ix.ptr + 1); let ins := s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)
  let fronted := s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)
  have hPostRec : ∃ (s1 : SvmState) (minted newTotSh : UInt64),
      ((AccountView.dataPtr receipt).toNat + InsRecOff.size.toNat ≤ 2 ^ 64 →
        memEqOutside s1.mem s.mem (inSpan (AccountView.dataPtr receipt) InsRecOff.size)) ∧
      (let totSh := s1.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares); let navN := ins.toNat + fronted.toNat
       (totSh = 0 ∧ DEAD_INS_SHARES.toNat < amount.toNat ∧ minted.toNat = amount.toNat - DEAD_INS_SHARES.toNat ∧
         newTotSh.toNat = navN + amount.toNat ∧ DEAD_INS_SHARES.toNat + minted.toNat ≤ newTotSh.toNat) ∨
       (0 < totSh.toNat ∧ 0 < navN ∧ 0 < minted.toNat ∧
         minted.toNat = (amount.toNat * totSh.toNat) / navN ∧ newTotSh.toNat = totSh.toNat + minted.toNat)) := by
    by_cases hR0 : (s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) == 0) = true
    · simp only [hR0, ↓reduceIte] at h
      rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, sZ, hZ, h⟩
      have hSpZ := zeroWords_stackSp (AccountView.dataPtr receipt) 0 (InsRecOff.size >>> 3) s sZ hZ
      replace h := peel_store32 h
      rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, sP1, hPk1, h⟩; rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, sP2, hPk2, h⟩
      have hOut1 : (AccountView.dataPtr receipt).toNat + InsRecOff.size.toNat ≤ 2 ^ 64 →
          memEqOutside sP2.mem s.mem (inSpan (AccountView.dataPtr receipt) InsRecOff.size) := fun hRNW => by
        have hSzEq : (InsRecOff.size >>> 3).toNat * 8 = InsRecOff.size.toNat := by decide
        have hW0 : memEqOutside sZ.mem s.mem (inSpan (AccountView.dataPtr receipt) InsRecOff.size) :=
          memEqOutside_weaken (WritesWithin.zeroWords (AccountView.dataPtr receipt) 0 (InsRecOff.size >>> 3)
            (by rw [u64_add_0, hSzEq]; exact hRNW) (by decide) s () sZ hZ)
            (fun x hx => by unfold inSpanNat at hx; unfold inSpan; rw [u64_add_0, hSzEq] at hx; exact hx)
        have hW1 : memEqOutside (sZ.writeU32 (AccountView.dataPtr receipt + InsRecOff.magic) MAGIC_INS_RECPT).mem sZ.mem
            (inSpan (AccountView.dataPtr receipt) InsRecOff.size) := fun x hx =>
          mem_writeU32_outside sZ _ x _ (by rw [show InsRecOff.magic = 0 from rfl, u64_add_0]; have : InsRecOff.size.toNat = 88 := rfl; omega)
            (fun hin => hx (inSpan_mono (by rw [show InsRecOff.magic = 0 from rfl, u64_add_0]; omega)
              (by rw [show InsRecOff.magic = 0 from rfl, u64_add_0]; have : (4 : UInt64).toNat = 4 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) hin))
        have hW2 : memEqOutside sP1.mem _ (inSpan (AccountView.dataPtr receipt) InsRecOff.size) := memEqOutside_weaken
          (WritesWithin.pubkeyCopy _ _ (by rw [u64_add_toNat_noWrap (by have : InsRecOff.pool.toNat = 16 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega)]; have : InsRecOff.pool.toNat = 16 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) _ () sP1 hPk1)
          (fun x hin => inSpan_sub_offset (by have : InsRecOff.pool.toNat = 16 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) (by decide) hin)
        have hW3 : memEqOutside sP2.mem sP1.mem (inSpan (AccountView.dataPtr receipt) InsRecOff.size) := memEqOutside_weaken
          (WritesWithin.pubkeyCopy _ _ (by rw [u64_add_toNat_noWrap (by have : InsRecOff.owner.toNat = 48 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega)]; have : InsRecOff.owner.toNat = 48 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) sP1 () sP2 hPk2)
          (fun x hin => inSpan_sub_offset (by have : InsRecOff.owner.toNat = 48 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) (by decide) hin)
        exact memEqOutside_trans hW3 (memEqOutside_trans hW2 (memEqOutside_trans hW1 hW0))
      replace h := peel_load64 h
      by_cases hT0 : (sP2.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) == 0) = true
      · simp only [hT0, ↓reduceIte] at h; have ⟨hGtDeadB, h⟩ := peel_req h
        rcases (do_bind_ok_iff ..).mp h with ⟨nT, _, hAdd, _⟩; rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, hNTNat, _⟩
        have hGtDead : DEAD_INS_SHARES.toNat < amount.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hGtDeadB)
        have hSub : (amount - DEAD_INS_SHARES).toNat = amount.toNat - DEAD_INS_SHARES.toNat := u64_sub_toNat_noWrap (by omega)
        have hNTEq : nT.toNat = ins.toNat + fronted.toNat + amount.toNat := by rw [hNTNat, show (ins + fronted).toNat = ins.toNat + fronted.toNat from hNavNat]
        exact ⟨sP2, amount - DEAD_INS_SHARES, nT, hOut1, Or.inl ⟨beq_iff_eq.mp hT0, hGtDead, hSub, hNTEq, by omega⟩⟩
      · simp only [hT0, Bool.false_eq_true, ↓reduceIte] at h
        have hTPos : 0 < (sP2.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat := by
          cases hN : (sP2.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat with
          | zero => have h0' : sP2.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = 0 := UInt64.toNat_inj.mp (hN.trans (rfl : (0 : UInt64).toNat = 0).symm); rw [h0'] at hT0; simp at hT0
          | succ _ => exact Nat.succ_pos _
        have ⟨hNavPosB, h⟩ := peel_req h; rcases (do_bind_ok_iff ..).mp h with ⟨m, sM, hMD, h⟩
        have hSpP2 : sP2.stackSp = s.stackSp := (pubkeyCopy_stackSp _ _ sP1 sP2 hPk2).trans ((pubkeyCopy_stackSp _ _ _ sP1 hPk1).trans hSpZ)
        have ⟨_, hMEq, _, _, _, _, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ m sP2 sM ⟨by rw [hSpP2]; exact hSp.1, by rw [hSpP2]; exact hSp.2⟩ hMD
        have ⟨hMPosB, h⟩ := peel_req h; rcases (do_bind_ok_iff ..).mp h with ⟨nT, _, hAdd, _⟩
        rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, hNTNat, _⟩
        have hNavPos : 0 < ins.toNat + fronted.toNat := by have hLt := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hNavPosB); rw [show (ins + fronted).toNat = ins.toNat + fronted.toNat from hNavNat] at hLt; exact hLt
        exact ⟨sP2, m, nT, hOut1, Or.inr ⟨hTPos, hNavPos, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hMPosB),
          by rw [hMEq, MathSpecs.floorMulDiv, show (ins + fronted).toNat = ins.toNat + fronted.toNat from hNavNat], hNTNat⟩⟩
    · simp only [hR0, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨_, h⟩ := peel_req h; have ⟨_, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h; replace h := peel_load64 h
      by_cases hT0 : (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) == 0) = true
      · simp only [hT0, ↓reduceIte] at h; have ⟨hGtDeadB, h⟩ := peel_req h
        rcases (do_bind_ok_iff ..).mp h with ⟨nT, _, hAdd, _⟩; rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, hNTNat, _⟩
        have hGtDead : DEAD_INS_SHARES.toNat < amount.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hGtDeadB)
        have hSub : (amount - DEAD_INS_SHARES).toNat = amount.toNat - DEAD_INS_SHARES.toNat := u64_sub_toNat_noWrap (by omega)
        have hNTEq : nT.toNat = ins.toNat + fronted.toNat + amount.toNat := by rw [hNTNat, show (ins + fronted).toNat = ins.toNat + fronted.toNat from hNavNat]
        exact ⟨s, amount - DEAD_INS_SHARES, nT, fun _ => memEqOutside_refl s.mem _, Or.inl ⟨beq_iff_eq.mp hT0, hGtDead, hSub, hNTEq, by omega⟩⟩
      · simp only [hT0, Bool.false_eq_true, ↓reduceIte] at h
        have hTPos : 0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat := by
          cases hN : (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat with
          | zero => have h0' : s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = 0 := UInt64.toNat_inj.mp (hN.trans (rfl : (0 : UInt64).toNat = 0).symm); rw [h0'] at hT0; simp at hT0
          | succ _ => exact Nat.succ_pos _
        have ⟨hNavPosB, h⟩ := peel_req h; rcases (do_bind_ok_iff ..).mp h with ⟨m, sM, hMD, h⟩
        have ⟨_, hMEq, _, _, _, _, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ m s sM hSp hMD
        have ⟨hMPosB, h⟩ := peel_req h; rcases (do_bind_ok_iff ..).mp h with ⟨nT, _, hAdd, _⟩
        rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, hNTNat, _⟩
        have hNavPos : 0 < ins.toNat + fronted.toNat := by have hLt := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hNavPosB); rw [show (ins + fronted).toNat = ins.toNat + fronted.toNat from hNavNat] at hLt; exact hLt
        exact ⟨s, m, nT, fun _ => memEqOutside_refl s.mem _, Or.inr ⟨hTPos, hNavPos, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hMPosB),
          by rw [hMEq, MathSpecs.floorMulDiv, show (ins + fronted).toNat = ins.toNat + fronted.toNat from hNavNat], hNTNat⟩⟩
  rcases hPostRec with ⟨s1, minted, newTotSh, hS1Out, hMRes⟩
  refine ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, minted, newTotSh, h0,
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNB), UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIxB),
    h1, h2, h3, h4, h5, h6, h7, h8, h9, hOwnSig, hPoolOwn, hPoolMag, hPP, hMk, hMkOwn, beq_iff_eq.mp hMkMagB,
    UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAmtPosB), hNavNW, fun hRNW hPNW hDisj => ?_⟩
  have hTotEq : s1.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) :=
    readU64_eq_of_mem_eq_outside hPNW (hS1Out hRNW) (fun x hx => not_inSpan_of_spansDisjoint hDisj hx)
  simpa [amount, ins, fronted, hTotEq] using hMRes

/-- **T11C (`compiled_withdraw_cash_only_and_auth`)**:
    Every succeeding `handleWithdraw` verifies `owner` signer, `receipt.owner = owner.key`,
    `receipt.pool = pool.key`, `0 < burnShares ≤ curSh ≤ totSh`, cooldown when `cooldownSlots > 0`,
    and cash-only pro-rata payout `payout = floor(burnShares * I / totSh) ≤ I` (even when `F > 0`
    and even on 100% receipt burn since `DEAD_INS_SHARES = 1_000` keeps `totSh' ≥ 1_000`). -/
theorem compiled_withdraw_cash_only_and_auth {input : Ptr} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (ins payout : UInt64),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s pool = readPubkey s progId ∧ s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
      accOwner s receipt = readPubkey s progId ∧ s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (let burnShares := s.readU64 (ix.ptr + 1)
       let curSh := s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)
       let totSh := s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)
       let cd := s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)
       0 < burnShares.toNat ∧ burnShares.toNat ≤ curSh.toNat ∧ curSh.toNat ≤ totSh.toNat ∧
       (inAccMem receipt (88 + InsRecOff.size.toNat) → cd.toNat > 0 →
        ((s.readU32 (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket)).toUInt64 <<< 4).toNat + cd.toNat ≤ s.slot.toNat) ∧
       payout.toNat = (burnShares.toNat * ins.toNat) / totSh.toNat ∧ payout.toNat ≤ ins.toNat ∧
       (curSh.toNat + DEAD_INS_SHARES.toNat ≤ totSh.toNat → DEAD_INS_SHARES.toNat ≤ totSh.toNat - burnShares.toNat)) := by
  unfold InsuranceModule.handleWithdraw at h
  obtain ⟨n, pool, ix, progId, h0, h⟩ := peel_parseIx h
  have ⟨hNIxB, h⟩ := peel_req h; have ⟨hNB, hIxB⟩ := (Bool.and_eq_true _ _).mp hNIxB
  obtain ⟨receipt, h1, h⟩ := peel_cursor h; obtain ⟨owner, h2, h⟩ := peel_cursor h; obtain ⟨dex, h3, h⟩ := peel_cursor h
  obtain ⟨mkt, h4, h⟩ := peel_cursor h; obtain ⟨destTok, h5, h⟩ := peel_cursor h; obtain ⟨mint, h6, h⟩ := peel_cursor h
  obtain ⟨vaultPda, h7, h⟩ := peel_cursor h; obtain ⟨tokProg, h8, h⟩ := peel_cursor h; obtain ⟨percProg, h9, h⟩ := peel_cursor h
  replace h := peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <|
    peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup h
  have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h; have ⟨hOwnSig, h⟩ := peel_signer h
  have ⟨hPoolOwn, _, hPoolMag, h⟩ := peel_checkInsPool h
  have ⟨_, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h
  have ⟨hRecOwn, h⟩ := peel_keyEq h; unfold AccountView.dataLen at h; have ⟨_, h⟩ := peel_req (peel_raw64 h)
  have ⟨hRecMagB, h⟩ := peel_req (peel_load32 h); have ⟨hRecPool, h⟩ := peel_keyEq h; have ⟨hRecUser, h⟩ := peel_keyEq h
  have ⟨hBurnPosB, h⟩ := peel_req (peel_load64 h); replace h := peel_load64 h; replace h := peel_load64 h
  have ⟨hCurLeTotB, h⟩ := peel_req h; have ⟨hBurnLeCurB, h⟩ := peel_req h; have ⟨_, h⟩ := peel_req h; replace h := peel_load64 h
  have hPostCd : ∃ (s1 : SvmState) (ins payout : UInt64) (s3 : SvmState), MathSpecs.StackRoom s1 8 ∧
      (inAccMem receipt (88 + InsRecOff.size.toNat) → (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat > 0 →
       ((s.readU32 (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket)).toUInt64 <<< 4).toNat +
         (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat ≤ s.slot.toNat) ∧
      Math.mulDiv64 (s.readU64 (ix.ptr + 1)) ins (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)) s1 = .ok payout s3 := by
    have hPeelIns : ∀ (s1 : SvmState) (cont : UInt64 → SolanaM Unit),
        (do let b1 ← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)
            let b2 ← rawLoadU64 (mkt + ABI.accDataLenOffset); let b3 ← loadU32 (AccountView.dataPtr mkt) MktOff.magic
            if (b1 && decide (b2 ≥ MktOff.size) && b3 == MAGIC_MARKET) = true
            then loadU64 (AccountView.dataPtr mkt) MktOff.insurance >>= cont else pure 0 >>= cont) s1 = .ok () s' →
        ∃ ins, cont ins s1 = .ok () s' := by
      intro s1 cont k
      rcases (do_bind_ok_iff ..).mp k with ⟨_, sA, hB1, k⟩; rcases (pubkeyEq_ok_iff ..).mp hB1 with ⟨rfl, hEqA⟩; subst sA
      replace k := peel_raw64 k; replace k := peel_load32 k
      by_cases hMktLive : (decide (readPubkey s1 (AccountView.ownerPtr mkt) = readPubkey s1 (AccountView.keyPtr percProg)) &&
          decide (s1.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size) && (s1.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET)) = true
      · simp only [hMktLive, ↓reduceIte] at k; exact ⟨_, peel_load64 k⟩
      · simp only [hMktLive] at k; rcases (do_bind_ok_iff ..).mp k with ⟨_, sB, hP0, k⟩
        rcases (do_pure_ok_iff ..).mp hP0 with ⟨rfl, hEqB⟩; subst sB; exact ⟨0, k⟩
    by_cases hCdPos : s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) > 0
    · simp only [hCdPos, ↓reduceIte] at h; rcases (do_bind_ok_iff ..).mp h with ⟨curSlot, sC, hClk, h⟩
      have ⟨hSlotEq, _, hSpC, hClkOut, _⟩ := do_getSlot_ok (by omega) hSpHi (ins_getClockSlot_eq curSlot s sC hClk)
      subst hSlotEq; replace h := peel_load32 h; rcases (do_bind_ok_iff ..).mp h with ⟨unlockSlot, sU, hAdd, h⟩
      rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, hUnlNat, hEqU⟩; subst sU
      have ⟨hGeB, h⟩ := peel_req h; have h40 : (40 : UInt64).toNat = 40 := rfl
      have hSpCNat : sC.stackSp.toNat = s.stackSp.toNat - 40 := by rw [hSpC, u64_sub_toNat_noWrap (by omega), h40]
      obtain ⟨ins, hK⟩ := hPeelIns sC _ h; rcases (do_bind_ok_iff ..).mp hK with ⟨payout, s3, hMD, _⟩
      refine ⟨sC, ins, payout, s3, ⟨by omega, by omega⟩, fun hRecM _ => ?_, hMD⟩
      have hBktMem : inAccMem (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket) 4 :=
        inAccMem_sub (off := InsRecOff.lastDepositBucket) (inAccMem_sub (off := 88) (w := InsRecOff.size.toNat) hRecM (by decide)) (by decide)
      have hBktEq : sC.readU32 (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket) = s.readU32 (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket) :=
        readU32_eq_of_mem_eq_outside (Nat.le_of_lt hBktMem.2) hClkOut (fun x hx => by unfold inSpan at hx; have := hBktMem.1; omega)
      have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGeB); rw [hUnlNat, hBktEq] at hGe; exact hGe
    · simp only [hCdPos, ↓reduceIte] at h; obtain ⟨ins, hK⟩ := hPeelIns s _ h; rcases (do_bind_ok_iff ..).mp hK with ⟨payout, s3, hMD, _⟩
      exact ⟨s, ins, payout, s3, ⟨by omega, hSpHi⟩, fun _ hGt => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hGt) hCdPos, hMD⟩
  rcases hPostCd with ⟨s1, ins, payout, s3, hS1Sp, hCdOk, hMD⟩
  have ⟨hTotPos, hPayEq, _, _, _, _, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ payout s1 s3 hS1Sp hMD
  have hBurnPos := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hBurnPosB)
  have hCurLeTot := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hCurLeTotB)
  have hBurnLeCur := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hBurnLeCurB)
  have hPayLe : payout.toNat ≤ ins.toNat := by
    rw [hPayEq, MathSpecs.floorMulDiv]; exact SharePool.redemptionOf_le_nav _ _ _ hTotPos (Nat.le_trans hBurnLeCur hCurLeTot)
  refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, ins, payout, h0,
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNB), UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIxB),
    h1, h2, h3, h4, h5, h6, h7, h8, h9, hOwnSig, hPoolOwn, hPoolMag, hRecOwn, beq_iff_eq.mp hRecMagB, hRecPool, hRecUser,
    hBurnPos, hBurnLeCur, hCurLeTot, hCdOk, hPayEq, hPayLe, fun hDead => by omega⟩

/-- **T11D (`compiled_closeReceipt_auth`)**:
    Every succeeding `handleCloseReceipt` verifies `owner` signed, `receipt.owner = owner.key`,
    `receipt.shares = 0`, and permanently stamps `MAGIC_CLOSED` ("DEAD") into `receipt.magic`. -/
theorem compiled_closeReceipt_auth {input : Ptr} {s s' : SvmState}
    (h : InsuranceModule.handleCloseReceipt input s = .ok () s') :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ accOwner s receipt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = 0 ∧
      ((AccountView.dataPtr receipt).toNat + InsRecOff.size.toNat ≤ 2 ^ 64 →
       (owner + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 → (receipt + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 →
       spansDisjoint (owner + ABI.accLamportsOffset) 8 (AccountView.dataPtr receipt + InsRecOff.magic) 4 →
       spansDisjoint (receipt + ABI.accLamportsOffset) 8 (AccountView.dataPtr receipt + InsRecOff.magic) 4 →
       s'.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_CLOSED) := by
  unfold InsuranceModule.handleCloseReceipt at h
  rcases (do_bind_pure_ok_iff (PureM.parseStrict2 input PErr.aliasedAccounts) _ _ s s').mp h with ⟨⟨receipt, owner, ix, progId⟩, hP2, h⟩
  have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h; have ⟨hOwnSig, h⟩ := peel_signer h; have ⟨hRecOwn, h⟩ := peel_keyEq h
  unfold AccountView.dataLen at h; have ⟨_, h⟩ := peel_req (peel_raw64 h); have ⟨hRecMagB, h⟩ := peel_req (peel_load32 h)
  have ⟨hRecUser, h⟩ := peel_keyEq h; have ⟨hSh0B, h⟩ := peel_req (peel_load64 h)
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, sZ, _, h⟩; replace h := peel_store32 h
  unfold AccountView.lamports AccountView.setLamports at h; replace h := peel_raw64 h; replace h := peel_raw64 h
  rcases (do_bind_ok_iff ..).mp h with ⟨sumLam, _, hAdd, h⟩; rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, _, rfl⟩
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, hSetOwn, h⟩; rw [rawStoreU64_ok_iff] at hSetOwn; subst hSetOwn
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, hSetRec, hLog⟩; rw [rawStoreU64_ok_iff] at hSetRec; subst hSetRec
  unfold log64 sysLog64 at hLog; injection hLog with _ hs'; subst hs'
  refine ⟨receipt, owner, ix, progId, hP2, hOwnSig, hRecOwn, beq_iff_eq.mp hRecMagB, hRecUser, beq_iff_eq.mp hSh0B,
    fun hRNW hONW hRLNW hDisjO hDisjR => ?_⟩
  have hMNW : (AccountView.dataPtr receipt + InsRecOff.magic).toNat + 4 ≤ 2 ^ 64 := by
    rw [show InsRecOff.magic = 0 from rfl, u64_add_0]; have : InsRecOff.size.toNat = 88 := rfl; omega
  let s0 := sZ.writeU32 (AccountView.dataPtr receipt + InsRecOff.magic) MAGIC_CLOSED
  let s1 := s0.writeU64 (owner + ABI.accLamportsOffset) sumLam
  let s2 := s1.writeU64 (receipt + ABI.accLamportsOffset) 0
  have h1 : s2.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = s1.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) :=
    readU32_eq_of_mem_eq_outside hMNW (fun x hx => mem_writeU64_outside_span s1 _ x 0 hRLNW hx) (fun x hx => not_inSpan_of_spansDisjoint hDisjR hx)
  have h2 : s1.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = s0.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) :=
    readU32_eq_of_mem_eq_outside hMNW (fun x hx => mem_writeU64_outside_span s0 _ x sumLam hONW hx) (fun x hx => not_inSpan_of_spansDisjoint hDisjO hx)
  show s2.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_CLOSED; rw [h1, h2, readU32_writeU32_same]

/-- **T11E (`compiled_deadOp_rejects`)**:
    In `InsuranceModule.dispatch`, EVERY opcode `op ≥ 4` unconditionally fails. -/
theorem compiled_deadOp_rejects {input : Ptr} {s s1 s' : SvmState}
    {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1) (hDead : 4 ≤ (s.readU8 ix.ptr).toNat) :
    InsuranceModule.dispatch input s ≠ .ok () s' ∧
    (1 ≤ ix.len.toNat → InsuranceModule.dispatch input s = .err PErr.invalidInstruction s) := by
  have hs1 : s1 = s := PureM.parseIxOnly input s _ s1 hParse; subst s1
  have hNe : ∀ c : UInt8, c.toNat < 4 → (s.readU8 ix.ptr == c) = false := fun c hc => by
    rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at hDead; omega
  have hErr : 1 ≤ ix.len.toNat → InsuranceModule.dispatch input s = .err PErr.invalidInstruction s := fun hLen => by
    unfold InsuranceModule.dispatch
    have hBind : ∀ {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {st st1 : SvmState},
        m st = .ok a st1 → (m >>= f) st = f a st1 := fun hm => by change SolanaM.bind _ _ _ = _; unfold SolanaM.bind; rw [hm]
    rw [hBind hParse]; dsimp only
    have hGe : decide (ix.len ≥ 1) = true := decide_eq_true ((UInt64.le_iff_toNat_le (a := 1)).mpr hLen)
    rw [hBind (require_succeeds _ _ s hGe)]
    have hLd : loadU8 ix.ptr 0 s = .ok (s.readU8 ix.ptr) s := by unfold loadU8; rw [u64_add_0]; rfl
    rw [hBind hLd, hNe 0 (by decide), hNe 1 (by decide), hNe 2 (by decide), hNe 3 (by decide)]; rfl
  refine ⟨?_, hErr⟩
  by_cases hLen : 1 ≤ ix.len.toNat
  · rw [hErr hLen]; intro h; cases h
  · intro hOk; unfold InsuranceModule.dispatch at hOk
    obtain ⟨_, _, ix', _, hP, hOk⟩ := peel_parseIx hOk; rw [hParse] at hP; cases hP
    exact hLen (UInt64.le_iff_toNat_le.mp (of_decide_eq_true (peel_req hOk).1))

/-! ### Section 3: Pure Share-Pool & Fronting Economic Theorems -/

/-- **T11F (`deposit_at_combined_nav_preserves_both`)**:
    Depositing `amt` at combined NAV `I + F > 0` (`S > 0`) keeps BOTH `(I + F) / S` and cash floor `I / S` non-decreasing. -/
theorem deposit_at_combined_nav_preserves_both (I F S amt : Nat) (hNav : 0 < I + F) (hS : 0 < S) :
    let minted := (amt * S) / (I + F)
    (I + F) * (S + minted) ≤ (I + F + amt) * S ∧ I * (S + minted) ≤ (I + amt) * S := by
  dsimp only
  have hComb : (I + F) * (S + (amt * S) / (I + F)) ≤ (I + F + amt) * S := SharePool.mint_nav_monotone amt S (I + F) hS hNav
  have hCash : I * (S + (amt * S) / (I + F)) ≤ (I + amt) * S := by
    have hMul : ((amt * S) / (I + F)) * (I + F) ≤ amt * S := SharePool.sharesOf_mul_le amt S (I + F)
    have hLe : I * ((amt * S) / (I + F)) ≤ (I + F) * ((amt * S) / (I + F)) := Nat.mul_le_mul_right _ (Nat.le_add_right I F)
    rw [Nat.mul_comm (I + F)] at hLe; rw [Nat.mul_add, Nat.add_mul]; omega
  exact ⟨hComb, hCash⟩

/-- **T11G (`withdraw_cash_only_preserves_both`)**:
    Cash-only exit burning `b ≤ S` (`0 < S`) pays `payout ≤ I`, keeps cash floor `I / S` non-decreasing,
    and keeps combined NAV `(I + F) / S` non-decreasing (strictly increasing whenever `0 < F` and `0 < b`). -/
theorem withdraw_cash_only_preserves_both (I F S b : Nat) (hS : 0 < S) (hLe : b ≤ S) :
    let payout := (b * I) / S
    payout ≤ I ∧ I * (S - b) ≤ (I - payout) * S ∧
    (I + F) * (S - b) ≤ (I - payout + F) * S ∧ (0 < F → 0 < b → (I + F) * (S - b) < (I - payout + F) * S) := by
  dsimp only
  have hPayLe : (b * I) / S ≤ I := SharePool.redemptionOf_le_nav b S I hS hLe
  have hCash : I * (S - b) ≤ (I - (b * I) / S) * S := SharePool.burn_nav_monotone b S I hLe hS
  have hFLe : F * (S - b) ≤ F * S := Nat.mul_le_mul_left F (Nat.sub_le S b)
  refine ⟨hPayLe, hCash, by rw [Nat.add_mul, Nat.add_mul]; omega, fun hF hB => ?_⟩
  have hFLt : F * (S - b) < F * S := Nat.mul_lt_mul_of_pos_left (by omega) hF; rw [Nat.add_mul, Nat.add_mul]; omega

/-- **T11H (`deposit_withdraw_no_roundtrip_profit`)**:
    Depositing `amt` at `I + F` and immediately withdrawing `minted` shares at cash `I + amt` yields `≤ amt` even when `F > 0`. -/
theorem deposit_withdraw_no_roundtrip_profit (I F S amt : Nat) (hNav : 0 < I + F) (hS : 0 < S) :
    let minted := (amt * S) / (I + F); (minted * (I + amt)) / (S + minted) ≤ amt :=
  Nat.le_trans (SharePool.redemptionOf_mono_nav (by omega : I + amt ≤ I + F + amt))
    (SharePool.lp_roundtrip_no_profit amt S (I + F) hS hNav)

/-! ### Section 4: Headline Unconditional Worst-Case LP Cash-Floor Trace Theorem -/

/-- Exact 6-transition coupled Core + `InsuranceModule` state step on `(I, F, S, resolved)`. -/
inductive InsPoolStep (maxFrontBps : Nat) : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | deposit (I F S amt : Nat) (res : Bool) (hNav : 0 < I + F) :
      InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S + (amt * S) / (I + F), res)
  | donate (I F S amt : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S, res)
  | withdraw (I F S b : Nat) (res : Bool) (hLt : b < S) :
      InsPoolStep maxFrontBps (I, F, S, res) (I - (b * I) / S, F, S - b, res)
  | fronting (I F S fromIns : Nat) (hLe : fromIns ≤ I) (hCap : (F + fromIns) * 10_000 ≤ (I + F) * maxFrontBps) :
      InsPoolStep maxFrontBps (I, F, S, false) (I - fromIns, F + fromIns, S, false)
  | repay (I F S rep : Nat) (res : Bool) (hLe : rep ≤ F) : InsPoolStep maxFrontBps (I, F, S, res) (I + rep, F - rep, S, res)
  | resolveSweep (I F S : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I, 0, S, true)

/-- Reflexive-transitive trace of coupled Core + `InsuranceModule` transitions. -/
inductive InsPoolTrace (maxFrontBps : Nat) : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | refl (st : Nat × Nat × Nat × Bool) : InsPoolTrace maxFrontBps st st
  | step {st0 st1 st2 : Nat × Nat × Nat × Bool} :
      InsPoolTrace maxFrontBps st0 st1 → InsPoolStep maxFrontBps st1 st2 → InsPoolTrace maxFrontBps st0 st2

private theorem insPoolStep_preserves_inv {maxFrontBps I₀ F₀ S₀ I₁ F₁ S₁ I₂ F₂ S₂ : Nat} {res₁ res₂ : Bool}
    (hBps : maxFrontBps ≤ 10_000) (hStep : InsPoolStep maxFrontBps (I₁, F₁, S₁, res₁) (I₂, F₂, S₂, res₂))
    (hS1 : 0 < S₁) (hNav1 : res₁ = false → (I₀ + F₀) * S₁ ≤ (I₁ + F₁) * S₀)
    (hFlr1 : (I₀ + F₀) * (10_000 - maxFrontBps) * S₁ ≤ I₁ * 10_000 * S₀) :
    0 < S₂ ∧ (res₂ = false → (I₀ + F₀) * S₂ ≤ (I₂ + F₂) * S₀) ∧
    (I₀ + F₀) * (10_000 - maxFrontBps) * S₂ ≤ I₂ * 10_000 * S₀ := by
  cases hStep with
  | deposit _ _ _ amt _ hNav =>
    have ⟨hComb, hCash⟩ := deposit_at_combined_nav_preserves_both I₁ F₁ S₁ amt hNav hS1
    refine ⟨Nat.lt_of_lt_of_le hS1 (Nat.le_add_right _ _), fun hRes => by
      have hC := SharePool.nav_monotone_trans (hNav1 hRes) hComb hS1; rwa [show I₁ + F₁ + amt = I₁ + amt + F₁ by omega] at hC, ?_⟩
    have hCash10k : (I₁ * 10_000) * (S₁ + (amt * S₁) / (I₁ + F₁)) ≤ ((I₁ + amt) * 10_000) * S₁ := by
      calc (I₁ * 10_000) * (S₁ + (amt * S₁) / (I₁ + F₁)) = (I₁ * (S₁ + (amt * S₁) / (I₁ + F₁))) * 10_000 := by ac_rfl
        _ ≤ ((I₁ + amt) * S₁) * 10_000 := Nat.mul_le_mul_right 10_000 hCash
        _ = ((I₁ + amt) * 10_000) * S₁ := by ac_rfl
    exact SharePool.nav_monotone_trans hFlr1 hCash10k hS1
  | donate _ _ _ amt _ =>
    exact ⟨hS1, fun hRes => Nat.le_trans (hNav1 hRes) (Nat.mul_le_mul_right S₀ (by omega)),
      Nat.le_trans hFlr1 (Nat.mul_le_mul_right S₀ (Nat.mul_le_mul_right 10_000 (Nat.le_add_right I₁ amt)))⟩
  | withdraw _ _ _ b _ hLt =>
    have ⟨_, hCash, hComb, _⟩ := withdraw_cash_only_preserves_both I₁ F₁ S₁ b hS1 (Nat.le_of_lt hLt)
    refine ⟨by omega, fun hRes => SharePool.nav_monotone_trans (hNav1 hRes) hComb hS1, ?_⟩
    have hCash10k : (I₁ * 10_000) * (S₁ - b) ≤ ((I₁ - (b * I₁) / S₁) * 10_000) * S₁ := by
      calc (I₁ * 10_000) * (S₁ - b) = (I₁ * (S₁ - b)) * 10_000 := by ac_rfl
        _ ≤ ((I₁ - (b * I₁) / S₁) * S₁) * 10_000 := Nat.mul_le_mul_right 10_000 hCash
        _ = ((I₁ - (b * I₁) / S₁) * 10_000) * S₁ := by ac_rfl
    exact SharePool.nav_monotone_trans hFlr1 hCash10k hS1
  | fronting _ _ _ fromIns hLe hCap =>
    have hSumEq : (I₁ - fromIns) + (F₁ + fromIns) = I₁ + F₁ := by omega
    have hK : (I₁ + F₁) * (10_000 - maxFrontBps) ≤ (I₁ - fromIns) * 10_000 := by
      have h1 : (I₁ + F₁) * (10_000 - maxFrontBps) + (I₁ + F₁) * maxFrontBps = (I₁ + F₁) * 10_000 := by rw [← Nat.mul_add, Nat.sub_add_cancel hBps]
      have h2 : (I₁ - fromIns) * 10_000 + (F₁ + fromIns) * 10_000 = (I₁ + F₁) * 10_000 := by rw [← Nat.add_mul, hSumEq]
      omega
    refine ⟨hS1, fun _ => by rw [hSumEq]; exact hNav1 rfl, ?_⟩
    calc (I₀ + F₀) * (10_000 - maxFrontBps) * S₁ = ((I₀ + F₀) * S₁) * (10_000 - maxFrontBps) := by ac_rfl
      _ ≤ ((I₁ + F₁) * S₀) * (10_000 - maxFrontBps) := Nat.mul_le_mul_right _ (hNav1 rfl)
      _ = ((I₁ + F₁) * (10_000 - maxFrontBps)) * S₀ := by ac_rfl
      _ ≤ ((I₁ - fromIns) * 10_000) * S₀ := Nat.mul_le_mul_right S₀ hK
  | repay _ _ _ rep _ hLe =>
    have hSumEq : (I₁ + rep) + (F₁ - rep) = I₁ + F₁ := by omega
    exact ⟨hS1, fun hRes => by rw [hSumEq]; exact hNav1 hRes,
      Nat.le_trans hFlr1 (Nat.mul_le_mul_right S₀ (Nat.mul_le_mul_right 10_000 (Nat.le_add_right I₁ rep)))⟩
  | resolveSweep _ _ _ _ => exact ⟨hS1, fun h => Bool.noConfusion h, hFlr1⟩

/-- **HEADLINE THEOREM (`insurance_lp_unconditional_cash_floor`)**:
    For ANY `maxFrontBps ≤ 10_000`, `0 < S₀`, initial cash floor `I₀ * 10_000 ≥ (I₀ + F₀) * (10_000 - maxFrontBps)`
    (trivially satisfied whenever `F₀ = 0`), and ANY arbitrary `InsPoolTrace` mixing deposits, donations,
    panic withdrawals, fronting, repayments, AND even bankruptcy + `ResolveMarket` (`resₙ = true`):
      1. `0 < Sₙ`,
      2. If `resₙ = false`: `(I₀ + F₀) * Sₙ ≤ (Iₙ + Fₙ) * S₀` (combined NAV non-decreasing),
      3. UNCONDITIONALLY: `(I₀ + F₀) * (10_000 - maxFrontBps) * Sₙ ≤ Iₙ * 10_000 * S₀`,
      4. Per-LP floored cash redemption: `(sh * (I₀ + F₀) * (10_000 - maxFrontBps)) / (10_000 * S₀) ≤ (sh * Iₙ) / Sₙ`,
      5. Zero-loss specialization (`maxFrontBps = 0`): `I₀ * Sₙ ≤ Iₙ * S₀ ∧ (sh * I₀) / S₀ ≤ (sh * Iₙ) / Sₙ`. -/
theorem insurance_lp_unconditional_cash_floor
    {maxFrontBps I₀ F₀ S₀ Iₙ Fₙ Sₙ : Nat} {resₙ : Bool}
    (hBps : maxFrontBps ≤ 10_000) (hS0 : 0 < S₀)
    (hInitFloor : (I₀ + F₀) * (10_000 - maxFrontBps) ≤ I₀ * 10_000)
    (hTr : InsPoolTrace maxFrontBps (I₀, F₀, S₀, false) (Iₙ, Fₙ, Sₙ, resₙ)) :
    0 < Sₙ ∧
    (resₙ = false → (I₀ + F₀) * Sₙ ≤ (Iₙ + Fₙ) * S₀) ∧
    (I₀ + F₀) * (10_000 - maxFrontBps) * Sₙ ≤ Iₙ * 10_000 * S₀ ∧
    (∀ sh : Nat, (sh * (I₀ + F₀) * (10_000 - maxFrontBps)) / (10_000 * S₀) ≤ (sh * Iₙ) / Sₙ) ∧
    (maxFrontBps = 0 → I₀ * Sₙ ≤ Iₙ * S₀ ∧ ∀ sh : Nat, (sh * I₀) / S₀ ≤ (sh * Iₙ) / Sₙ) := by
  have hInv : ∀ st, InsPoolTrace maxFrontBps (I₀, F₀, S₀, false) st →
      0 < st.2.2.1 ∧ (st.2.2.2 = false → (I₀ + F₀) * st.2.2.1 ≤ (st.1 + st.2.1) * S₀) ∧
      (I₀ + F₀) * (10_000 - maxFrontBps) * st.2.2.1 ≤ st.1 * 10_000 * S₀ := by
    intro st hT; induction hT with
    | refl => exact ⟨hS0, fun _ => Nat.le_refl _, Nat.mul_le_mul_right S₀ hInitFloor⟩
    | @step st1 st2 _ hSt ih =>
      rcases st1 with ⟨I1, F1, S1, res1⟩; rcases st2 with ⟨I2, F2, S2, res2⟩
      exact insPoolStep_preserves_inv hBps hSt ih.1 ih.2.1 ih.2.2
  have ⟨hSn, hNav, hFloor⟩ := hInv (Iₙ, Fₙ, Sₙ, resₙ) hTr
  refine ⟨hSn, hNav, hFloor, fun sh => ?_, fun hZero => ?_⟩
  · have hFloor' : ((I₀ + F₀) * (10_000 - maxFrontBps)) * Sₙ ≤ Iₙ * (10_000 * S₀) := by simpa [Nat.mul_assoc] using hFloor
    simpa [SharePool.redemptionOf, Nat.mul_assoc] using
      SharePool.nav_monotone_implies_redemption_monotone sh (by omega : 0 < 10_000 * S₀) hSn hFloor'
  · subst hZero
    have h10k : ((I₀ + F₀) * Sₙ) * 10_000 ≤ (Iₙ * S₀) * 10_000 := by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hFloor
    have hI0Le : I₀ * Sₙ ≤ Iₙ * S₀ := Nat.le_trans (Nat.mul_le_mul_right Sₙ (Nat.le_add_right I₀ F₀)) (Nat.le_of_mul_le_mul_right h10k (by decide))
    exact ⟨hI0Le, fun sh => SharePool.nav_monotone_implies_redemption_monotone sh hS0 hSn hI0Le⟩

end Percolator.Verify.T11
