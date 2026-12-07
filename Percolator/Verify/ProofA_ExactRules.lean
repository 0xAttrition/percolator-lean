/-
  Percolator.Verify.ProofA_ExactRules — Proof A ("Every instruction does exactly what the rulebook says",
  `/tmp/perc.md` §3 & §7) directly against compiled `Percolator.Program` (`K_SCALE = 10_000`, Issue `#20`),
  reusing `T5OracleAuth`, `T10Rounding`, `T7BlackoutAndT8AmmEdge`, `KernelSpecs`, and `Spec`.
  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import LeanSVM.Verify
import Percolator.Verify.Spec
import Percolator.Verify.KernelSpecs
import Percolator.Verify.T5OracleAuth
import Percolator.Verify.T10Rounding
import Percolator.Verify.T7BlackoutAndT8AmmEdge

namespace Percolator.Verify.ProofA_ExactRules

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs

/-! ## Section 0: Shared Helpers & Local Peel Tactics -/

private theorem bind_storeU64_ok {α : Type} {p off v : UInt64} {k : Unit → SolanaM α} {r : α} {s s' : SvmState}
    (h : (storeU64 p off v >>= k) s = .ok r s') : k () (s.writeU64 (p + off) v) = .ok r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h1, h2⟩; rw [storeU64_ok_iff] at h1; subst s1; exact h2

local macro "stepPure " h:ident m:term : tactic => `(tactic| rcases bind_pureM_ok $m $h with ⟨_, _, $h⟩)
local macro "stepReq " h:ident : tactic => `(tactic| have ⟨_, $h⟩ := bind_require_ok $h)
local macro "stepLoad64 " h:ident : tactic => `(tactic| have $h := bind_loadU64_ok $h)
local macro "stepStore64 " h:ident : tactic => `(tactic| have $h := bind_storeU64_ok $h)

private theorem ptr_add_nat {b : UInt64} (c : UInt64) (n : Nat) (h : b.toNat + n < 2 ^ 64) (hc : c.toNat = n) :
    (b + c).toNat = b.toNat + n := by rw [u64_add_toNat_noWrap (by omega), hc]

private theorem readU64_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hAg : ∀ x, inSpanNat p 8 x → s1.mem x = s2.mem x) : s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_memEqRange hNW fun x hx =>
    hAg x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)

private theorem readPubkey_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 32 ≤ 2 ^ 64) (hAg : ∀ x, inSpanNat p 32 x → s1.mem x = s2.mem x) : readPubkey s1 p = readPubkey s2 p := by
  have h0 : s1.readU64 p = s2.readU64 p := readU64_eq_of_mem_agree (by omega) fun x hx => hAg x (by unfold inSpanNat at hx ⊢; omega)
  have h8 : ∀ off : UInt64, off.toNat + 8 ≤ 32 → s1.readU64 (p + off) = s2.readU64 (p + off) := fun off ho =>
    readU64_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx =>
      hAg x (by unfold inSpanNat at hx ⊢; rw [u64_add_toNat_noWrap (by omega)] at hx; omega)
  unfold readPubkey; rw [h0, h8 8 (by decide), h8 16 (by decide), h8 24 (by decide)]

private theorem slot_rdU64 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {a : ChainAcct} (ha : c.accts (metas[j]'hj).key = some a) (off : UInt64) (ho : off.toNat + 8 ≤ a.data.size) :
    (serializeTx c metas signers ix progId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
      byteArrayReadU64 a.data off.toNat := by
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [ha]
  have hR := serializeTx_slot_readU64 c metas signers ix progId hB hj hnd off.toNat (by rw [hOr]; exact ho)
  rw [hOr, UInt64.ofNat_toNat] at hR; exact hR

private theorem ixPtr_bounds {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) :
    ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat ∧
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + ix.size + 32 < 2 ^ 64 := by
  have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := (hB.valid_input progId).accPtr_toNat (Nat.le_refl _)
  have hno := hB.2.2; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hP8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := by rw [u64_add_toNat_noWrap (by rw [hAft, h8]; omega), hAft, h8]
  exact ⟨by rw [hP8]; omega, by rw [hP8]; omega⟩

private theorem u64_min_ite_toNat (a b : UInt64) : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  by_cases h : a < b <;> simp only [h, ↓reduceIte]
  · have := UInt64.lt_iff_toNat_lt.mp h; omega
  · have : ¬ a.toNat < b.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega

private theorem u64_max_ite_toNat (a b : UInt64) : (if a > b then a else b).toNat = max a.toNat b.toNat := by
  by_cases h : a > b <;> simp only [h, ↓reduceIte]
  · have := UInt64.lt_iff_toNat_lt.mp h; omega
  · have : ¬ b.toNat < a.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega

private theorem stackAlloc_bounds {n : UInt64} {p : Ptr} {s s1 : SvmState}
    (hAlign : ((n + 7) &&& 0xFFFFFFFFFFFFFFF8) = n) (hSp : StackRoom s n.toNat) (hAl : stackAlloc n s = .ok p s1) :
    p.toNat + n.toNat ≤ STACK_MEM_HI.toNat ∧ AccMemUnchanged s s1 ∧ StackStep s s1 n.toNat := by
  rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨hEq, hs1⟩; rw [hAlign] at hEq; subst hEq hs1
  have hSub := u64_sub_toNat_noWrap hSp.1; have := hSp.1; have := hSp.2
  exact ⟨by omega, fun _ _ => rfl, ⟨by change s.stackSp.toNat - n.toNat ≤ (s.stackSp - n).toNat; omega,
    by change (s.stackSp - n).toNat ≤ s.stackSp.toNat; omega⟩⟩

private theorem stackWrite_accMemUnchanged {s : SvmState} {b o v : UInt64} {sz : Nat}
    (hb : b.toNat + sz ≤ STACK_MEM_HI.toNat) (ho : o.toNat + 8 ≤ sz) : AccMemUnchanged s (s.writeU64 (b + o) v) := fun x hx => by
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt; have h8n : (8 : UInt64).toNat = 8 := rfl
  exact mem_writeU64_outside_span _ _ x _ (by rw [u64_add_toNat_noWrap (by omega)]; omega)
    (fun hi => by unfold inSpan at hi; rw [u64_add_toNat_noWrap (by omega)] at hi; omega)

private theorem do_if_req_pure_req_jp_ok {α β : Type} {c : Prop} [Decidable c]
    {m1 : SolanaM Unit} {m2 : SolanaM β} {m3 : β → SolanaM Unit} {jp : Unit → SolanaM α} {r : α} {s s' : SvmState}
    (h1 : PureM m1) (h2 : PureM m2) (h3 : ∀ b, PureM (m3 b))
    (h : (if c then (m1 >>= fun _ => m2 >>= fun b => m3 b >>= jp) else jp ()) s = .ok r s') : jp () s = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · rcases bind_pureM_ok h1 h with ⟨_, _, h⟩; rcases bind_pureM_ok h2 h with ⟨b, _, h⟩; rcases bind_pureM_ok (h3 b) h with ⟨_, _, h⟩; exact h
  · exact h

private theorem pureM_if_nextCursor (c : Prop) [Decidable c] (v : AccountView) :
    PureM (if c then AccountView.nextCursor v else pure 0) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]; exact PureM.nextCursor _; exact PureM.pure _

private theorem liq_trail_jp_ok {jp : Ptr × UInt64 → SolanaM Unit} {mode : UInt8} {n : UInt64} {tokProg : AccountView} {s s' : SvmState}
    (h : (if (mode == 1) = true then do
        SolanaM.require (n >= 9) Err.notEnoughAccountKeys
        let lpTmp ← AccountView.nextCursor tokProg; let loTmp ← AccountView.nextCursor lpTmp
        let tc := if n > 9 then n - 9 else 0; let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure 0
        let p ← pure (ts, tc); jp p
      else do
        let tc := if n > 7 then n - 7 else 0; let ts ← if tc > 0 then AccountView.nextCursor tokProg else pure 0
        let p ← pure (ts, tc); jp p) s = .ok () s') : ∃ ts tc, jp (ts, tc) s = .ok () s' := by
  by_cases hm : (mode == 1) = true
  · simp only [hm, ↓reduceIte] at h; have ⟨_, h⟩ := bind_require_ok h
    rcases bind_pureM_ok (PureM.nextCursor _) h with ⟨_, _, h⟩; rcases bind_pureM_ok (PureM.nextCursor _) h with ⟨loTmp, _, h⟩
    rcases do_if_val_jp_ok h with ⟨ts, s1, hTs, h⟩; have := pureM_if_nextCursor _ loTmp s ts s1 hTs; subst s1
    rcases (bind_ok_iff ..).mp h with ⟨p, s2, hP2, h⟩; rcases (pure_ok_iff ..).mp hP2 with ⟨rfl, hs2⟩; subst s2; exact ⟨ts, _, h⟩
  · simp only [hm] at h; rcases do_if_val_jp_ok h with ⟨ts, s1, hTs, h⟩
    have := pureM_if_nextCursor _ tokProg s ts s1 hTs; subst s1
    rcases (bind_ok_iff ..).mp h with ⟨p, s2, hP2, h⟩; rcases (pure_ok_iff ..).mp hP2 with ⟨rfl, hs2⟩; subst s2; exact ⟨ts, _, h⟩

private def mktOffOutsideSettle (o : UInt64) : Bool :=
  decide (o.toNat + 8 ≤ MktOff.size.toNat) &&
  FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.insurance, 8⟩ && FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.insFronted, 8⟩ &&
  FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.cumFronted, 8⟩ && FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.cumRepaid, 8⟩ &&
  FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.realizedPool, 8⟩ && FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.totalPosPnl, 8⟩ &&
  FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.buffer, 8⟩ && FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.cumBadDebtPaid, 8⟩ &&
  FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.status, 1⟩ && FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.windDownSlot, 8⟩

private theorem settleRefresh_mkt_readU64_eq {dData mData fData slotIdx o : UInt64} {ab : Bool} {sCk sSet : SvmState}
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfV : PflPtrValid fData) (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hFrame : memEqOutside sSet.mem sCk.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx ab)))
    (hOut : mktOffOutsideSettle o = true) : sSet.readU64 (mData + o) = sCk.readU64 (mData + o) := by
  unfold mktOffOutsideSettle at hOut; simp only [Bool.and_eq_true, decide_eq_true_eq] at hOut
  rcases hOut with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ho, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  exact hmV.memEqOutside_readU64 ho hFrame fun x hx hr => by
    rcases hr with h | h | h | h | h | h | h | h | h | ⟨_, h | h | h | h | h⟩ | (h | h | h | h | h)
    · exact spanValid_disj_other_acct hmV hdV ho (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_field_disj hmV ho (by decide) h1 hx h
    · exact spanValid_field_disj hmV ho (by decide) h2 hx h
    · exact spanValid_field_disj hmV ho (by decide) h3 hx h
    · exact spanValid_field_disj hmV ho (by decide) h4 hx h
    · exact spanValid_disj_other_acct hmV hdV ho (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_disj_other_acct hmV hdV ho (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_field_disj hmV ho (by decide) h5 hx h
    · exact spanValid_field_disj hmV ho (by decide) h6 hx h
    · exact spanValid_disj_other_acct hmV hdV ho (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_field_disj hmV ho (by decide) h7 hx h
    · exact spanValid_field_disj hmV ho (by decide) h8 hx h
    · exact spanValid_field_disj hmV ho (by decide) h9 hx h
    · exact spanValid_field_disj hmV ho (by decide) h10 hx h
    · exact spanValid_disj_other_acct hmV hfV ho (by decide) hMF hx h
    · exact spanValid_disj_other_acct hmV hfV ho (by decide) hMF hx h
    · exact spanValid_disj_other_acct hmV hfV ho (by decide) hMF hx h
    · exact spanValid_disj_other_acct hmV hfV ho (by decide) hMF hx h
    · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hfV hIdx h) (hmV.inSpan_sub ho hx)

/-! ## Section 1: Example 1 — Healthy Position Cannot Be Liquidated & Exact Fee (`Op 12`) -/

/-- **Proof A, Example 1 (`proofA_op12_liquidation_fee_exact`)**:
    Directly on compiled `Program.handleLiquidate`, ties liquidation trigger, mode separation,
    and exact gradual fee formula directly to settled portfolio & market bytes. -/
theorem proofA_op12_liquidation_fee_exact
    {input : Ptr} {s s' : SvmState} (hSp : StackRoom s 4096) (hCall : Program.handleLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (mode : UInt8) (curSlot slotIdx sf rawClose liqFee : UInt64) (sCk sSet : SvmState),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
      let lp := Program.legPtrAt fData slotIdx
      (mode = 0 ∨ mode = 1) ∧ s.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧ sCk.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧
      0 < (sCk.readU64 (lp + LegOff.rawBasis)).toNat ∧ AccMemUnchanged s sCk ∧ StackRoom sCk 4000 ∧
      Program.settleAndRefreshLeg dData mData fData slotIdx curSlot false (mode == 0) sCk = .ok sf sSet ∧
      (DexPtrValid dData → MktPtrValid mData → PflPtrValid fData →
        spansDisjoint dData DexOff.size mData MktOff.size → spansDisjoint dData DexOff.size fData PflOff.size →
        spansDisjoint mData MktOff.size fData PflOff.size →
        let freeCap  := (sSet.readU64 (fData + PflOff.capital)).toNat
        let legLock  := (sSet.readU64 (lp + LegOff.lockedMm)).toNat
        let mmReq    := (sSet.readU64 (lp + LegOff.cachedMm)).toNat
        let posPnl   := (sSet.readU64 (lp + LegOff.posPnl)).toNat
        let availCap := freeCap + legLock; let avail := availCap + posPnl
        let side     := s.readU8 (lp + LegOff.side); let rawB := (s.readU64 (lp + LegOff.rawBasis)).toNat
        let entryK   := (s.readU64 (lp + LegOff.entryK)).toNat
        let kSide    := (s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat
        let loss     := if side ≠ SIDE_FLAT ∧ 0 < rawB ∧ kSide < entryK
          then mulDivCeilSatNat rawB (entryK - kSide) (POS_SCALE * K_SCALE).toNat else 0
        let markP    := (s.readU64 (mData + MktOff.markPrice)).toNat
        let adlSide  := (s.readU64 (mData + if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat
        let liqFeeBps := (s.readU64 (mData + MktOff.liqFeeBps)).toNat
        let effNotional := ceilMulDiv (floorMulDiv rawClose.toNat adlSide ADL_ONE.toNat) markP POS_SCALE.toNat
        let maxFee   := floorMulDiv effNotional liqFeeBps BPS_DEN.toNat
        let targetFee := if 0 < sf.toNat then maxFee else min maxFee (max (mmReq - avail) (maxFee / 4))
        0 < rawClose.toNat ∧ rawClose.toNat ≤ rawB ∧
        sf.toNat ≤ loss - (s.readU64 (lp + LegOff.posPnl)).toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat ∧
        (0 < sf.toNat ∨ avail < mmReq) ∧ (mode = 1 → sf = 0) ∧ (mode = 0 → 0 < sf.toNat) ∧
        liqFee.toNat = min targetFee availCap ∧ liqFee.toNat ≤ maxFee ∧ liqFee.toNat ≤ availCap ∧
        (sf = 0 → maxFee ≤ availCap → maxFee / 4 ≤ liqFee.toNat)) := by
  unfold Program.handleLiquidate at hCall
  rcases bind_pureM_ok (PureM.parseIxOnly input) hCall with ⟨⟨n, dex, ix, progId⟩, hParse, hCall⟩; stepReq hCall
  rcases bind_pureM_ok (PureM.nextCursor _) hCall with ⟨mkt, _, hCall⟩
  rcases bind_pureM_ok (PureM.nextCursor _) hCall with ⟨pfl, _, hCall⟩
  stepPure hCall (PureM.nextCursor _)
  rcases bind_pureM_ok (PureM.nextCursor _) hCall with ⟨mint, _, hCall⟩
  rcases bind_pureM_ok (PureM.nextCursor _) hCall with ⟨vaultPda, _, hCall⟩
  rcases bind_pureM_ok (PureM.nextCursor _) hCall with ⟨tokProg, _, hCall⟩
  stepPure hCall (pureM_prog_requireNonDup _); stepPure hCall (pureM_prog_requireNonDup _); stepPure hCall (pureM_prog_requireNonDup _)
  stepPure hCall (pureM_prog_requireNonDup _); stepPure hCall (pureM_prog_requireNonDup _); stepPure hCall (pureM_prog_requireNonDup _)
  stepPure hCall (pureM_prog_requireNonDup _)
  have hOpt8 : PureM (Program.loadOptU8 ix.ptr ix.len 1) := by unfold Program.loadOptU8; split; exact PureM.loadU8 _ _; exact PureM.pure _
  have hOpt64 : PureM (Program.loadOptU64 ix.ptr ix.len 2) := by unfold Program.loadOptU64; split; exact PureM.loadU64 _ _; exact PureM.pure _
  rcases bind_pureM_ok hOpt8 hCall with ⟨mode, _, hCall⟩
  have ⟨hModeB, hCall⟩ := bind_require_ok hCall
  have hMode01 : mode = 0 ∨ mode = 1 := by
    have hLe := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hModeB); have : (1 : UInt8).toNat = 1 := rfl
    rcases (show mode.toNat = 0 ∨ mode.toNat = 1 by omega) with h0 | h1
    · exact Or.inl (UInt8.toNat_inj.mp h0)
    · exact Or.inr (UInt8.toNat_inj.mp h1)
  rcases bind_pureM_ok hOpt64 hCall with ⟨reqQty, _, hCall⟩
  stepPure hCall (pureM_prog_requireWritable _); stepPure hCall (pureM_prog_requireWritable _); stepPure hCall (pureM_prog_requireWritable _)
  stepPure hCall (pureM_prog_checkOwnedMagic _ _ _ _); stepPure hCall (pureM_prog_checkOwnedMagic _ _ _ _); stepPure hCall (pureM_prog_checkOwnedMagic _ _ _ _)
  stepPure hCall (pureM_prog_requireKeyEq _ _ _); stepPure hCall (pureM_prog_requireKeyEq _ _ _)
  have hVaultPure : PureM (Program.checkDexVaultAndMint (AccountView.dataPtr dex) mint vaultPda tokProg) := by
    unfold Program.checkDexVaultAndMint
    exact PureM.bind (PureM.rawLoadU8 _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
      PureM.bind (PureM.rawLoadU8 _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
      PureM.bind (PureM.rawLoadU8 _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
      PureM.bind (pureM_prog_checkTokenProg _) fun _ => PureM.bind (pureM_prog_requireKeyEq _ _ _) fun _ => pureM_prog_requireKeyEq _ _ _
  stepPure hCall hVaultPure; stepPure hCall (pureM_prog_requireKeyNe _ _ _)
  have ⟨hStActB, hCall⟩ := bind_require_ok (bind_loadU8_ok hCall)
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨curSlot, sCk, hCk, hCall⟩
  have ⟨_, hAccCk, hStCk⟩ := getClockSlot_step curSlot s sCk (hSp.mono (by omega)) hCk
  have hSpCk : StackRoom sCk 4000 := hStCk.room_after (need := 4000) (hSp.mono (by omega))
  stepPure hCall (checkOracleFresh_pure _ _)
  rcases bind_pureM_ok (findLegLoop_pure _ _ _) (bind_loadU64_ok hCall) with ⟨slotIdx, _, hCall⟩
  have ⟨hIdxB, hCall⟩ := bind_require_ok hCall
  have hIdxLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIdxB)
  stepPure hCall (pureM_prog_requireKeyEq _ _ _)
  have hCall := bind_loadU8_ok hCall; stepLoad64 hCall
  have ⟨hSideRawB, hCall⟩ := bind_require_ok hCall
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hSideRawB
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨sf, sSet, hSettle, hCall⟩
  stepLoad64 hCall; stepLoad64 hCall; stepLoad64 hCall; stepLoad64 hCall
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
  let lp := Program.legPtrAt fData slotIdx
  let freeCapU := sSet.readU64 (fData + PflOff.capital); let legLockU := sSet.readU64 (lp + LegOff.lockedMm)
  let legMmU := sSet.readU64 (lp + LegOff.cachedMm); let posPnlU := sSet.readU64 (lp + LegOff.posPnl)
  let sideU := sCk.readU8 (lp + LegOff.side); let rawBU := sCk.readU64 (lp + LegOff.rawBasis)
  let rawCloseU := if sf > 0 || (freeCapU == 0 && legLockU == 0) || reqQty == 0 || reqQty >= rawBU then rawBU else reqQty
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨mktArr, sA1, hAl1, hCall⟩; stepStore64 hCall
  rcases liq_trail_jp_ok hCall with ⟨ts, tc, hCall⟩
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨freshCtx, sA3, hAl2, hCall⟩
  stepStore64 hCall; stepStore64 hCall; stepStore64 hCall; stepStore64 hCall; stepStore64 hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, sF, hFresh, hCall⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨availCapU, hAv, hCall⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨eqU, hEq, hCall⟩
  have ⟨hTrigB, hCall⟩ := bind_require_ok hCall; have ⟨hModeSfB, hCall⟩ := bind_require_ok hCall
  stepLoad64 hCall; stepLoad64 hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨closeEffU, sM1, hCE, hCall⟩
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨notU, sM2, hNot, hCall⟩; stepLoad64 hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨maxFeeU, sM3, hMFee, hCall⟩
  let defU := if legMmU > eqU then legMmU - eqU else 0; let feeFlU := maxFeeU >>> 2
  let tgtU := if sf > 0 then maxFeeU else let g := if defU > feeFlU then defU else feeFlU; if g < maxFeeU then g else maxFeeU
  let liqFeeU := if tgtU < availCapU then tgtU else availCapU
  refine ⟨n, dex, mkt, pfl, ix, progId, mode, curSlot, slotIdx, sf, rawCloseU, liqFeeU, sCk, sSet,
    hParse, hMode01, beq_iff_eq.mp hStActB, hIdxLt, hSideRawB.1, UInt64.lt_iff_toNat_lt.mp hSideRawB.2,
    hAccCk, hSpCk, hSettle, fun hdV hmV hfV hDM hDF hMF => ?_⟩
  have hSetSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf false (mode == 0)
    sCk sSet hdV hmV hfV hIdxLt hDM hDF hMF (hSpCk.mono (by omega)) hSettle
  have hMode1Sf0 : mode = 1 → sf = 0 := fun hm1 => hSetSpec.2.2.2.2.2.2.2.2.2.1 (by simp [hm1])
  have hSpSet : StackRoom sSet 3900 := hSetSpec.2.1.room_after (need := 3900) (hSpCk.mono (by omega))
  have h8n : (8 : UInt64).toNat = 8 := rfl; have h40n : (40 : UInt64).toNat = 40 := rfl
  have ⟨hMktLt, hFrAl1, hStAl1⟩ := stackAlloc_bounds (by decide) (hSpSet.mono (by omega)) hAl1
  have hSpA2 : StackRoom (sA1.writeU64 (mktArr + 0) mkt) 3880 :=
    ⟨by rw [writeU64_stackSp]; exact (hStAl1.room_after (need := 3880) (hSpSet.mono (by omega))).1,
     by rw [writeU64_stackSp]; exact (hStAl1.room_after (need := 3880) (hSpSet.mono (by omega))).2⟩
  have ⟨hFcLt, hFrAl2, hStAl2⟩ := stackAlloc_bounds (by decide) (hSpA2.mono (by omega)) hAl2
  have hMktLt' : mktArr.toNat + 8 ≤ STACK_MEM_HI.toNat := by rw [← h8n]; exact hMktLt
  have hFcLt' : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat := by rw [← h40n]; exact hFcLt
  let sFC := ((((sA3.writeU64 (freshCtx + 0) progId).writeU64 (freshCtx + 8) mktArr).writeU64 (freshCtx + 16) 1).writeU64 (freshCtx + 24) ts).writeU64 (freshCtx + 32) tc
  have hFrFC : AccMemUnchanged sSet sFC :=
    ((((((hFrAl1.trans (stackWrite_accMemUnchanged hMktLt' (by decide))).trans hFrAl2).trans
      (stackWrite_accMemUnchanged hFcLt' (by decide))).trans (stackWrite_accMemUnchanged hFcLt' (by decide))).trans
      (stackWrite_accMemUnchanged hFcLt' (by decide))).trans (stackWrite_accMemUnchanged hFcLt' (by decide))).trans
      (stackWrite_accMemUnchanged hFcLt' (by decide))
  have hSpFC : StackRoom sFC 3800 :=
    ⟨by change sA3.stackSp.toNat ≥ 3800; exact (hStAl2.room_after (need := 3800) (hSpA2.mono (by omega))).1,
     by change sA3.stackSp.toNat ≤ STACK_MEM_HI.toNat; exact (hStAl2.room_after (need := 3800) (hSpA2.mono (by omega))).2⟩
  have hML : (MAX_LEGS - 0).toNat = 8 := by decide
  have ⟨hAccFresh, hStFresh⟩ := kernel_checkAllLegsFreshLoop_spec fData freshCtx curSlot 0 false sFC sF (hSpFC.mono (by omega)) hFresh
  have hAccF : AccMemUnchanged sSet sF := hFrFC.trans hAccFresh
  have hSpF : StackRoom sF 3200 := hStFresh.room_after (need := 3200) (hSpFC.mono (by omega))
  have ⟨_, hCEEq, _, _, hStM1, hAccM1, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE closeEffU sF sM1 (hSpF.mono (by omega)) hCE
  have hSpM1 : StackRoom sM1 3100 := hStM1.room_after (need := 3100) (hSpF.mono (by omega))
  have ⟨_, hNotEq, _, _, _, hStM2, hAccM2, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ _ POS_SCALE notU sM1 sM2 (hSpM1.mono (by omega)) hNot
  have hSpM2 : StackRoom sM2 3000 := hStM2.room_after (need := 3000) (hSpM1.mono (by omega))
  have ⟨_, hMaxFeeEq, _, _, _, _, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ BPS_DEN maxFeeU sM2 sM3 (hSpM2.mono (by omega)) hMFee
  have hLpV := legPtrAt_spanValid hfV hIdxLt
  have hCkEqM : ∀ o, o.toNat + 8 ≤ MktOff.size.toNat → sCk.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho =>
    hmV.memEqOutside_readU64 (R := fun _ => False) ho (memEqOutside_weaken hAccCk (fun _ h => Or.inl h)) (fun _ _ h => h)
  have hCkEqL64 : ∀ o, o.toNat + 8 ≤ PflOff.legStride.toNat → sCk.readU64 (lp + o) = s.readU64 (lp + o) := fun o ho =>
    hLpV.memEqOutside_readU64 (R := fun _ => False) ho (memEqOutside_weaken hAccCk (fun _ h => Or.inl h)) (fun _ _ h => h)
  have hCkEqL8 : sCk.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) :=
    hLpV.memEqOutside_readU8 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccCk (fun _ h => Or.inl h)) (fun h => h)
  have hFM_rd : ∀ (st : SvmState), AccMemUnchanged sSet st → ∀ o, o.toNat + 8 ≤ MktOff.size.toNat →
      mktOffOutsideSettle o = true → st.readU64 (mData + o) = s.readU64 (mData + o) := fun st hA o ho hOut =>
    (hmV.memEqOutside_readU64 (R := fun _ => False) ho (memEqOutside_weaken hA (fun _ h => Or.inl h)) (fun _ _ h => h)).trans
      ((settleRefresh_mkt_readU64_eq hdV hmV hfV hIdxLt hDM hMF hSetSpec.1 hOut).trans (hCkEqM o ho))
  have hMpEq := hFM_rd sF hAccF MktOff.markPrice (by decide) (by decide)
  have hLfbEq := hFM_rd sM2 ((hAccF.trans hAccM1).trans hAccM2) MktOff.liqFeeBps (by decide) (by decide)
  have hAdlEq : sF.readU64 (mData + if sideU == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) =
      s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) := by
    change sF.readU64 (mData + if sCk.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) = _
    rw [hCkEqL8]; split
    · exact hFM_rd sF hAccF MktOff.adlLong (by decide) (by decide)
    · exact hFM_rd sF hAccF MktOff.adlShort (by decide) (by decide)
  have hAvNat : availCapU.toNat = freeCapU.toNat + legLockU.toNat := ((checkedAdd64_ok_iff ..).mp hAv).2.2.1
  have hEqNat : eqU.toNat = freeCapU.toNat + legLockU.toNat + posPnlU.toNat := by rw [((checkedAdd64_ok_iff ..).mp hEq).2.2.1, hAvNat]
  have hDefNat : defU.toNat = legMmU.toNat - (freeCapU.toNat + legLockU.toNat + posPnlU.toNat) := by
    dsimp only [defU]; by_cases hlt : legMmU > eqU <;> simp only [hlt, ↓reduceIte]
    · have := UInt64.lt_iff_toNat_lt.mp hlt; rw [u64_sub_toNat_noWrap (by omega), hEqNat]
    · have : ¬ eqU.toNat < legMmU.toNat := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h); rw [hEqNat] at this; change 0 = _; omega
  have hFlNat : feeFlU.toNat = maxFeeU.toNat / 4 := by
    have h2 : (2 : UInt64).toNat = 2 := rfl; rw [UInt64.toNat_shiftRight, h2]; exact Nat.shiftRight_eq_div_pow maxFeeU.toNat 2
  have hTgtNat : tgtU.toNat = if 0 < sf.toNat then maxFeeU.toNat
      else min maxFeeU.toNat (max (legMmU.toNat - (freeCapU.toNat + legLockU.toNat + posPnlU.toNat)) (maxFeeU.toNat / 4)) := by
    dsimp only [tgtU]; by_cases hsf : sf > 0
    · have hsfN : 0 < sf.toNat := UInt64.lt_iff_toNat_lt.mp hsf; simp only [hsf, hsfN, ↓reduceIte]
    · have hsfN : ¬ 0 < sf.toNat := fun h => hsf (UInt64.lt_iff_toNat_lt.mpr h); simp only [hsf, hsfN, ↓reduceIte]
      rw [u64_min_ite_toNat, u64_max_ite_toNat, hDefNat, hFlNat, Nat.min_comm]
  have hLiqNat : liqFeeU.toNat = min tgtU.toNat (freeCapU.toNat + legLockU.toNat) := by rw [u64_min_ite_toNat, hAvNat]
  have hRawCloseBounds : 0 < rawCloseU.toNat ∧ rawCloseU.toNat ≤ (s.readU64 (lp + LegOff.rawBasis)).toNat := by
    have hRawPos : 0 < rawBU.toNat := UInt64.lt_iff_toNat_lt.mp hSideRawB.2
    rw [← hCkEqL64 LegOff.rawBasis (by decide)]; dsimp only [rawCloseU]; split <;> rename_i hc
    · exact ⟨hRawPos, Nat.le_refl _⟩
    · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc
      exact ⟨Nat.pos_of_ne_zero fun h => hc.1.2 (UInt64.toNat_inj.mp h),
        Nat.le_of_lt (Nat.lt_of_not_ge fun h => hc.2 (UInt64.le_iff_toNat_le.mpr h))⟩
  have hMaxFeeExact : maxFeeU.toNat =
      floorMulDiv (ceilMulDiv (floorMulDiv rawCloseU.toNat
        (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ADL_ONE.toNat)
        (s.readU64 (mData + MktOff.markPrice)).toNat POS_SCALE.toNat)
        (s.readU64 (mData + MktOff.liqFeeBps)).toNat BPS_DEN.toNat := by
    rw [hMaxFeeEq, hLfbEq, hNotEq, hMpEq, hCEEq, hAdlEq, MathSpecs.ceilMulDiv_eq_mulDivCeilNat _ _ _ (by decide)]
  have hTrig : 0 < sf.toNat ∨ freeCapU.toNat + legLockU.toNat + posPnlU.toNat < legMmU.toNat := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hTrigB; rcases hTrigB with h1 | h2
    · exact Or.inl (UInt64.lt_iff_toNat_lt.mp h1)
    · exact Or.inr (by have hlt := UInt64.lt_iff_toNat_lt.mp h2; rw [hEqNat] at hlt; exact hlt)
  have hMode0Sf : mode = 0 → 0 < sf.toNat := fun hm0 => by
    simp only [hm0, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hModeSfB
    rcases hModeSfB with h01 | hpos
    · exact absurd h01 (by decide)
    · exact UInt64.lt_iff_toNat_lt.mp hpos
  have hSfBound := hSetSpec.2.2.2.2.1
  rw [hCkEqL8, hCkEqL64 LegOff.rawBasis (by decide), hCkEqL64 LegOff.entryK (by decide),
      hCkEqL64 LegOff.posPnl (by decide), hCkEqL64 LegOff.lockedMm (by decide)] at hSfBound
  have hKeq : sCk.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) =
      s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) := by
    split; exact hCkEqM MktOff.kLong (by decide); exact hCkEqM MktOff.kShort (by decide)
  rw [hKeq] at hSfBound
  exact ⟨hRawCloseBounds.1, hRawCloseBounds.2, hSfBound, hTrig, hMode1Sf0, hMode0Sf,
    by rw [hLiqNat, hTgtNat, hMaxFeeExact],
    by rw [hLiqNat, hTgtNat, hMaxFeeExact]; exact Nat.le_trans (Nat.min_le_left _ _) (by split; exact Nat.le_refl _; exact Nat.min_le_left _ _),
    by rw [hLiqNat]; exact Nat.min_le_right _ _,
    fun hsf0 hCapGe => by
      rw [hLiqNat, hTgtNat, hMaxFeeExact] at *; subst hsf0
      have h0n : (0 : UInt64).toNat = 0 := rfl; rw [h0n]; simp only [Nat.lt_irrefl, ↓reduceIte]
      exact Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨Nat.div_le_self _ _, Nat.le_max_right _ _⟩, Nat.le_trans (Nat.div_le_self _ _) hCapGe⟩⟩

/-- **Proof A, Example 1 (`proofA_op12_healthy_cannot_liquidate`)**:
    When a settled leg has `avail ≥ mmReq` and `sf = 0` (automatic whenever `entryK ≤ kSide`), `handleLiquidate` rejects. -/
theorem proofA_op12_healthy_cannot_liquidate
    {input : Ptr} {s s' : SvmState} (hSp : StackRoom s 4096) (hCall : Program.handleLiquidate input s = .ok () s') :
    ∃ (dex mkt pfl : AccountView) (slotIdx sf : UInt64) (sSet : SvmState),
      let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
      let lp := Program.legPtrAt fData slotIdx
      DexPtrValid dData → MktPtrValid mData → PflPtrValid fData →
      spansDisjoint dData DexOff.size mData MktOff.size → spansDisjoint dData DexOff.size fData PflOff.size →
      spansDisjoint mData MktOff.size fData PflOff.size →
      let avail := (sSet.readU64 (fData + PflOff.capital)).toNat +
                   (sSet.readU64 (lp + LegOff.lockedMm)).toNat + (sSet.readU64 (lp + LegOff.posPnl)).toNat
      let mmReq := (sSet.readU64 (lp + LegOff.cachedMm)).toNat
      let side  := s.readU8 (lp + LegOff.side)
      let kSide := (s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat
      (sf = 0 → mmReq ≤ avail → False) ∧ ((s.readU64 (lp + LegOff.entryK)).toNat ≤ kSide → mmReq ≤ avail → False) := by
  obtain ⟨_, dex, mkt, pfl, _, _, _, _, slotIdx, sf, _, _, _, sSet, _, _, _, _, _, _, _, _, _, hBody⟩ :=
    proofA_op12_liquidation_fee_exact hSp hCall
  refine ⟨dex, mkt, pfl, slotIdx, sf, sSet, fun hdV hmV hfV hDM hDF hMF => ?_⟩
  have ⟨_, _, hSfBnd, hTrig, _, _, _, _, _, _⟩ := hBody hdV hmV hfV hDM hDF hMF
  refine ⟨fun hsf0 hHealthy => by
      rcases hTrig with h | h
      · subst hsf0; exact Nat.lt_irrefl 0 h
      · omega,
    fun hNL hHealthy => ?_⟩
  have hSf0 : sf.toNat = 0 := by
    have hCond : ¬ (s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.side) ≠ SIDE_FLAT ∧
        0 < (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)).toNat ∧
        (s.readU64 (AccountView.dataPtr mkt + if s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat <
          (s.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.entryK)).toNat) := fun h => by omega
    simp only [hCond, ↓reduceIte] at hSfBnd; omega
  rcases hTrig with h | h <;> omega

/-! ## Section 2: Example 2 — User's Exact Limit Price Respected (`Op 11` & `Op 23`) -/

/-- **Proof A, Example 2 (`proofA_op11_op23_user_limit_price_exact`)**:
    Ties fill prices directly to the user's instruction-data price/limit across `Op 11` (`handleTrade`)
    and `Op 23` (`validateMatcherLeg` at leg `i`), plus Issue `#20` `openExecSpreadCapBps`. -/
theorem proofA_op11_op23_user_limit_price_exact :
    (∀ (input : Ptr) (s s' : SvmState), Program.handleTrade input s = .ok () s' →
      ∃ (dex mkt pflL ownerL pflS ownerSRaw ownerS : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
        parse6 input s = .ok (dex, mkt, pflL, ownerL, pflS, ownerSRaw, ix, progId) s ∧ 10 ≤ ix.len.toNat ∧
        s.readU8 (ownerL + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (ownerS + ABI.accIsSignerOffset) ≠ 0 ∧
        (if 18 ≤ ix.len.toNat then s.readU64 (ix.ptr + 10) else 0).toNat ≤ MAX_PRICE.toNat) ∧
    (∀ (ixPtr mcData : Ptr) (i execPrice fillQty : UInt64) (s s' : SvmState),
      Program.validateMatcherLeg (mcData + 16 + i * 16)
        (s.readU64 (ixPtr + (2 + i * 18 + 2))) (s.readU64 (ixPtr + (2 + i * 18 + 10)))
        (if (s.readU8 (ixPtr + (2 + i * 18)) != 1 && s.readU8 (ixPtr + (2 + i * 18 + 1)) != 0) ||
            (s.readU8 (ixPtr + (2 + i * 18)) == 1 && s.readU8 (ixPtr + (2 + i * 18 + 1)) == 0) then 1 else 0)
        s = .ok (execPrice, fillQty) s' →
      let mode := s.readU8 (ixPtr + (2 + i * 18)); let takerIsLong := s.readU8 (ixPtr + (2 + i * 18 + 1))
      let maxQty := s.readU64 (ixPtr + (2 + i * 18 + 2)); let limitPrice := s.readU64 (ixPtr + (2 + i * 18 + 10))
      s' = s ∧ execPrice = s.readU64 (mcData + 16 + i * 16 + 0) ∧ fillQty = s.readU64 (mcData + 16 + i * 16 + 8) ∧
      0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧ 0 < fillQty.toNat ∧ fillQty.toNat ≤ maxQty.toNat ∧
      (0 < limitPrice.toNat →
        (((mode ≠ 1 ∧ takerIsLong ≠ 0) ∨ (mode = 1 ∧ takerIsLong = 0)) → execPrice.toNat ≤ limitPrice.toNat) ∧
        (¬ ((mode ≠ 1 ∧ takerIsLong ≠ 0) ∨ (mode = 1 ∧ takerIsLong = 0)) → limitPrice.toNat ≤ execPrice.toNat))) ∧
    (∀ (maxMoveBps imBps mmBps : Nat), mmBps + maxMoveBps ≤ imBps →
      let cap := min (8 * maxMoveBps) (imBps - mmBps)
      maxMoveBps ≤ cap ∧ mmBps + cap ≤ imBps ∧ cap ≤ 8 * maxMoveBps) := by
  refine ⟨?_, ?_, fun maxMoveBps imBps mmBps hGap => T7T8.issue20_openSpreadCapBps_bounds imBps mmBps maxMoveBps hGap⟩
  · intro input s s' hCall; unfold Program.handleTrade at hCall
    rcases bind_pureM_ok (PureM.parse6 input) hCall with ⟨⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ix, progId⟩, hP6, hCall⟩
    stepPure hCall (pureM_prog_requireNonDup _); stepPure hCall (pureM_prog_requireNonDup _); stepPure hCall (pureM_prog_requireNonDup _)
    stepPure hCall (pureM_prog_requireNonDup _); stepPure hCall (pureM_prog_requireNonDup _)
    rcases bind_pureM_ok (PureM.resolveDup _ _ _ _) hCall with ⟨ownerS, _, hCall⟩
    have ⟨hIx10B, hCall⟩ := bind_require_ok hCall
    rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, hSigL, hCall⟩
    rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, hSigS, hCall⟩
    stepPure hCall (pureM_prog_requireWritable _); stepPure hCall (pureM_prog_requireWritable _)
    stepPure hCall (pureM_prog_requireWritable _); stepPure hCall (pureM_prog_requireWritable _)
    stepPure hCall (pureM_prog_requireKeyNe _ _ _)
    stepPure hCall (pureM_prog_checkOwnedMagic _ _ _ _); stepPure hCall (pureM_prog_checkOwnedMagic _ _ _ _)
    stepPure hCall (pureM_prog_checkOwnedMagic _ _ _ _); stepPure hCall (pureM_prog_checkOwnedMagic _ _ _ _)
    stepPure hCall (pureM_prog_requireKeyEq _ _ _); stepPure hCall (pureM_prog_requireKeyEq _ _ _); stepPure hCall (pureM_prog_requireKeyEq _ _ _)
    stepPure hCall (pureM_prog_requireKeyEq _ _ _); stepPure hCall (pureM_prog_requireKeyEq _ _ _)
    have hCall := bind_loadU8_ok hCall; stepLoad64 hCall
    have hEPPure : PureM (if ix.len ≥ 18 then loadU64 ix.ptr 10 else pure 0) := by split; exact PureM.loadU64 _ _; exact PureM.pure _
    rcases do_if_val_jp_ok hCall with ⟨execPriceU, sEP, hEP, hCall⟩; have := hEPPure s execPriceU sEP hEP; subst sEP
    have ⟨hEpMaxB, _⟩ := bind_require_ok hCall
    have hEpEq : execPriceU = if 18 ≤ ix.len.toNat then s.readU64 (ix.ptr + 10) else 0 := by
      by_cases h18 : 18 ≤ ix.len.toNat
      · have h18U : ix.len ≥ 18 := UInt64.le_iff_toNat_le.mpr h18; simp only [h18U, h18, ↓reduceIte] at hEP ⊢; exact (do_readU64_ok hEP).1
      · have h18U : ¬ (ix.len ≥ 18) := fun h => h18 (UInt64.le_iff_toNat_le.mp h); simp only [h18U, h18, ↓reduceIte, pure_ok_iff] at hEP ⊢; exact hEP.1
    exact ⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ownerS, ix, progId, hP6,
      UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIx10B),
      ((prog_requireSigner_ok_iff ..).mp hSigL).1, ((prog_requireSigner_ok_iff ..).mp hSigS).1,
      by rw [← hEpEq]; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hEpMaxB)⟩
  · intro ixPtr mcData i execPrice fillQty s s' hVal
    have hSpec := kernel_validateMatcherLeg_spec _ _ _ execPrice fillQty _ s s' hVal
    refine ⟨hSpec.1, hSpec.2.1, hSpec.2.2.1, hSpec.2.2.2.1, hSpec.2.2.2.2.1, hSpec.2.2.2.2.2.1, hSpec.2.2.2.2.2.2.1, fun hLimPos => ?_⟩
    have hLim := hSpec.2.2.2.2.2.2.2 (fun hz => by rw [hz] at hLimPos; exact Nat.lt_irrefl 0 hLimPos)
    refine ⟨fun hBuy => hLim.1 (by
        have hc : ((s.readU8 (ixPtr + (2 + i * 18)) != 1 && s.readU8 (ixPtr + (2 + i * 18 + 1)) != 0) ||
            (s.readU8 (ixPtr + (2 + i * 18)) == 1 && s.readU8 (ixPtr + (2 + i * 18 + 1)) == 0)) = true := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact hBuy
        simp [hc]),
      fun hSell => hLim.2 (by
        have hc : ((s.readU8 (ixPtr + (2 + i * 18)) != 1 && s.readU8 (ixPtr + (2 + i * 18 + 1)) != 0) ||
            (s.readU8 (ixPtr + (2 + i * 18)) == 1 && s.readU8 (ixPtr + (2 + i * 18 + 1)) == 0)) = false :=
          Bool.eq_false_iff.mpr fun h => hSell (by simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h; exact h)
        simp [hc])⟩

/-! ## Section 3: Example 3 — Exact Gain Credited (`K_SCALE = 10_000`) -/

/-- **Proof A, Example 3 (`proofA_settle_exact_gain_credited_k_scale`)**:
    Combines compiled `T10.compiled_settleGain_k_scale_exact` and `T10.change3_k_scale_unreduced_exact`. -/
theorem proofA_settle_exact_gain_credited_k_scale
    (mData posPnl rawB kSide entryK posPnl' : UInt64) (s s' : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat) (hMktOk : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hMktAbove : s.stackSp.toNat ≤ mData.toNat) (hWin : entryK.toNat < kSide.toNat)
    (hOk : (do let rawGain ← Program.mulDiv64Sat rawB (kSide - entryK) (POS_SCALE * K_SCALE)
               Program.creditSatGain mData posPnl rawGain) s = .ok posPnl' s') :
    let curTot := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let dK := kSide.toNat - entryK.toNat
    let exactGain := (rawB.toNat * dK) / (POS_SCALE.toNat * K_SCALE.toNat)
    (posPnl.toNat + exactGain < 2 ^ 64 → curTot + exactGain < 2 ^ 64 →
      posPnl'.toNat = posPnl.toNat + exactGain ∧ (s'.readU64 (mData + MktOff.totalPosPnl)).toNat = curTot + exactGain) ∧
    exactGain * (POS_SCALE.toNat * K_SCALE.toNat) ≤ rawB.toNat * dK ∧
    rawB.toNat * dK < (exactGain + 1) * (POS_SCALE.toNat * K_SCALE.toNat) ∧
    (∀ deltaP : Nat, floorMulDiv rawB.toNat (deltaP * K_SCALE.toNat) (POS_SCALE.toNat * K_SCALE.toNat) = floorMulDiv rawB.toNat deltaP POS_SCALE.toNat) ∧
    (∀ oi rSide deltaP : Nat, 0 < oi → oi ≤ rSide →
      let dKWin  := (deltaP * K_SCALE.toNat * oi) / rSide
      let dKLose := (deltaP * K_SCALE.toNat * oi + rSide - 1) / rSide
      dKWin ≤ dKLose ∧ dKLose ≤ dKWin + 1) := by
  have hSubNat : (kSide - entryK).toNat = kSide.toNat - entryK.toNat := u64_sub_toNat_noWrap (by omega)
  have hT10 := T10.compiled_settleGain_k_scale_exact mData posPnl rawB (kSide - entryK) posPnl' s s' hSp hMktOk hMktAbove hOk
  rw [hSubNat] at hT10
  have hSand := MathSpecs.floorMulDiv_exact_sandwich rawB.toNat (kSide.toNat - entryK.toNat) (POS_SCALE.toNat * K_SCALE.toNat) (Nat.mul_pos (by decide) (by decide))
  refine ⟨hT10.2.2, hSand.1, hSand.2, fun deltaP => (T10.change3_k_scale_unreduced_exact rawB.toNat 1 deltaP).2.2.1, fun oi rSide deltaP hOi hLe => ?_⟩
  have hrPos : 0 < rSide := Nat.lt_of_lt_of_le hOi hLe
  exact ⟨Nat.div_le_div_right (by omega), Nat.le_trans (Nat.div_le_div_right (Nat.sub_le _ _)) (by rw [Nat.add_div_right _ hrPos]; exact Nat.le_refl _)⟩

/-! ## Section 4: Example 4 — Exact Oracle Direction Lifted to a Chain Promise (`Op 4`) -/

private theorem mkt_field_in_data4 {mData off x : UInt64} (hm : MktPtrValid mData)
    (h4 : 4 ≤ off.toNat) (ho : off.toNat + 8 ≤ MktOff.size.toNat) (hx : inSpan (mData + off) 8 x) :
    inSpanNat (mData + 4) (MktOff.size.toNat - 4) x := by
  have hO := (hm.off_noWrap (off := off) (w := 8) ho (by decide)).1
  have h4n : (4 : UInt64).toNat = 4 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl; have hSz : MktOff.size.toNat = 464 := rfl
  have hM4 : (mData + 4).toNat = mData.toNat + 4 := u64_add_toNat_noWrap (by have := hm.2; omega)
  unfold inSpan at hx; unfold inSpanNat; rw [hM4]; omega

private theorem writeMkt4_preserves {s : SvmState} {mData off v x : UInt64} (hm : MktPtrValid mData)
    (h4 : 4 ≤ off.toNat) (ho : off.toNat + 8 ≤ MktOff.size.toNat)
    (hN4 : ¬ inSpanNat (mData + 4) (MktOff.size.toNat - 4) x) : (s.writeU64 (mData + off) v).mem x = s.mem x :=
  mem_writeU64_outside_span _ _ _ _ (hm.off_noWrap (off := off) (w := 8) ho (by decide)).2.1 (fun h => hN4 (mkt_field_in_data4 hm h4 ho h))

private theorem handleUpdateOracle_preserves_outside_data4 {input : Ptr} {s s' : SvmState}
    {mkt oracleAuth : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hSp : StackRoom s 400) (hParse : parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s)
    (hm : MktPtrValid (AccountView.dataPtr mkt)) (hCall : Program.handleUpdateOracle input s = .ok () s') :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr mkt + 4) (MktOff.size.toNat - 4) x → s'.mem x = s.mem x := by
  let mData := AccountView.dataPtr mkt
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hmHi : STACK_MEM_HI.toNat ≤ mData.toNat := by have := hm.1; omega
  have hApply4 : ∀ (sA sB : SvmState) (wl : Bool) (d : UInt64), StackRoom sA 16 → Program.applySidePay mData wl d sA = .ok () sB →
      StackStep sA sB 16 ∧ ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (mData + 4) (MktOff.size.toNat - 4) x → sB.mem x = sA.mem x := fun sA sB wl d hSpA hA => by
    have hSpec := T5.applySidePay_ok_spec mData wl d sA sB hmHi hm.2 hSpA hA
    exact ⟨hSpec.1, fun x hx hN4 => hSpec.2.1 x fun h => by
      rcases h with hS | hKL | hKS
      · omega
      · exact hN4 (mkt_field_in_data4 hm (by decide) (by decide) hKL)
      · exact hN4 (mkt_field_in_data4 hm (by decide) (by decide) hKS)⟩
  unfold Program.handleUpdateOracle at hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, s0, hP0, hCall⟩; rw [hParse] at hP0; cases hP0
  stepReq hCall; stepPure hCall (pureM_prog_requireSigner _); stepPure hCall (pureM_prog_requireWritable _); stepPure hCall (pureM_prog_checkOwnedMagic _ _ _ _)
  have hCall := bind_loadU8_ok hCall; stepReq hCall; stepPure hCall (pureM_prog_requireKeyEq _ _ _)
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨curSlot, sCk, hCk, hCall⟩
  have ⟨_, hAccCk, hStCk⟩ := getClockSlot_step curSlot s sCk (hSp.mono (by omega)) hCk
  have hSpCk : StackRoom sCk 360 := hStCk.room_after (need := 360) (hSp.mono (by omega))
  stepLoad64 hCall; stepReq hCall; stepLoad64 hCall; have hCall := bind_loadU8_ok hCall; stepLoad64 hCall; stepReq hCall
  stepLoad64 hCall; stepLoad64 hCall; stepLoad64 hCall; stepLoad64 hCall; stepLoad64 hCall
  let np := sCk.readU64 (ix.ptr + 1); let op := sCk.readU64 (mData + MktOff.markPrice)
  let dP := if np ≥ op then np - op else op - np
  let maxOi := if sCk.readU64 (mData + MktOff.oiLong) > sCk.readU64 (mData + MktOff.oiShort) then sCk.readU64 (mData + MktOff.oiLong) else sCk.readU64 (mData + MktOff.oiShort)
  have hTail : ∀ (sMid : SvmState) (efs : UInt8) (efe : UInt64), StackRoom sMid 160 →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (mData + 4) (MktOff.size.toNat - 4) x → sMid.mem x = s.mem x) →
      (do
        if maxOi > 0 then do let curNot ← Math.mulDiv64Ceil maxOi np POS_SCALE; SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
        if np > op then Program.applySidePay mData true dP else if op > np then Program.applySidePay mData false dP
        if efe > 0 then Program.applySidePay mData (efs != 0) efe
        storeU64 mData MktOff.markPrice np; storeU64 mData MktOff.lastOracleSlot curSlot
        log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) np efs.toUInt64 efe) sMid = .ok () s' →
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (mData + 4) (MktOff.size.toNat - 4) x → s'.mem x = s.mem x := by
    intro sMid efs efe hSpM hFrM hT
    let kEnd : SolanaM Unit := do storeU64 mData MktOff.markPrice np; storeU64 mData MktOff.lastOracleSlot curSlot; log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) np efs.toUInt64 efe
    let kFund : SolanaM Unit := if efe > 0 then Program.applySidePay mData (efs != 0) efe >>= fun _ => kEnd else kEnd
    let kPay : SolanaM Unit := if np > op then Program.applySidePay mData true dP >>= fun _ => kFund else if op > np then Program.applySidePay mData false dP >>= fun _ => kFund else kFund
    have hS1 : ∃ s1, StackRoom s1 120 ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (mData + 4) (MktOff.size.toNat - 4) x → s1.mem x = s.mem x) ∧ kPay s1 = .ok () s' := by
      dsimp only at hT; by_cases hOi : maxOi > 0 <;> simp only [hOi, ↓reduceIte] at hT
      · rw [bind_ok_iff] at hT; rcases hT with ⟨_, s1', hC, hT⟩; rw [bind_ok_iff] at hT; rcases hT with ⟨⟨⟩, s1, hReq, hT⟩
        have ⟨_, _, _, _, _, hStC, hAccC, _, _⟩ := mulDiv64Ceil_full_spec _ _ _ _ _ _ (hSpM.mono (by omega)) hC
        rcases (require_ok_iff ..).mp hReq with ⟨_, hs1⟩; subst s1
        exact ⟨s1', hStC.room_after (need := 120) (hSpM.mono (by omega)), fun x hx hN4 => (hAccC x (by omega)).trans (hFrM x hx hN4), hT⟩
      · exact ⟨sMid, hSpM.mono (by omega), hFrM, hT⟩
    rcases hS1 with ⟨s1, hSp1, hFr1, hT⟩
    have hS2 : ∃ s2, StackRoom s2 80 ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (mData + 4) (MktOff.size.toNat - 4) x → s2.mem x = s.mem x) ∧ kFund s2 = .ok () s' := by
      dsimp only [kPay] at hT; by_cases hUp : np > op <;> simp only [hUp, ↓reduceIte] at hT
      · rw [bind_ok_iff] at hT; rcases hT with ⟨⟨⟩, s2, hAp, hT⟩; have ⟨hSt2, hFr2⟩ := hApply4 _ _ _ _ (hSp1.mono (by omega)) hAp
        exact ⟨s2, hSt2.room_after (need := 80) (hSp1.mono (by omega)), fun x hx hN4 => (hFr2 x hx hN4).trans (hFr1 x hx hN4), hT⟩
      · by_cases hDn : op > np <;> simp only [hDn, ↓reduceIte] at hT
        · rw [bind_ok_iff] at hT; rcases hT with ⟨⟨⟩, s2, hAp, hT⟩; have ⟨hSt2, hFr2⟩ := hApply4 _ _ _ _ (hSp1.mono (by omega)) hAp
          exact ⟨s2, hSt2.room_after (need := 80) (hSp1.mono (by omega)), fun x hx hN4 => (hFr2 x hx hN4).trans (hFr1 x hx hN4), hT⟩
        · exact ⟨s1, hSp1.mono (by omega), hFr1, hT⟩
    rcases hS2 with ⟨s2, hSp2, hFr2, hT⟩; rcases do_if_jp_ok hT with ⟨s3, hB3, hT⟩
    have hFr3 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (mData + 4) (MktOff.size.toNat - 4) x → s3.mem x = s.mem x := by
      split at hB3
      · have ⟨_, hF⟩ := hApply4 _ _ _ _ (hSp2.mono (by omega)) hB3; exact fun x hx hN4 => (hF x hx hN4).trans (hFr2 x hx hN4)
      · rcases (pure_ok_iff ..).mp hB3 with ⟨_, hs3⟩; subst s3; exact hFr2
    dsimp only [kEnd] at hT
    rw [bind_ok_iff] at hT; rcases hT with ⟨_, s4, hW1, hT⟩; rw [storeU64_ok_iff] at hW1; subst s4
    rw [bind_ok_iff] at hT; rcases hT with ⟨_, s5, hW2, hLog⟩; rw [storeU64_ok_iff] at hW2; subst s5
    have hLog := bind_loadU64_ok hLog; unfold log64 at hLog; cases hLog
    intro x hx hN4; rw [writeMkt4_preserves hm (by decide) (by decide) hN4, writeMkt4_preserves hm (by decide) (by decide) hN4, hFr3 x hx hN4]
  dsimp only [mData] at hCall
  by_cases hEmp : (sCk.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) == 0 && sCk.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) == 0 &&
      sCk.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong) == 0 && sCk.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort) == 0) = true
  · simp only [hEmp, ↓reduceIte] at hCall; stepReq hCall; stepStore64 hCall
    exact hTail _ 0 0 ⟨by rw [writeU64_stackSp]; have := hSpCk.1; omega, by rw [writeU64_stackSp]; exact hSpCk.2⟩
      (fun x hx hN4 => by rw [writeMkt4_preserves hm (by decide) (by decide) hN4]; exact hAccCk x (by omega)) hCall
  · simp only [hEmp] at hCall; stepLoad64 hCall
    rw [bind_ok_iff] at hCall; rcases hCall with ⟨maxAl, s1, hMul, hCall⟩
    have ⟨_, _, _, _, hSt1, hAcc1, _, _⟩ := mulDiv64_full_spec _ _ _ maxAl sCk s1 (hSpCk.mono (by omega)) hMul
    have hSp1 : StackRoom s1 320 := hSt1.room_after (need := 320) (hSpCk.mono (by omega)); stepLoad64 hCall
    by_cases hFc : (s1.readU64 (AccountView.dataPtr mkt + MktOff.fundingCfg) != 0) = true
    · simp only [hFc, ↓reduceIte] at hCall; stepReq hCall; stepReq hCall; stepLoad64 hCall
      rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, sCfg, hCfg, hCall⟩; have := (T5.checkFundingCfg_ok_spec _ _ _ _ _ hCfg).1; subst sCfg
      stepLoad64 hCall; stepLoad64 hCall; rw [bind_ok_iff] at hCall; rcases hCall with ⟨⟨fs, fe, nextP⟩, sF, hFund, hCall⟩
      have hFSpec := T5.computeBuiltInFunding_ok_spec _ _ _ _ _ fs fe nextP s1 sF (hSp1.mono (by omega)) hFund
      have hSpF : StackRoom sF 200 := hFSpec.1.room_after (need := 200) (hSp1.mono (by omega)); stepStore64 hCall
      exact hTail _ fs fe ⟨by rw [writeU64_stackSp]; have := hSpF.1; omega, by rw [writeU64_stackSp]; exact hSpF.2⟩
        (fun x hx hN4 => by rw [writeMkt4_preserves hm (by decide) (by decide) hN4, hFSpec.2.1 x (by omega), hAcc1 x (by omega), hAccCk x (by omega)]) hCall
    · simp only [hFc] at hCall; stepReq hCall; stepReq hCall
      exact hTail s1 0 0 (hSp1.mono (by omega)) (fun x hx _ => (hAcc1 x (by omega)).trans (hAccCk x (by omega))) hCall

/-- **Proof A, Example 4 (`proofA_op4_oracle_direction_chain_exact`)**:
    Lifts `T5.op4_updateOracle_exact_k_direction_and_funding` directly onto `(c, commitTx c metas signers sPost)`. -/
theorem proofA_op4_oracle_direction_chain_exact
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    let c2 := commitTx c metas signers sPost
    ∃ (hLen : 2 ≤ metas.length) (m1 m2 : ChainAcct) (newPrice : UInt64) (effFundSign : UInt8) (effFundE6 : UInt64),
      let h0 : 0 < metas.length := by omega
      let h1 : 1 < metas.length := by omega
      c.accts (metas[0]'h0).key = some m1 ∧ c2.accts (metas[0]'h0).key = some m2 ∧
      isLiveMktAcct df.percProgId m1 ∧ isLiveMktAcct df.percProgId m2 ∧
      (metas[1]'h1).key ∈ signers ∧ (metas[1]'h1).key = acctMktOracleAuth m1 ∧
      ((0 < (acctMktOiLong m1).toNat ∨ 0 < (acctMktOiShort m1).toNat ∨ 0 < (acctMktRawBasisLong m1).toNat ∨ 0 < (acctMktRawBasisShort m1).toNat) →
        let oldPrice := acctMktMarkPrice m1; let lastSlot := acctMktLastOracleSlot m1; let rawMaxMove := acctMktMaxMoveBps m1
        let effMaxMove := if c.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
        let maxAllowed := mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat
        let diff := natAbsDiff newPrice.toNat oldPrice.toNat
        let oiL := (acctMktOiLong m1).toNat; let oiS := (acctMktOiShort m1).toNat
        let rL := (acctMktRawBasisLong m1).toNat; let rS := (acctMktRawBasisShort m1).toNat
        let adlL := (acctMktAdlLong m1).toNat; let adlS := (acctMktAdlShort m1).toNat
        let kL := (acctMktKLong m1).toNat; let kS := (acctMktKShort m1).toNat
        let kL' := (acctMktKLong m2).toNat; let kS' := (acctMktKShort m2).toNat
        let pGainL := if oldPrice.toNat < newPrice.toNat then T5.oracleWinDelta adlL diff else 0
        let pLossL := if newPrice.toNat < oldPrice.toNat then T5.oracleLoseDelta oiL rL diff else 0
        let pGainS := if newPrice.toNat < oldPrice.toNat then T5.oracleWinDelta adlS diff else 0
        let pLossS := if oldPrice.toNat < newPrice.toNat then T5.oracleLoseDelta oiS rS diff else 0
        let fGainL := if 0 < effFundE6.toNat ∧ effFundSign ≠ 0 then T5.oracleWinDelta adlL effFundE6.toNat else 0
        let fLossL := if 0 < effFundE6.toNat ∧ effFundSign = 0 then T5.oracleLoseDelta oiL rL effFundE6.toNat else 0
        let fGainS := if 0 < effFundE6.toNat ∧ effFundSign = 0 then T5.oracleWinDelta adlS effFundE6.toNat else 0
        let fLossS := if 0 < effFundE6.toNat ∧ effFundSign ≠ 0 then T5.oracleLoseDelta oiS rS effFundE6.toNat else 0
        acctMktMarkPrice m2 = newPrice ∧ acctMktLastOracleSlot m2 = c.slot ∧ diff + effFundE6.toNat ≤ maxAllowed ∧
        kL' + pLossL + fLossL = kL + pGainL + fGainL ∧ kS' + pLossS + fLossS = kS + pGainS + fGainS ∧
        (effFundE6 = 0 → oldPrice.toNat ≤ newPrice.toNat →
          kL ≤ kL' ∧ kL' = kL + T5.oracleWinDelta adlL (newPrice.toNat - oldPrice.toNat) ∧
          kS' ≤ kS ∧ kS' + T5.oracleLoseDelta oiS rS (newPrice.toNat - oldPrice.toNat) = kS) ∧
        (effFundE6 = 0 → newPrice.toNat ≤ oldPrice.toNat →
          kL' ≤ kL ∧ kL' + T5.oracleLoseDelta oiL rL (oldPrice.toNat - newPrice.toNat) = kL ∧
          kS ≤ kS' ∧ kS' = kS + T5.oracleWinDelta adlS (oldPrice.toNat - newPrice.toNat)) ∧
        (0 < effFundE6.toNat → newPrice = oldPrice →
          (effFundSign = 0 → kL' ≤ kL ∧ kL' + T5.oracleLoseDelta oiL rL effFundE6.toNat = kL ∧ kS ≤ kS' ∧ kS' = kS + T5.oracleWinDelta adlS effFundE6.toNat) ∧
          (effFundSign ≠ 0 → kS' ≤ kS ∧ kS' + T5.oracleLoseDelta oiS rS effFundE6.toNat = kS ∧ kL ≤ kL' ∧ kL' = kL + T5.oracleWinDelta adlL effFundE6.toNat)) ∧
        (acctMktFundingCfg m1 = 0 → effFundSign = 0 ∧ effFundE6 = 0 ∧ diff ≤ maxAllowed)) := by
  let sPre := serializeTx c metas signers ix df.percProgId; let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId; have hSz64 : UInt64.size = 2 ^ 64 := rfl
  obtain ⟨mkt, oracleAuth, ixS, progId, newPrice, effFundSign, effFundE6, hP2, hSigByte, hAuthRaw, hMain⟩ :=
    T5.op4_updateOracle_exact_k_direction_and_funding (by change 104 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) hCall
  rcases hv.parseStrict2_ok hP2 with ⟨_, hLenSpecs, rfl, rfl, rfl, rfl, hnd0, hnd1⟩
  have hLen2 : 2 ≤ metas.length := by rw [txAccSpecs_length] at hLenSpecs; exact hLenSpecs
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have hPeel := hCall; unfold Program.handleUpdateOracle at hPeel
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, s0, hP0, hPeel⟩; rw [hP2] at hP0; cases hP0
  have ⟨hIx18B, hPeel⟩ := bind_require_ok hPeel
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hPeel with ⟨_, _, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk0, _⟩
  have hIx18 : 18 ≤ ix.size := by
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIx18B); rw [UInt64.toNat_ofNat_of_lt' (by have := hB.2.2; omega)] at hGe; exact hGe
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hWr0).1
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  obtain ⟨m1, hM1, hmOwn, hmSz, hmMag, hmSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := ⟨hmSpan.1, hmSpan.2⟩
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = m1 := by unfold Chain.acctOrEmpty; rw [hM1]
  have hAuthEq : (metas[1]'h1).key = acctMktOracleAuth m1 := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h0 hnd0 MktOff.oracleAuth.toNat (by rw [hOr0, hmSz]; decide)
    rw [hOr0, UInt64.ofNat_toNat] at hR; unfold acctMktOracleAuth; rw [← hR, ← hAuthRaw]; exact hI1.2.2.2.1.symm
  have hC2M := commitTx_writable_at_slot c metas signers sPost hWrt0 h0 rfl hnd0
  let m2 := readChainAcctFromSlot sPost (metas[0]'h0).key (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty (metas[0]'h0).key).executable
  have hOut4 := handleUpdateOracle_preserves_outside_data4 ⟨by change 400 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩ hP2 hmV hCall
  have hP88 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 :=
    ptr_add_nat ABI.accDataOffset 88 (by dsimp only [specs]; have := hI0.2.1; omega) rfl
  have hEq92 : ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO specs 0) 92 x → sPost.mem x = sPre.mem x := fun x hx => by
    have hDp4 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 4).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 92 := by
      rw [u64_add_toNat_noWrap (by rw [hP88]; have : (4 : UInt64).toNat = 4 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; dsimp only [specs]; have := hI0.2.1; omega), hP88]; rfl
    exact hOut4 x (by unfold inSpanNat at hx; dsimp only [specs] at hx; have := hI0.1; omega) (by unfold inSpanNat at hx ⊢; rw [hDp4]; omega)
  have hLiveM2 : isLiveMktAcct df.percProgId m2 := by
    have hOwn2 : m2.owner = df.percProgId := by
      have hP40 : (AccountView.ownerPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 40 :=
        ptr_add_nat ABI.accOwnerOffset 40 (by dsimp only [specs]; have := hI0.2.1; omega) rfl
      change readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO specs 0)) = df.percProgId
      rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hP40]; dsimp only [specs]; have := hI0.2.1; omega)
        fun x hx => hEq92 x (by unfold inSpanNat at hx ⊢; rw [hP40] at hx; omega), hI0.2.2.2.2.1, hOr0]; exact hmOwn
    have hSz2 : m2.data.size = MktOff.size.toNat := by
      rw [readChainAcctFromSlot_size]
      have hP80 : (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 80 :=
        ptr_add_nat ABI.accDataLenOffset 80 (by dsimp only [specs]; have := hI0.2.1; omega) rfl
      rw [readU64_eq_of_mem_agree (s2 := sPre) (by rw [hP80]; dsimp only [specs]; have := hI0.2.1; omega)
        fun x hx => hEq92 x (by unfold inSpanNat at hx ⊢; rw [hP80] at hx; omega), hI0.2.2.2.2.2.2.1, hOr0, hmSz, UInt64.toNat_ofNat_of_lt' (by decide)]
    have hMag2 : acctMagic m2 = MAGIC_MARKET := by
      have hEq4 : ∀ k : Nat, k < 4 → byteArrayRead m2.data k = byteArrayRead m1.data k := fun k hk => by
        have hSzN : MktOff.size.toNat = 464 := rfl; have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        rw [commitTx_slot_readU8 c metas signers sPost h0 rfl hnd0 hWrt0 hC2M k (by rw [hSz2]; omega),
            hEq92 _ (by unfold inSpanNat; rw [u64_add_toNat_noWrap (by rw [hP88, UInt64.toNat_ofNat_of_lt' (by omega)]; dsimp only [specs]; have := hI0.2.1; omega), hP88, UInt64.toNat_ofNat_of_lt' (by omega)]; omega)]
        have hPre := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h0 hnd0 k (by rw [hOr0, hmSz]; omega)
        rw [hOr0] at hPre; exact hPre
      unfold acctMagic byteArrayReadU32 at hmMag ⊢; rw [hEq4 0 (by omega), hEq4 1 (by omega), hEq4 2 (by omega), hEq4 3 (by omega)]; exact hmMag
    exact ⟨hOwn2, hSz2, hMag2⟩
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hIxBnd := ixPtr_bounds (progId := df.percProgId) hB
  have hM1Rd : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + o) = byteArrayReadU64 m1.data o.toNat := fun o ho =>
    slot_rdU64 (progId := df.percProgId) hB h0 hnd0 hM1 o (by rw [hmSz]; exact ho)
  have hM2Rd : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      byteArrayReadU64 m2.data o.toNat = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + o) := fun o ho => by
    have hC := commitTx_slot_readU64 c metas signers sPost h0 rfl hnd0 hWrt0 hC2M o.toNat (by rw [hLiveM2.2.1]; exact ho) (by have := hmV.2; omega)
    rw [UInt64.ofNat_toNat] at hC; exact hC
  refine ⟨hLen2, m1, m2, newPrice, effFundSign, effFundE6, hM1, hC2M, ⟨hmOwn, hmSz, hmMag⟩, hLiveM2,
    hI1.2.2.2.2.2.2.2.1.mp hSigByte, hAuthEq, fun hNE => ?_⟩
  have hR := hMain (by have := hmV.1; omega) hmV.2 (by dsimp only [specs]; omega) (by dsimp only [specs]; omega) (by
    rw [hM1Rd MktOff.oiLong (by decide), hM1Rd MktOff.oiShort (by decide),
        hM1Rd MktOff.rawBasisLong (by decide), hM1Rd MktOff.rawBasisShort (by decide)]; exact hNE)
  dsimp only at hR ⊢; have hSlotPre : sPre.slot = c.slot := rfl
  rw [hSlotPre, hM1Rd MktOff.markPrice (by decide), hM1Rd MktOff.lastOracleSlot (by decide), hM1Rd MktOff.maxMoveBps (by decide),
      hM1Rd MktOff.oiLong (by decide), hM1Rd MktOff.oiShort (by decide), hM1Rd MktOff.rawBasisLong (by decide),
      hM1Rd MktOff.rawBasisShort (by decide), hM1Rd MktOff.adlLong (by decide), hM1Rd MktOff.adlShort (by decide),
      hM1Rd MktOff.kLong (by decide), hM1Rd MktOff.kShort (by decide), hM1Rd MktOff.fundingCfg (by decide),
      ← hM2Rd MktOff.markPrice (by decide), ← hM2Rd MktOff.lastOracleSlot (by decide),
      ← hM2Rd MktOff.kLong (by decide), ← hM2Rd MktOff.kShort (by decide)] at hR
  obtain ⟨_, hMp', hSl', hClamp, hKL, hKS, _, _, hUp, hDn, hFundDir, _, hZeroCfg⟩ := hR
  exact ⟨hMp', hSl', hClamp, hKL, hKS, hUp, hDn, hFundDir, fun hFc0 => let r := hZeroCfg hFc0; ⟨r.2.1, r.2.2.1, r.2.2.2.1⟩⟩

/-! ## Section 5: Example 5 — Exact Full Payout in a Healthy Live Market -/

/-- **Proof A, Example 5 (`proofA_healthy_market_full_pot_pays_exact_claim`)**:
    When `pot ≥ totalClaims` in an active market, `realizeWinnerPnl` pays exact `claim` (not `≤`)
    and `creditMarketFromLoser` obeys exact senior insurance repayment `repay = min cashIn fronted`. -/
theorem proofA_healthy_market_full_pot_pays_exact_claim :
    (∀ (dData mData fData claim remPnl : UInt64) (forceHaircut : Bool) (s s' : SvmState),
      8 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ dData.toNat → s.stackSp.toNat ≤ mData.toNat → s.stackSp.toNat ≤ fData.toNat →
      dData.toNat + DexOff.size.toNat ≤ 2 ^ 64 → mData.toNat + MktOff.size.toNat ≤ 2 ^ 64 → fData.toNat + PflOff.size.toNat ≤ 2 ^ 64 →
      (dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨ mData.toNat + MktOff.size.toNat ≤ dData.toNat) →
      (dData.toNat + DexOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ dData.toNat) →
      (mData.toNat + MktOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ mData.toNat) →
      Program.realizeWinnerPnl dData mData fData claim forceHaircut s = .ok remPnl s' →
      s.readU8 (mData + MktOff.status) = STATUS_ACTIVE →
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat ≤ (s.readU64 (mData + MktOff.realizedPool)).toNat →
      0 < (s.readU64 (mData + MktOff.totalPosPnl)).toNat → 0 < claim.toNat →
      remPnl = 0 ∧
      (s'.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + claim.toNat ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat = (s.readU64 (mData + MktOff.insurance)).toNat ∧
      (s'.readU64 (mData + MktOff.insFronted)).toNat = (s.readU64 (mData + MktOff.insFronted)).toNat ∧
      (claim.toNat ≤ (s.readU64 (mData + MktOff.totalPosPnl)).toNat →
        (s.readU64 (mData + MktOff.realizedPool)).toNat - claim.toNat ≥ (s.readU64 (mData + MktOff.totalPosPnl)).toNat - claim.toNat)) ∧
    (∀ (dData mData cashIn : UInt64) (s s' : SvmState),
      dData.toNat + DexOff.size.toNat ≤ 2 ^ 64 → mData.toNat + MktOff.size.toNat ≤ 2 ^ 64 →
      (dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨ mData.toNat + MktOff.size.toNat ≤ dData.toNat) →
      Program.creditMarketFromLoser dData mData cashIn s = .ok () s' →
      let ins := (s.readU64 (mData + MktOff.insurance)).toNat; let fronted := (s.readU64 (mData + MktOff.insFronted)).toNat
      let rPool := (s.readU64 (mData + MktOff.realizedPool)).toNat; let repay := min cashIn.toNat fronted; let poolAdd := cashIn.toNat - repay
      (s'.readU64 (mData + MktOff.insurance)).toNat = ins + repay ∧ (s'.readU64 (mData + MktOff.insFronted)).toNat = fronted - repay ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat = rPool + poolAdd ∧ (0 < poolAdd → (s'.readU64 (mData + MktOff.insFronted)).toNat = 0)) := by
  refine ⟨?_, ?_⟩
  · intro dData mData fData claim remPnl fh s s' hSp hDA hMA hPA hDO hMO hPO hDM hDF hMF hOk hAct hCov hTot hCl
    have hR := (T10.compiled_realizeWinnerPnl_exact_payout_and_fronting_guards dData mData fData claim remPnl fh s s'
      hSp hDA hMA hPA hDO hMO hPO hDM hDF hMF hOk).1 ⟨hAct, hCov, hTot, hCl⟩
    exact ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, fun _ => by omega⟩
  · intro dData mData cashIn s s' hDO hMO hDM hOk
    have hC := T10.compiled_creditMarketFromLoser_senior_repayment dData mData cashIn s s' hDO hMO hDM hOk
    exact ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.2.2.2.1⟩

/-! ## Section 6: §7 Creation Margin Rules → 5-Move Keeper Window (`Op 2`) -/

/-- **Proof A, §7 Bonus Part 1 (`proofA_op2_createMarket_exports_margin_rules`)**:
    Directly on compiled `Program.handleCreateMarket`, enforces `k5MoveBps + liqAtP5 ≤ mmBps`
    (hence `5 * maxMoveBps + liqFeeBps ≤ mmBps`), `mmBps + maxMoveBps ≤ imBps`, `liqFeeBps ≤ mmBps`,
    `maxMoveBps ≤ 1500`, `tradeFeeBps ≤ 1000`, and Issue `#20` open spread cap bounds. -/
theorem proofA_op2_createMarket_exports_margin_rules
    {input : Ptr} {s s' : SvmState} (hCall : Program.handleCreateMarket input s = .ok () s') :
    ∃ (dex mkt mint oracleAuth creatorRaw : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parse5 input s = .ok (dex, mkt, mint, oracleAuth, creatorRaw, ix, progId) s ∧ 81 ≤ ix.len.toNat ∧
      let imBps := (s.readU64 (ix.ptr + 9)).toNat; let mmBps := (s.readU64 (ix.ptr + 17)).toNat
      let liqFeeBps := (s.readU64 (ix.ptr + 25)).toNat; let tradeFeeBps := (s.readU64 (ix.ptr + 33)).toNat
      let maxMoveBps := (s.readU64 (ix.ptr + 41)).toNat
      let k5MoveBps := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
      let liqAtP5 := liqFeeBps + (liqFeeBps * k5MoveBps + 9999) / 10000
      0 < mmBps ∧ mmBps < imBps ∧ imBps ≤ BPS_DEN.toNat ∧ liqFeeBps ≤ mmBps ∧ maxMoveBps ≤ 1500 ∧ tradeFeeBps ≤ 1000 ∧
      k5MoveBps + liqAtP5 ≤ mmBps ∧ 5 * maxMoveBps + liqFeeBps ≤ mmBps ∧ mmBps + maxMoveBps ≤ imBps ∧
      (let openCap := min (8 * maxMoveBps) (imBps - mmBps)
       maxMoveBps ≤ openCap ∧ mmBps + openCap ≤ imBps ∧ openCap ≤ 8 * maxMoveBps) := by
  unfold Program.handleCreateMarket at hCall
  rcases bind_pureM_ok (PureM.parse5 input) hCall with ⟨⟨dex, mkt, mint, oracleAuth, creatorRaw, ix, progId⟩, hP5, hCall⟩
  stepPure hCall (pureM_prog_requireNonDup _); stepPure hCall (pureM_prog_requireNonDup _); stepPure hCall (pureM_prog_requireNonDup _); stepPure hCall (pureM_prog_requireNonDup _)
  stepPure hCall (PureM.resolveDup _ _ _ _); have ⟨hIx81B, hCall⟩ := bind_require_ok hCall
  stepPure hCall (pureM_prog_requireSigner _); stepPure hCall (pureM_prog_requireWritable _); stepPure hCall (pureM_prog_checkOwnedMagic _ _ _ _)
  have hFreshPure : PureM (Program.checkFreshAccount mkt progId MktOff.size) := by
    unfold Program.checkFreshAccount
    exact PureM.bind (pureM_prog_requireWritable _) fun _ => PureM.bind (pureM_prog_requireKeyEq _ _ _) fun _ =>
      PureM.bind (PureM.dataLen _) fun _ => PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.loadU32 _ _) fun _ => PureM.require _ _
  stepPure hCall hFreshPure; stepPure hCall (pureM_prog_requireKeyEq _ _ _)
  stepLoad64 hCall; stepLoad64 hCall; stepLoad64 hCall; stepLoad64 hCall; stepLoad64 hCall
  stepLoad64 hCall; stepLoad64 hCall; stepLoad64 hCall; stepLoad64 hCall; stepLoad64 hCall
  have hFcPure : PureM (if ix.len ≥ 121 then loadU64 ix.ptr 113 else pure 0) := by split; exact PureM.loadU64 _ _; exact PureM.pure _
  have hMfPure : PureM (if ix.len ≥ 123 then loadU16 ix.ptr 121 else pure 0) := by split; exact PureM.loadU16 _ _; exact PureM.pure _
  rcases do_if_val_jp_ok hCall with ⟨_, sFc, hFc, hCall⟩; have := hFcPure _ _ _ hFc; subst sFc
  rcases do_if_val_jp_ok hCall with ⟨_, sMf, hMf, hCall⟩; have := hMfPure _ _ _ hMf; subst sMf
  stepReq hCall; stepReq hCall
  have hPzPure : PureM (Program.pubkeyIsZero (ix.ptr + 81)) := by
    unfold Program.pubkeyIsZero
    exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
      PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ => PureM.pure _
  have hCall := do_if_req_pure_req_jp_ok (PureM.require _ _) hPzPure (fun _ => PureM.require _ _) hCall
  stepReq hCall; stepReq hCall; have ⟨hMmImB, hCall⟩ := bind_require_ok hCall; have ⟨hLiqMmB, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨sumK5, hSumK5, hCall⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨sumMm, hSumMm, hCall⟩
  have ⟨hRuleB, hCall⟩ := bind_require_ok hCall; have ⟨hTfMaxB, _⟩ := bind_require_ok hCall
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hMmImB hLiqMmB hRuleB hTfMaxB
  have hMmPos : 0 < (s.readU64 (ix.ptr + 17)).toNat := UInt64.lt_iff_toNat_lt.mp hMmImB.1.1
  have hMmLtIm : (s.readU64 (ix.ptr + 17)).toNat < (s.readU64 (ix.ptr + 9)).toNat := UInt64.lt_iff_toNat_lt.mp hMmImB.1.2
  have hImLe : (s.readU64 (ix.ptr + 9)).toNat ≤ BPS_DEN.toNat := UInt64.le_iff_toNat_le.mp hMmImB.2
  have hLiqLe : (s.readU64 (ix.ptr + 25)).toNat ≤ (s.readU64 (ix.ptr + 17)).toNat := UInt64.le_iff_toNat_le.mp hLiqMmB.1
  have hMaxM : (s.readU64 (ix.ptr + 41)).toNat ≤ 1500 := UInt64.le_iff_toNat_le.mp hLiqMmB.2
  have hTfLe : (s.readU64 (ix.ptr + 33)).toNat ≤ 1000 := UInt64.le_iff_toNat_le.mp hTfMaxB.1.1
  have hBps : BPS_DEN.toNat = 10000 := rfl; let mU := s.readU64 (ix.ptr + 41); let fU := s.readU64 (ix.ptr + 25)
  have hMaxM' : mU.toNat ≤ 1500 := hMaxM; have hLiqLe' : fU.toNat ≤ (s.readU64 (ix.ptr + 17)).toNat := hLiqLe
  have hK5Eq : (5 * mU + (mU * mU * 12 + 9999) / 10000).toNat = 5 * mU.toNat + (mU.toNat * mU.toNat * 12 + 9999) / 10000 := by
    have hM2 := Nat.mul_le_mul hMaxM' hMaxM'
    have h5n : (5 : UInt64).toNat = 5 := rfl; have h12n : (12 : UInt64).toNat = 12 := rfl; have h9n : (9999 : UInt64).toNat = 9999 := rfl; have h10kn : (10000 : UInt64).toNat = 10000 := rfl
    have h5m : (5 * mU).toNat = 5 * mU.toNat := by rw [UInt64.toNat_mul, h5n, Nat.mod_eq_of_lt (by omega)]
    have hmm : (mU * mU).toNat = mU.toNat * mU.toNat := by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    have hmm12 : (mU * mU * 12).toNat = mU.toNat * mU.toNat * 12 := by rw [UInt64.toNat_mul, hmm, h12n, Nat.mod_eq_of_lt (by omega)]
    have hNum : (mU * mU * 12 + 9999).toNat = mU.toNat * mU.toNat * 12 + 9999 := by rw [u64_add_toNat_noWrap (by rw [hmm12, h9n]; omega), hmm12, h9n]
    have hDiv : ((mU * mU * 12 + 9999) / 10000).toNat = (mU.toNat * mU.toNat * 12 + 9999) / 10000 := by rw [UInt64.toNat_div, hNum, h10kn]
    rw [u64_add_toNat_noWrap (by rw [h5m, hDiv]; omega), h5m, hDiv]
  have hK5Le : (5 * mU + (mU * mU * 12 + 9999) / 10000).toNat ≤ 10200 := by rw [hK5Eq]; have := Nat.mul_le_mul hMaxM' hMaxM'; omega
  have hLiq5Eq : (fU + (fU * (5 * mU + (mU * mU * 12 + 9999) / 10000) + 9999) / 10000).toNat =
      fU.toNat + (fU.toNat * (5 * mU.toNat + (mU.toNat * mU.toNat * 12 + 9999) / 10000) + 9999) / 10000 := by
    have h9n : (9999 : UInt64).toNat = 9999 := rfl; have h10kn : (10000 : UInt64).toNat = 10000 := rfl
    have hProd := Nat.mul_le_mul (show fU.toNat ≤ 10000 by omega) hK5Le
    have hMul : (fU * (5 * mU + (mU * mU * 12 + 9999) / 10000)).toNat = fU.toNat * (5 * mU.toNat + (mU.toNat * mU.toNat * 12 + 9999) / 10000) := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega), hK5Eq]
    rw [hK5Eq] at hProd
    have hNum : (fU * (5 * mU + (mU * mU * 12 + 9999) / 10000) + 9999).toNat = fU.toNat * (5 * mU.toNat + (mU.toNat * mU.toNat * 12 + 9999) / 10000) + 9999 := by
      rw [u64_add_toNat_noWrap (by rw [hMul, h9n]; omega), hMul, h9n]
    have hDiv : ((fU * (5 * mU + (mU * mU * 12 + 9999) / 10000) + 9999) / 10000).toNat = (fU.toNat * (5 * mU.toNat + (mU.toNat * mU.toNat * 12 + 9999) / 10000) + 9999) / 10000 := by
      rw [UInt64.toNat_div, hNum, h10kn]
    rw [u64_add_toNat_noWrap (by rw [hDiv]; omega), hDiv]
  have hK5SumLe : (5 * mU.toNat + (mU.toNat * mU.toNat * 12 + 9999) / 10000) +
      (fU.toNat + (fU.toNat * (5 * mU.toNat + (mU.toNat * mU.toNat * 12 + 9999) / 10000) + 9999) / 10000) ≤ (s.readU64 (ix.ptr + 17)).toNat := by
    have hLe := UInt64.le_iff_toNat_le.mp hRuleB.1; rw [((checkedAdd64_ok_iff ..).mp hSumK5).2.2.1, hK5Eq, hLiq5Eq] at hLe; exact hLe
  have hImGap : (s.readU64 (ix.ptr + 17)).toNat + mU.toNat ≤ (s.readU64 (ix.ptr + 9)).toNat := by
    have hLe := UInt64.le_iff_toNat_le.mp hRuleB.2; rw [((checkedAdd64_ok_iff ..).mp hSumMm).2.2.1] at hLe; exact hLe
  exact ⟨dex, mkt, mint, oracleAuth, creatorRaw, ix, progId, hP5, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIx81B),
    hMmPos, hMmLtIm, hImLe, hLiqLe, hMaxM, hTfLe, hK5SumLe, by dsimp only [mU, fU] at hK5SumLe; omega, hImGap, T7T8.issue20_openSpreadCapBps_bounds _ _ _ hImGap⟩

private theorem bernoulli_sub_pow (D m : Nat) : ∀ n : Nat, n * m ≤ D → D ^ n * (D - n * m) ≤ D * (D - m) ^ n := by
  intro n; induction n with
  | zero => intro _; simp
  | succ k ih =>
    intro hkm; have hkm' : k * m ≤ D := by rw [Nat.succ_mul] at hkm; omega
    have hQuad : D * (D - (k + 1) * m) ≤ (D - k * m) * (D - m) := by
      have h1 : D * ((k + 1) * m) = k * m * D + D * m := by rw [Nat.succ_mul, Nat.mul_add, Nat.mul_comm D (k * m)]
      have h2 : (D - k * m) * (D - m) = D * D - k * m * D - (D * m - k * m * m) := by rw [Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.sub_mul]
      have := Nat.mul_le_mul_right D hkm'; have := Nat.mul_le_mul_right m hkm'
      have : k * m * D + D * m ≤ D * D := by have := Nat.mul_le_mul_right D hkm; rw [Nat.succ_mul, Nat.add_mul, Nat.mul_comm m D] at this; exact this
      rw [Nat.mul_sub_left_distrib, h1, h2]; omega
    calc D ^ (k + 1) * (D - (k + 1) * m) = D ^ k * (D * (D - (k + 1) * m)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ D ^ k * ((D - k * m) * (D - m)) := Nat.mul_le_mul_left _ hQuad
      _ = (D ^ k * (D - k * m)) * (D - m) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (D * (D - m) ^ k) * (D - m) := Nat.mul_le_mul_right _ (ih hkm')
      _ = D * (D - m) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

private theorem pow5_add_expand (a b : Nat) :
    (a + b) ^ 5 = a ^ 5 + 5 * a ^ 4 * b + 10 * a ^ 3 * (b * b) + 10 * a ^ 2 * (b * b * b) + 5 * a * (b * b * b * b) + b * b * b * b * b := by
  have h2 : (a + b) ^ 2 = a * a + 2 * (a * b) + b * b := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; have : b * a = a * b := Nat.mul_comm b a; omega
  have h3 : (a + b) ^ 3 = a * a * a + 3 * (a * a * b) + 3 * (a * b * b) + b * b * b := by
    rw [Nat.pow_succ, h2, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have : 2 * (a * b) * a = 2 * (a * a * b) := by ac_rfl
    have : 2 * (a * b) * b = 2 * (a * b * b) := by ac_rfl
    have : b * b * a = a * b * b := by ac_rfl
    omega
  have h4 : (a + b) ^ 4 = a * a * a * a + 4 * (a * a * a * b) + 6 * (a * a * b * b) + 4 * (a * b * b * b) + b * b * b * b := by
    rw [Nat.pow_succ, h3, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have : 3 * (a * a * b) * a = 3 * (a * a * a * b) := by ac_rfl
    have : 3 * (a * a * b) * b = 3 * (a * a * b * b) := by ac_rfl
    have : 3 * (a * b * b) * a = 3 * (a * a * b * b) := by ac_rfl
    have : 3 * (a * b * b) * b = 3 * (a * b * b * b) := by ac_rfl
    have : b * b * b * a = a * b * b * b := by ac_rfl
    omega
  rw [Nat.pow_succ, h4, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have hA5 : a * a * a * a * a = a ^ 5 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hA4 : a * a * a * a * b = a ^ 4 * b := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have : 4 * (a * a * a * b) * a = 4 * (a ^ 4 * b) := by rw [← hA4]; ac_rfl
  have : 5 * a ^ 4 * b = 5 * (a ^ 4 * b) := Nat.mul_assoc _ _ _
  have : 4 * (a * a * a * b) * b = 4 * (a ^ 3 * (b * b)) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have : 6 * (a * a * b * b) * a = 6 * (a ^ 3 * (b * b)) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have : 10 * a ^ 3 * (b * b) = 10 * (a ^ 3 * (b * b)) := Nat.mul_assoc _ _ _
  have : 6 * (a * a * b * b) * b = 6 * (a ^ 2 * (b * b * b)) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have : 4 * (a * b * b * b) * a = 4 * (a ^ 2 * (b * b * b)) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have : 10 * a ^ 2 * (b * b * b) = 10 * (a ^ 2 * (b * b * b)) := Nat.mul_assoc _ _ _
  have : 4 * (a * b * b * b) * b = 4 * (a * (b * b * b * b)) := by ac_rfl
  have : b * b * b * b * a = a * (b * b * b * b) := by ac_rfl
  have : 5 * a * (b * b * b * b) = 5 * (a * (b * b * b * b)) := Nat.mul_assoc _ _ _; omega

/-- **Proof A, §7 Bonus Part 2 (`proofA_creation_rules_imply_five_move_keeper_window`)**:
    For EVERY market passing `handleCreateMarket`'s margin rules, universal upward & downward
    5-move compounded domination holds and ANY 5 clamped moves + post-jump `liqFee` stay inside `eq₀`. -/
theorem proofA_creation_rules_imply_five_move_keeper_window
    (P : Nat → Nat) (qty m f mmBps eq₀ liqFee : Nat)
    (hmLe : m ≤ 1500) (hfLe : f ≤ mmBps) (hmmLe : mmBps ≤ BPS_DEN.toNat)
    (hK5 : let k5 := 5 * m + (m * m * 12 + 9999) / 10000; k5 + (f + (f * k5 + 9999) / 10000) ≤ mmBps)
    (hStep : ∀ i, MathSpecs.natAbsDiff (P (i + 1)) (P i) ≤ (P i * m) / BPS_DEN.toNat)
    (hMm : (T7T8.ceilDiv (qty * P 0) POS_SCALE.toNat * mmBps) / BPS_DEN.toNat ≤ eq₀)
    (hFee : liqFee ≤ ((qty * P 5) / POS_SCALE.toNat * f) / BPS_DEN.toNat) :
    (BPS_DEN.toNat + m) ^ 5 * (BPS_DEN.toNat + f) ≤ BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat + mmBps) ∧
    BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - mmBps) ≤ (BPS_DEN.toNat - m) ^ 5 * (BPS_DEN.toNat - f) ∧
    let loss₅ := (qty * MathSpecs.natAbsDiff (P 5) (P 0)) / POS_SCALE.toNat
    loss₅ ≤ eq₀ ∧ loss₅ + liqFee ≤ eq₀ := by
  have hDVal : BPS_DEN.toNat = 10000 := rfl; let k5 := 5 * m + (m * m * 12 + 9999) / 10000; let l5 := f + (f * k5 + 9999) / 10000
  have hBpsPos : 0 < BPS_DEN.toNat := by decide
  have hScalePos : 0 < POS_SCALE.toNat := by decide
  have hPowPos : 0 < BPS_DEN.toNat ^ 5 := Nat.pow_pos hBpsPos
  have hPow5Up : (BPS_DEN.toNat + m) ^ 5 ≤ BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat + k5) := by
    have hCeil1 : m * m * 12 ≤ 10000 * ((m * m * 12 + 9999) / 10000) := by omega
    have hM3 : m * m * m ≤ 1500 * (m * m) := by rw [Nat.mul_comm 1500]; exact Nat.mul_le_mul_left _ hmLe
    have hM4 : m * m * m * m ≤ 2250000 * (m * m) := by calc m * m * m * m = (m * m) * (m * m) := by ac_rfl
      _ ≤ (1500 * 1500) * (m * m) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hmLe hmLe)
    have hM5 : m * m * m * m * m ≤ 3375000000 * (m * m) := by calc m * m * m * m * m = (m * m * m) * (m * m) := by ac_rfl
      _ ≤ (1500 * 1500 * 1500) * (m * m) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hmLe hmLe) hmLe)
    have hBound2 : 10 * 10000 ^ 3 * (m * m) + 10 * 10000 ^ 2 * (m * m * m) + 5 * 10000 * (m * m * m * m) + m * m * m * m * m ≤ 12 * 10000 ^ 3 * (m * m) := by
      have := Nat.mul_le_mul_left (10 * 10000 ^ 2) hM3; have := Nat.mul_le_mul_left (5 * 10000) hM4; omega
    have hCeilScaled : 12 * 10000 ^ 3 * (m * m) ≤ 10000 ^ 4 * ((m * m * 12 + 9999) / 10000) := by
      calc 12 * 10000 ^ 3 * (m * m) = 10000 ^ 3 * (m * m * 12) := by ac_rfl
        _ ≤ 10000 ^ 3 * (10000 * ((m * m * 12 + 9999) / 10000)) := Nat.mul_le_mul_left _ hCeil1
        _ = 10000 ^ 4 * ((m * m * 12 + 9999) / 10000) := by rw [← Nat.mul_assoc]
    rw [hDVal, pow5_add_expand 10000 m]; dsimp only [k5]; rw [Nat.mul_add, Nat.mul_add]
    have : (10000 : Nat) ^ 4 * (5 * m) = 5 * 10000 ^ 4 * m := by ac_rfl
    omega
  have hUpPoly : (BPS_DEN.toNat + m) ^ 5 * (BPS_DEN.toNat + f) ≤ BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat + mmBps) := by
    have hCeil2 : f * k5 ≤ 10000 * ((f * k5 + 9999) / 10000) := by omega
    have hProd : (10000 + k5) * (10000 + f) ≤ 10000 * (10000 + mmBps) := by
      have : (10000 + k5) * (10000 + f) = 10000 * 10000 + 10000 * f + k5 * 10000 + k5 * f := by simp only [Nat.add_mul, Nat.mul_add]; omega
      have : 10000 * (10000 + (k5 + l5)) = 10000 * 10000 + 10000 * k5 + 10000 * f + 10000 * ((f * k5 + 9999) / 10000) := by dsimp only [l5]; simp only [Nat.mul_add]; omega
      have := Nat.mul_le_mul_left 10000 (show 10000 + (k5 + l5) ≤ 10000 + mmBps by dsimp only [k5, l5] at hK5 ⊢; omega)
      have : k5 * 10000 = 10000 * k5 := Nat.mul_comm _ _; have : k5 * f = f * k5 := Nat.mul_comm _ _; omega
    calc (BPS_DEN.toNat + m) ^ 5 * (BPS_DEN.toNat + f) ≤ BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat + k5) * (BPS_DEN.toNat + f) := Nat.mul_le_mul_right _ hPow5Up
      _ = BPS_DEN.toNat ^ 4 * ((BPS_DEN.toNat + k5) * (BPS_DEN.toNat + f)) := Nat.mul_assoc _ _ _
      _ ≤ BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat * (BPS_DEN.toNat + mmBps)) := Nat.mul_le_mul_left _ (by rw [hDVal]; exact hProd)
      _ = BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat + mmBps) := by rw [← Nat.mul_assoc, ← Nat.pow_succ]
  have hDnPoly : BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - mmBps) ≤ (BPS_DEN.toNat - m) ^ 5 * (BPS_DEN.toNat - f) := by
    have h5mf : 5 * m + f ≤ mmBps := by dsimp only [k5, l5] at hK5; omega
    have hBern' : BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat - 5 * m) ≤ (BPS_DEN.toNat - m) ^ 5 := by
      apply Nat.le_of_mul_le_mul_left _ hBpsPos
      calc BPS_DEN.toNat * (BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat - 5 * m)) = BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - 5 * m) := by rw [← Nat.mul_assoc, Nat.mul_comm BPS_DEN.toNat (BPS_DEN.toNat ^ 4), ← Nat.pow_succ]
        _ ≤ BPS_DEN.toNat * (BPS_DEN.toNat - m) ^ 5 := bernoulli_sub_pow BPS_DEN.toNat m 5 (by omega)
    have hQuad : BPS_DEN.toNat * (BPS_DEN.toNat - (5 * m + f)) ≤ (BPS_DEN.toNat - 5 * m) * (BPS_DEN.toNat - f) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.sub_mul]
      have := Nat.mul_le_mul_right BPS_DEN.toNat (show 5 * m ≤ BPS_DEN.toNat by omega); have := Nat.mul_le_mul_right f (show 5 * m ≤ BPS_DEN.toNat by omega)
      have : BPS_DEN.toNat * (5 * m + f) = 5 * m * BPS_DEN.toNat + BPS_DEN.toNat * f := by rw [Nat.mul_add, Nat.mul_comm BPS_DEN.toNat (5 * m)]
      omega
    calc BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - mmBps) ≤ BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - (5 * m + f)) := Nat.mul_le_mul_left _ (by omega)
      _ = BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat * (BPS_DEN.toNat - (5 * m + f))) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ BPS_DEN.toNat ^ 4 * ((BPS_DEN.toNat - 5 * m) * (BPS_DEN.toNat - f)) := Nat.mul_le_mul_left _ hQuad
      _ = (BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat - 5 * m)) * (BPS_DEN.toNat - f) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (BPS_DEN.toNat - m) ^ 5 * (BPS_DEN.toNat - f) := Nat.mul_le_mul_right _ hBern'
  refine ⟨hUpPoly, hDnPoly, ?_⟩
  let not₀ := T7T8.ceilDiv (qty * P 0) POS_SCALE.toNat; have hNot0 : qty * P 0 ≤ not₀ * POS_SCALE.toNat := T7T8.mul_le_ceilDiv_mul hScalePos
  have hFeeLe : liqFee * BPS_DEN.toNat * POS_SCALE.toNat ≤ qty * P 5 * f := by
    calc liqFee * BPS_DEN.toNat * POS_SCALE.toNat ≤ ((qty * P 5) / POS_SCALE.toNat * f) * POS_SCALE.toNat := Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le hBpsPos).mp hFee)
      _ = ((qty * P 5) / POS_SCALE.toNat * POS_SCALE.toNat) * f := Nat.mul_right_comm _ _ _
      _ ≤ (qty * P 5) * f := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  let loss₅ := (qty * MathSpecs.natAbsDiff (P 5) (P 0)) / POS_SCALE.toNat
  have hLossLe : loss₅ * BPS_DEN.toNat * POS_SCALE.toNat ≤ qty * MathSpecs.natAbsDiff (P 5) (P 0) * BPS_DEN.toNat := by
    calc loss₅ * BPS_DEN.toNat * POS_SCALE.toNat = (loss₅ * POS_SCALE.toNat) * BPS_DEN.toNat := Nat.mul_right_comm _ _ _
      _ ≤ qty * MathSpecs.natAbsDiff (P 5) (P 0) * BPS_DEN.toNat := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have hSumLe : loss₅ + liqFee ≤ (not₀ * mmBps) / BPS_DEN.toNat := by
    apply (Nat.le_div_iff_mul_le hBpsPos).mpr; refine Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right ?_ hPowPos) hScalePos
    have hMain : (qty * MathSpecs.natAbsDiff (P 5) (P 0) * BPS_DEN.toNat + qty * P 5 * f) * BPS_DEN.toNat ^ 5 ≤ qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 := by
      by_cases hDir : P 0 ≤ P 5
      · have hDiff : MathSpecs.natAbsDiff (P 5) (P 0) = P 5 - P 0 := by unfold MathSpecs.natAbsDiff; simp [hDir]
        have hUp5 : P 5 * BPS_DEN.toNat ^ 5 ≤ P 0 * (BPS_DEN.toNat + m) ^ 5 := T7T8.oracle_clamp_step_compound P m (fun i => by
          have hi := hStep i; by_cases hge : P (i + 1) ≥ P i
          · have hd : MathSpecs.natAbsDiff (P (i + 1)) (P i) = P (i + 1) - P i := by unfold MathSpecs.natAbsDiff; simp [hge]
            rw [hd] at hi; have h1 := Nat.mul_le_mul_right BPS_DEN.toNat hi; have := Nat.div_mul_le_self (P i * m) BPS_DEN.toNat
            rw [Nat.sub_mul] at h1; have := Nat.mul_le_mul_right BPS_DEN.toNat hge; rw [Nat.mul_add]; omega
          · have := Nat.mul_le_mul_right BPS_DEN.toNat (show P (i + 1) ≤ P i by omega)
            have := Nat.mul_le_mul_left (P i) (show BPS_DEN.toNat ≤ BPS_DEN.toNat + m by omega); omega) 5
        have hSub : qty * (P 5 - P 0) * BPS_DEN.toNat + qty * P 5 * f = qty * P 5 * (BPS_DEN.toNat + f) - qty * P 0 * BPS_DEN.toNat := by
          rw [Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.mul_add]; have := Nat.mul_le_mul_right BPS_DEN.toNat (Nat.mul_le_mul_left qty hDir); omega
        rw [hDiff, hSub, Nat.sub_mul]
        have : qty * P 5 * (BPS_DEN.toNat + f) * BPS_DEN.toNat ^ 5 ≤ qty * P 0 * ((BPS_DEN.toNat + m) ^ 5 * (BPS_DEN.toNat + f)) := by
          calc qty * P 5 * (BPS_DEN.toNat + f) * BPS_DEN.toNat ^ 5 = qty * (P 5 * BPS_DEN.toNat ^ 5) * (BPS_DEN.toNat + f) := by ac_rfl
            _ ≤ qty * (P 0 * (BPS_DEN.toNat + m) ^ 5) * (BPS_DEN.toNat + f) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hUp5)
            _ = qty * P 0 * ((BPS_DEN.toNat + m) ^ 5 * (BPS_DEN.toNat + f)) := by ac_rfl
        have := Nat.mul_le_mul_left (qty * P 0) hUpPoly
        have : qty * P 0 * (BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat + mmBps)) = qty * P 0 * BPS_DEN.toNat * BPS_DEN.toNat ^ 5 + qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 := by rw [Nat.mul_add, Nat.mul_add]; ac_rfl
        omega
      · have hLt : P 5 < P 0 := Nat.lt_of_not_ge hDir
        have hDiff : MathSpecs.natAbsDiff (P 5) (P 0) = P 0 - P 5 := by
          unfold MathSpecs.natAbsDiff; by_cases hge : P 5 ≥ P 0
          · omega
          · simp [hge]
        have hDn5 : P 0 * (BPS_DEN.toNat - m) ^ 5 ≤ P 5 * BPS_DEN.toNat ^ 5 := T7T8.oracle_clamp_down_compound P m (fun i => by
          have hi := hStep i; by_cases hle : P (i + 1) ≤ P i
          · have hd : MathSpecs.natAbsDiff (P (i + 1)) (P i) = P i - P (i + 1) := by
              unfold MathSpecs.natAbsDiff; by_cases hge : P (i + 1) ≥ P i
              · simp [hge]; omega
              · simp [hge]
            rw [hd] at hi; have h1 := Nat.mul_le_mul_right BPS_DEN.toNat hi; have := Nat.div_mul_le_self (P i * m) BPS_DEN.toNat
            rw [Nat.sub_mul] at h1; have := Nat.mul_le_mul_right BPS_DEN.toNat hle; rw [Nat.mul_sub_left_distrib]; omega
          · have := Nat.mul_le_mul_right BPS_DEN.toNat (show P i ≤ P (i + 1) by omega)
            have := Nat.mul_le_mul_left (P i) (Nat.sub_le BPS_DEN.toNat m); omega) 5
        have hSub : qty * (P 0 - P 5) * BPS_DEN.toNat + qty * P 5 * f = qty * P 0 * BPS_DEN.toNat - qty * P 5 * (BPS_DEN.toNat - f) := by
          rw [Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.mul_sub_left_distrib]
          have := Nat.mul_le_mul_left (qty * P 5) (show f ≤ BPS_DEN.toNat by omega)
          have := Nat.mul_le_mul_right BPS_DEN.toNat (Nat.mul_le_mul_left qty (Nat.le_of_lt hLt)); omega
        rw [hDiff, hSub, Nat.sub_mul]; have := Nat.mul_le_mul_left (qty * P 0) hDnPoly
        have : qty * P 0 * ((BPS_DEN.toNat - m) ^ 5 * (BPS_DEN.toNat - f)) ≤ qty * P 5 * (BPS_DEN.toNat - f) * BPS_DEN.toNat ^ 5 := by
          calc qty * P 0 * ((BPS_DEN.toNat - m) ^ 5 * (BPS_DEN.toNat - f)) = qty * (P 0 * (BPS_DEN.toNat - m) ^ 5) * (BPS_DEN.toNat - f) := by ac_rfl
            _ ≤ qty * (P 5 * BPS_DEN.toNat ^ 5) * (BPS_DEN.toNat - f) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hDn5)
            _ = qty * P 5 * (BPS_DEN.toNat - f) * BPS_DEN.toNat ^ 5 := by ac_rfl
        have : qty * P 0 * (BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - mmBps)) = qty * P 0 * BPS_DEN.toNat * BPS_DEN.toNat ^ 5 - qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; ac_rfl
        have : qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 ≤ qty * P 0 * BPS_DEN.toNat * BPS_DEN.toNat ^ 5 := by
          calc qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 = qty * P 0 * BPS_DEN.toNat ^ 5 * mmBps := by ac_rfl
            _ ≤ qty * P 0 * BPS_DEN.toNat ^ 5 * BPS_DEN.toNat := Nat.mul_le_mul_left _ hmmLe
            _ = qty * P 0 * BPS_DEN.toNat * BPS_DEN.toNat ^ 5 := by ac_rfl
        omega
    calc (loss₅ + liqFee) * BPS_DEN.toNat * POS_SCALE.toNat * BPS_DEN.toNat ^ 5
        = (loss₅ * BPS_DEN.toNat * POS_SCALE.toNat + liqFee * BPS_DEN.toNat * POS_SCALE.toNat) * BPS_DEN.toNat ^ 5 := by rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
      _ ≤ (qty * MathSpecs.natAbsDiff (P 5) (P 0) * BPS_DEN.toNat + qty * P 5 * f) * BPS_DEN.toNat ^ 5 := Nat.mul_le_mul_right _ (Nat.add_le_add hLossLe hFeeLe)
      _ ≤ qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 := hMain
      _ ≤ not₀ * POS_SCALE.toNat * mmBps * BPS_DEN.toNat ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hNot0)
      _ = not₀ * mmBps * POS_SCALE.toNat * BPS_DEN.toNat ^ 5 := by ac_rfl
  dsimp only [loss₅, not₀] at hSumLe; exact ⟨by omega, by omega⟩

/-! ## Section 7: Master Bundle Theorem (`proofA_exact_rules_bundle`) -/

/-- **Proof A Master Bundle (`proofA_exact_rules_bundle`)**:
    Single entrypoint bundling all 6 compiled Proof A guarantees (Examples 1–5 + §7 creation rule). -/
theorem proofA_exact_rules_bundle :
    (∀ (input : Ptr) (s s' : SvmState), StackRoom s 4096 → Program.handleLiquidate input s = .ok () s' →
      ∃ (dex mkt pfl : AccountView) (slotIdx sf : UInt64) (sSet : SvmState),
        let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
        let lp := Program.legPtrAt fData slotIdx
        DexPtrValid dData → MktPtrValid mData → PflPtrValid fData →
        spansDisjoint dData DexOff.size mData MktOff.size → spansDisjoint dData DexOff.size fData PflOff.size →
        spansDisjoint mData MktOff.size fData PflOff.size → sf = 0 →
        (sSet.readU64 (lp + LegOff.cachedMm)).toNat ≤
          (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (lp + LegOff.lockedMm)).toNat + (sSet.readU64 (lp + LegOff.posPnl)).toNat → False) ∧
    (∀ (ixPtr mcData : Ptr) (i execPrice fillQty : UInt64) (s s' : SvmState),
      Program.validateMatcherLeg (mcData + 16 + i * 16) (s.readU64 (ixPtr + (2 + i * 18 + 2))) (s.readU64 (ixPtr + (2 + i * 18 + 10)))
        (if (s.readU8 (ixPtr + (2 + i * 18)) != 1 && s.readU8 (ixPtr + (2 + i * 18 + 1)) != 0) ||
            (s.readU8 (ixPtr + (2 + i * 18)) == 1 && s.readU8 (ixPtr + (2 + i * 18 + 1)) == 0) then 1 else 0)
        s = .ok (execPrice, fillQty) s' → 0 < (s.readU64 (ixPtr + (2 + i * 18 + 10))).toNat →
      let mode := s.readU8 (ixPtr + (2 + i * 18)); let takerIsLong := s.readU8 (ixPtr + (2 + i * 18 + 1)); let limitPrice := s.readU64 (ixPtr + (2 + i * 18 + 10))
      (((mode ≠ 1 ∧ takerIsLong ≠ 0) ∨ (mode = 1 ∧ takerIsLong = 0)) → execPrice.toNat ≤ limitPrice.toNat) ∧
      (¬ ((mode ≠ 1 ∧ takerIsLong ≠ 0) ∨ (mode = 1 ∧ takerIsLong = 0)) → limitPrice.toNat ≤ execPrice.toNat)) ∧
    (∀ (mData posPnl rawB kSide entryK posPnl' : UInt64) (s s' : SvmState),
      8 ≤ s.stackSp.toNat → mData.toNat + MktOff.size.toNat ≤ 2 ^ 64 → s.stackSp.toNat ≤ mData.toNat → entryK.toNat < kSide.toNat →
      (do let rawGain ← Program.mulDiv64Sat rawB (kSide - entryK) (POS_SCALE * K_SCALE); Program.creditSatGain mData posPnl rawGain) s = .ok posPnl' s' →
      posPnl.toNat + (rawB.toNat * (kSide.toNat - entryK.toNat)) / (POS_SCALE.toNat * K_SCALE.toNat) < 2 ^ 64 →
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (rawB.toNat * (kSide.toNat - entryK.toNat)) / (POS_SCALE.toNat * K_SCALE.toNat) < 2 ^ 64 →
      posPnl'.toNat = posPnl.toNat + (rawB.toNat * (kSide.toNat - entryK.toNat)) / (POS_SCALE.toNat * K_SCALE.toNat)) ∧
    (∀ (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState),
      AgaveTxBounds c metas signers ix →
      Program.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost →
      ∃ (hLen : 2 ≤ metas.length) (m1 m2 : ChainAcct) (newPrice effFundE6 : UInt64),
        c.accts (metas[0]'(by omega)).key = some m1 ∧ (commitTx c metas signers sPost).accts (metas[0]'(by omega)).key = some m2 ∧
        ((0 < (acctMktOiLong m1).toNat ∨ 0 < (acctMktOiShort m1).toNat ∨ 0 < (acctMktRawBasisLong m1).toNat ∨ 0 < (acctMktRawBasisShort m1).toNat) →
          effFundE6 = 0 → (acctMktMarkPrice m1).toNat ≤ newPrice.toNat →
          (acctMktKLong m1).toNat ≤ (acctMktKLong m2).toNat ∧ (acctMktKShort m2).toNat ≤ (acctMktKShort m1).toNat)) ∧
    (∀ (dData mData fData claim remPnl : UInt64) (fh : Bool) (s s' : SvmState),
      8 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ dData.toNat → s.stackSp.toNat ≤ mData.toNat → s.stackSp.toNat ≤ fData.toNat →
      dData.toNat + DexOff.size.toNat ≤ 2 ^ 64 → mData.toNat + MktOff.size.toNat ≤ 2 ^ 64 → fData.toNat + PflOff.size.toNat ≤ 2 ^ 64 →
      (dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨ mData.toNat + MktOff.size.toNat ≤ dData.toNat) →
      (dData.toNat + DexOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ dData.toNat) →
      (mData.toNat + MktOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ mData.toNat) →
      Program.realizeWinnerPnl dData mData fData claim fh s = .ok remPnl s' → s.readU8 (mData + MktOff.status) = STATUS_ACTIVE →
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat ≤ (s.readU64 (mData + MktOff.realizedPool)).toNat →
      0 < (s.readU64 (mData + MktOff.totalPosPnl)).toNat → 0 < claim.toNat →
      remPnl = 0 ∧ (s'.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + claim.toNat) ∧
    (∀ (P : Nat → Nat) (qty m f mmBps eq₀ liqFee : Nat),
      m ≤ 1500 → f ≤ mmBps → mmBps ≤ BPS_DEN.toNat →
      (let k5 := 5 * m + (m * m * 12 + 9999) / 10000; k5 + (f + (f * k5 + 9999) / 10000) ≤ mmBps) →
      (∀ i, MathSpecs.natAbsDiff (P (i + 1)) (P i) ≤ (P i * m) / BPS_DEN.toNat) →
      (T7T8.ceilDiv (qty * P 0) POS_SCALE.toNat * mmBps) / BPS_DEN.toNat ≤ eq₀ →
      liqFee ≤ ((qty * P 5) / POS_SCALE.toNat * f) / BPS_DEN.toNat →
      (qty * MathSpecs.natAbsDiff (P 5) (P 0)) / POS_SCALE.toNat + liqFee ≤ eq₀) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro input s s' hSp hCall
    obtain ⟨dex, mkt, pfl, slotIdx, sf, sSet, h⟩ := proofA_op12_healthy_cannot_liquidate hSp hCall
    exact ⟨dex, mkt, pfl, slotIdx, sf, sSet, fun hd hm hf hDM hDF hMF => (h hd hm hf hDM hDF hMF).1⟩
  · intro ixPtr mcData i ep fq s s' hVal hLim
    exact (proofA_op11_op23_user_limit_price_exact.2.1 ixPtr mcData i ep fq s s' hVal).2.2.2.2.2.2.2 hLim
  · intro mData pp rawB kS eK pp' s s' hSp hOk hAb hWin hRun h1 h2
    exact ((proofA_settle_exact_gain_credited_k_scale mData pp rawB kS eK pp' s s' hSp hOk hAb hWin hRun).1 h1 h2).1
  · intro df c metas signers ix sPost hB hCall
    obtain ⟨hLen, m1, m2, np, _, efe, hM1, hM2, _, _, _, _, hLoaded⟩ :=
      proofA_op4_oracle_direction_chain_exact df c metas signers ix sPost hB hCall
    exact ⟨hLen, m1, m2, np, efe, hM1, hM2, fun hNE hE0 hUp => let r := (hLoaded hNE).2.2.2.2.2.1 hE0 hUp; ⟨r.1, r.2.2.1⟩⟩
  · intro dData mData fData claim remPnl fh s s' hSp hDA hMA hPA hDO hMO hPO hDM hDF hMF hOk hAct hCov hTot hCl
    have r := proofA_healthy_market_full_pot_pays_exact_claim.1 dData mData fData claim remPnl fh s s' hSp hDA hMA hPA hDO hMO hPO hDM hDF hMF hOk hAct hCov hTot hCl
    exact ⟨r.1, r.2.1⟩
  · intro P qty m f mmBps eq₀ liqFee hm hf hmm hK5 hSt hMm hFee
    exact (proofA_creation_rules_imply_five_move_keeper_window P qty m f mmBps eq₀ liqFee hm hf hmm hK5 hSt hMm hFee).2.2.2

end Percolator.Verify.ProofA_ExactRules
