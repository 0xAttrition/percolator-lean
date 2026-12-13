import Percolator.Verify.TypedVaultWithdrawFinal
import Percolator.Verify.TypedVaultAmmExit

/-!
Full constructive verification of `PercolatorVault.handleRequestWithdrawVault` (Op 5) and
`PercolatorVault.handleWithdrawVault` (Op 3), closing the two gaps left by the flat-vault `#82-B` proof:

1. **Path 1 (`withdrawDelaySlots > 0` queued exit)**:
   - `handleRequestWithdrawVault_exists` (`handleRequestWithdrawVault_delayed_exists`): constructive execution
     for vaults with `withdrawDelaySlots ≥ 0` (and `> 0`) and `0 ≤ k ≤ 8` open LP legs, recording
     `pendingWithdrawShares`, `withdrawUnlockSlot`, `withdrawRequestSlot`, `exitCapPayout`, and incrementing
     `vault.totalPendingShares`.
   - `handleWithdrawVault_delayed_exists`: constructive execution at `curSlot ≥ withdrawUnlockSlot`, burning
     `burnShares` from both receipt and vault totals, paying `min(livePayout, floor(burn * exitCapPayout / pending))`,
     and clearing the queue when `burnShares = pendingWithdrawShares` (or decrementing on partial withdrawal).
   - `vault_delayed_request_and_withdraw_succeeds` (and `vault_delayed_request_and_withdraw_pos_cross_tx`):
     full cross-transaction 2-step composition across `RequestWithdrawVault`, `CrossTxAccountSync` account-DB
     continuity (`vault` & `receipt` keys and full byte ranges), slot maturity, positive-payout Core CPI,
     and capped withdrawal.

2. **Path 2 (`nAccounts = 12 + 2 * k` accounts with `1 ≤ k ≤ 8` open LP legs)**:
   - `handleWithdrawVault_full_exists` & `handleWithdrawVault_open_lp_exists`: constructive execution of the entire
     `PercolatorVault.handleWithdrawVault` handler with a `WithdrawSafety` execution contract
     (`1 ≤ k ≤ 8` open active LP legs
     passing `loadFreshPvNav` / `verifyLegMarketEntryKLoop`), running the `7 + k` account Core
     `WithdrawCollateral` CPI via `appendTrailReadonlyLoop` and enforcing the compiled `5 × IM` exit gate for
     both `withdrawDelaySlots == 0` and matured `withdrawDelaySlots > 0`.
-/

namespace Percolator.Verify.TypedVaultWithdrawFull

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.TypedReduceOnlyForward Percolator.Verify.TypedReduceOnlyForwardStep
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal

/-! ### 1. Arithmetic, Exit Gate, Stack-Frame, and Trailing-Cursor Helpers -/

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  change SolanaM.bind m f s = f a t
  unfold SolanaM.bind
  rw [h]

private theorem bind_pure_ok {α : Type} {a : α} {f : α → SolanaM Unit} {s : SvmState} :
    (pure a >>= f) s = f a s := rfl

private theorem inAccMem_byte0 {p : Ptr} {w : Nat} (hw : 1 ≤ w) (m : inAccMem p w) : inAccMem p 1 := by
  have hm := m.2
  exact ⟨m.1, by omega⟩

private theorem avoid_byte0_88 {acc : Ptr} {W : Ptr → Prop}
    (av : CpiBufAuto.Avoids acc 88 W) : CpiBufAuto.Avoids acc 1 W := by
  intro x hx hwx
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have e88 : (88 : UInt64).toNat = 88 := rfl
  unfold inSpan at hx
  exact av x ⟨hx.1, by omega⟩ hwx

private theorem av_sub_acc {p sz off len : UInt64} {W : Ptr → Prop} (m : inAccMem p sz.toNat)
    (av : CpiBufAuto.Avoids p sz W) (ho : off.toNat + len.toNat ≤ sz.toNat) :
    CpiBufAuto.Avoids (p + off) len W := by
  have ad := m.add_toNat (off := off) (by omega)
  exact av_sub av (by omega) (by omega)

theorem exit_gate_of_five_mul {postIm postEq : UInt64}
    (h : 5 * postIm.toNat ≤ postEq.toNat) : postIm ≤ postEq / 5 := by
  refine UInt64.le_iff_toNat_le.mpr ?_
  rw [UInt64.toNat_div]
  have e5 : (5 : UInt64).toNat = 5 := rfl
  rw [e5]
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

theorem exit_gate_of_pre_equity {cap locked payout postIm : UInt64}
    (hfit : cap.toNat + locked.toNat < 2 ^ 64)
    (hle : payout.toNat ≤ cap.toNat + locked.toNat)
    (h5 : 5 * postIm.toNat ≤ (cap.toNat + locked.toNat) - payout.toNat) :
    postIm ≤ (cap + locked - payout) / 5 := by
  refine exit_gate_of_five_mul ?_
  have hadd : (cap + locked).toNat = cap.toNat + locked.toNat := u64_add_toNat_noWrap hfit
  have hsub : (cap + locked - payout).toNat = (cap + locked).toNat - payout.toNat := by
    refine u64_sub_toNat_noWrap ?_
    rw [hadd]
    exact hle
  omega

/-- Local stack-only run preserving `Plain` and eight-byte stack alignment, spending at most `k` stack bytes.
    Memory at or above the initial `stackSp` stays untouched, including previously allocated stack slots. -/
structure LocalStackRun (k : Nat) (s t : SvmState) : Prop where
  frame : MemStackOr s t (fun _ => False)
  plain : Plain s t
  step : StackStep s t k
  above : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x
  aligned : s.stackSp.toNat % 8 = 0 → t.stackSp.toNat % 8 = 0

theorem LocalStackRun.refl (s : SvmState) (k : Nat) : LocalStackRun k s s :=
  ⟨MemStackOr.refl _ _, Plain.refl s, StackStep.refl s k, fun _ _ => rfl, id⟩

theorem LocalStackRun.mono {j k : Nat} {s t : SvmState} (h : LocalStackRun j s t) (le : j ≤ k) :
    LocalStackRun k s t :=
  ⟨h.frame, h.plain, h.step.mono le, h.above, h.aligned⟩

theorem LocalStackRun.trans {j k : Nat} {s t u : SvmState}
    (h1 : LocalStackRun j s t) (h2 : LocalStackRun k t u) : LocalStackRun (j + k) s u := by
  refine ⟨h1.frame.trans_same h2.frame, h1.plain.trans h2.plain, h1.step.trans h2.step,
    fun x hx => ?_, h2.aligned ∘ h1.aligned⟩
  have hsp : t.stackSp.toNat ≤ s.stackSp.toNat := h1.step.2
  exact (h2.above x (by omega)).trans (h1.above x hx)

theorem PlainM.mulDivCeil (a b d : UInt64) : PlainM (LeanSVM.Math.mulDiv64Ceil a b d) 8 := by
  intro s q t hn h
  unfold LeanSVM.Math.mulDiv64Ceil at h
  by_cases hd : (d != 0) = true
  · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, hd, ↓reduceIte, SolanaM.pure] at h
    by_cases hz : (a == 0 || b == 0) = true
    · simp only [hz, ↓reduceIte] at h
      cases h
      exact ⟨Plain.refl _, StackStep.refl _ _⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      unfold SolanaM.bind at h
      cases hmd : LeanSVM.Math.mulDiv64 a b d s with
      | err c st =>
        rw [hmd] at h
        cases h
      | ok q0 s1 =>
        rw [hmd] at h
        dsimp only at h
        have pm1 := PlainM.mulDiv a b d s q0 s1 hn hmd
        split at h
        · split at h
          · cases h
            exact pm1
          · have hs' := PureM.checkedAdd64 q0 1 s1 q t h
            subst hs'
            exact pm1
        · split at h
          · cases h
            exact pm1
          · have hs' := PureM.checkedAdd64 q0 1 s1 q t h
            subst hs'
            exact pm1
  · simp only [Bind.bind, SolanaM.bind, SolanaM.require, hd, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
    cases h

theorem mulDiv64Ceil_local {a b d : UInt64} {s : SvmState} (nz : d ≠ 0)
    (bound : ceilMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8) :
    ∃ r t, LeanSVM.Math.mulDiv64Ceil a b d s = .ok r t ∧
      r.toNat = ceilMulDiv a.toNat b.toNat d.toNat ∧ LocalStackRun 8 s t := by
  obtain ⟨r, t, run, val, _, step, frame, _⟩ := mulDiv64Ceil_succeeds_full a b d s nz bound room
  have ⟨_, _, sp, abv⟩ := LeanSVM.Math.mulDiv64Ceil_ok_spec a b d r s t room.1 run
  have pm := PlainM.mulDivCeil a b d s r t room.1 run
  refine ⟨r, t, run, val, ⟨fun x hx => frame x (fun h => hx (Or.inl h)), pm.1, step, fun x hx => ?_, ?_⟩⟩
  · exact abv x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))
  · intro ha
    rcases sp with hs | hs
    · rwa [hs]
    · rw [hs, u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) room.1]
      have hr := room.1
      change 8 ≤ s.stackSp.toNat at hr
      change (s.stackSp.toNat - 8) % 8 = 0
      omega

theorem mulDiv64_local {a b d : UInt64} {s : SvmState} (nz : d ≠ 0)
    (bound : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8) :
    ∃ r t, LeanSVM.Math.mulDiv64 a b d s = .ok r t ∧
      r.toNat = floorMulDiv a.toNat b.toNat d.toNat ∧ LocalStackRun 8 s t := by
  obtain ⟨r, t, run, val, _, step, frame, _⟩ := mulDiv64_succeeds_full a b d s nz bound room
  have ⟨_, _, sp, abv⟩ := LeanSVM.Math.mulDiv64_ok_spec a b d r s t room.1 run
  have pm := PlainM.mulDiv a b d s r t room.1 run
  refine ⟨r, t, run, val, ⟨fun x hx => frame x (fun h => hx (Or.inl h)), pm.1, step, fun x hx => ?_, ?_⟩⟩
  · exact abv x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))
  · intro ha
    rcases sp with hs | hs
    · rwa [hs]
    · rw [hs, u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) room.1]
      have hr := room.1
      change 8 ≤ s.stackSp.toNat at hr
      change (s.stackSp.toNat - 8) % 8 = 0
      omega

theorem LocalStackRun.readU8 {k : Nat} {s t : SvmState} {p : Ptr}
    (h : LocalStackRun k s t) (m : inAccMem p 1) : t.readU8 p = s.readU8 p :=
  CpiBufAuto.readU8_outside_writes h.frame m (fun _ _ hx => hx)

theorem LocalStackRun.readU32 {k : Nat} {s t : SvmState} {p : Ptr}
    (h : LocalStackRun k s t) (m : inAccMem p 4) : t.readU32 p = s.readU32 p :=
  CpiBufAuto.readU32_outside_writes h.frame m (fun _ _ hx => hx)

theorem LocalStackRun.readU64 {k : Nat} {s t : SvmState} {p : Ptr}
    (h : LocalStackRun k s t) (m : inAccMem p 8) : t.readU64 p = s.readU64 p :=
  CpiBufAuto.readU64_outside_writes h.frame m (fun _ _ hx => hx)

theorem LocalStackRun.readPubkey {k : Nat} {s t : SvmState} {p : Ptr}
    (h : LocalStackRun k s t) (m : inAccMem p 32) : readPubkey t p = readPubkey s p :=
  CpiBufAuto.readPubkey_outside_writes h.frame m (fun _ _ hx => hx)

theorem LocalStackRun.accKey {k : Nat} {s t : SvmState} {a : AccountView}
    (h : LocalStackRun k s t) (m : inAccMem a 88) : accKey t a = accKey s a :=
  h.readPubkey (CpiBufAuto.inAccMem_hdr_key m)

theorem LocalStackRun.readU64_above {k : Nat} {s t : SvmState} {p : Ptr}
    (h : LocalStackRun k s t) (hle : s.stackSp.toNat ≤ p.toNat) (hnw : p.toNat + 8 ≤ 2 ^ 64) :
    t.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hnw fun x hx => by
    unfold inSpan at hx
    exact h.above x (by omega)

private theorem nextCursor_congr {s t : SvmState} {a nxt : AccountView}
    (e1 : t.readU8 a = s.readU8 a)
    (e2 : t.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset))
    (hc : AccountView.nextCursor a s = .ok nxt s) : AccountView.nextCursor a t = .ok nxt t := by
  unfold AccountView.nextCursor at hc ⊢
  have h1s : rawLoadU8 a s = .ok (s.readU8 a) s := rfl
  have h1t : rawLoadU8 a t = .ok (t.readU8 a) t := rfl
  rw [bind_ok h1s] at hc
  rw [bind_ok h1t, e1]
  by_cases hd : (s.readU8 a == ABI.nonDupMarker) = true
  · simp only [hd, ↓reduceIte] at hc ⊢
    have h2s : rawLoadU64 (a + ABI.accDataLenOffset) s = .ok (s.readU64 (a + ABI.accDataLenOffset)) s := rfl
    have h2t : rawLoadU64 (a + ABI.accDataLenOffset) t = .ok (t.readU64 (a + ABI.accDataLenOffset)) t := rfl
    rw [bind_ok h2s] at hc
    rw [bind_ok h2t, e2]
    cases hc
    rfl
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    cases hc
    rfl

theorem LocalStackRun.nextCursor {k : Nat} {s t : SvmState} {a nxt : AccountView}
    (h : LocalStackRun k s t) (m : inAccMem a 88) (hc : AccountView.nextCursor a s = .ok nxt s) :
    AccountView.nextCursor a t = .ok nxt t :=
  nextCursor_congr (h.readU8 (inAccMem_byte0 (by omega) m))
    (h.readU64 (CpiBufAuto.inAccMem_hdr_dataLen m)) hc

/-- Cursor chain linking consecutive trailing market accounts in account memory. -/
def TrailCursors (cur : AccountView) : List AccountView → SvmState → Prop
  | [], _ => True
  | [m], _ => cur = m
  | m :: m' :: rest, s => cur = m ∧ AccountView.nextCursor m s = .ok m' s ∧ TrailCursors m' (m' :: rest) s

theorem TrailCursors.local_frame {k : Nat} {s t : SvmState} {cur : AccountView} (h : LocalStackRun k s t) :
    ∀ mkts, (∀ m ∈ mkts, inAccMem m 88) → TrailCursors cur mkts s → TrailCursors cur mkts t := by
  intro mkts
  induction mkts generalizing cur with
  | nil =>
    intro _ _
    trivial
  | cons m rest ih =>
    cases rest with
    | nil =>
      intro _ hc
      exact hc
    | cons m' tl =>
      intro hm hc
      refine ⟨hc.1, h.nextCursor (hm m (by simp)) hc.2.1, ?_⟩
      exact ih (fun x hx => hm x (List.mem_cons_of_mem _ hx)) hc.2.2

theorem TrailCursors.mem_frame {s t : SvmState} {W : Ptr → Prop} (f : MemStackOr s t W)
    {cur : AccountView} :
    ∀ mkts, (∀ m ∈ mkts, inAccMem m 88) → (∀ m ∈ mkts, CpiBufAuto.Avoids m 88 W) →
      TrailCursors cur mkts s → TrailCursors cur mkts t := by
  intro mkts
  induction mkts generalizing cur with
  | nil =>
    intro _ _ _
    trivial
  | cons m rest ih =>
    cases rest with
    | nil =>
      intro _ _ hc
      exact hc
    | cons m' tl =>
      intro hm hav hc
      have e1 : t.readU8 m = s.readU8 m :=
        CpiBufAuto.readU8_outside_writes f (inAccMem_byte0 (by omega) (hm m (by simp)))
          (avoid_byte0_88 (hav m (by simp)))
      have e2 : t.readU64 (m + ABI.accDataLenOffset) = s.readU64 (m + ABI.accDataLenOffset) :=
        CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_dataLen (hm m (by simp)))
          (avoid_sub (off := ABI.accDataLenOffset) (len := 8) (hm m (by simp)) (hav m (by simp)) (by decide))
      exact ⟨hc.1, nextCursor_congr e1 e2 hc.2.1, ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
        (fun x hx => hav x (List.mem_cons_of_mem _ hx)) hc.2.2⟩

/-- Starting pointer of the trailing market accounts after `afterAcc`. -/
def trailStartOf (mkts : List AccountView) : AccountView :=
  match mkts with
  | [] => 0
  | m0 :: _ => m0

/-- Trailing market cursor chain rooted immediately after `afterAcc` (`percProg`). -/
def MktsAt (afterAcc : AccountView) (mkts : List AccountView) (s : SvmState) : Prop :=
  match mkts with
  | [] => True
  | m0 :: _ => AccountView.nextCursor afterAcc s = .ok m0 s ∧ TrailCursors m0 mkts s

theorem MktsAt.trail {afterAcc : AccountView} {mkts : List AccountView} {s : SvmState}
    (h : MktsAt afterAcc mkts s) : TrailCursors (trailStartOf mkts) mkts s := by
  cases mkts with
  | nil => trivial
  | cons m0 rest => exact h.2

theorem MktsAt.mem_frame {s t : SvmState} {W : Ptr → Prop} (f : MemStackOr s t W)
    {afterAcc : AccountView} {mkts : List AccountView}
    (ma : inAccMem afterAcc 88) (ava : CpiBufAuto.Avoids afterAcc 88 W)
    (hm : ∀ m ∈ mkts, inAccMem m 88) (hav : ∀ m ∈ mkts, CpiBufAuto.Avoids m 88 W)
    (h : MktsAt afterAcc mkts s) : MktsAt afterAcc mkts t := by
  cases mkts with
  | nil => trivial
  | cons m0 rest =>
    have e1 : t.readU8 afterAcc = s.readU8 afterAcc :=
      CpiBufAuto.readU8_outside_writes f (inAccMem_byte0 (by omega) ma)
        (avoid_byte0_88 ava)
    have e2 : t.readU64 (afterAcc + ABI.accDataLenOffset) = s.readU64 (afterAcc + ABI.accDataLenOffset) :=
      CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_dataLen ma)
        (avoid_sub (off := ABI.accDataLenOffset) (len := 8) ma ava (by decide))
    exact ⟨nextCursor_congr e1 e2 h.1, TrailCursors.mem_frame f (m0 :: rest) hm hav h.2⟩

theorem mktStart_eval {afterAcc : AccountView} {mkts : List AccountView} {s : SvmState}
    (hlen : mkts.length ≤ 8) (hm : MktsAt afterAcc mkts s) :
    (if UInt64.ofNat mkts.length > 0 then AccountView.nextCursor afterAcc else pure 0) s =
      .ok (trailStartOf mkts) s := by
  cases mkts with
  | nil => rfl
  | cons m0 rest =>
    have hl : (m0 :: rest).length ≤ 8 := hlen
    have hgt : UInt64.ofNat (m0 :: rest).length > 0 := by
      refine UInt64.lt_iff_toNat_lt.mpr ?_
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      simp
    simp only [hgt, ↓reduceIte, trailStartOf]
    exact hm.1

/-! ### 2. Generalized `loadFreshPvNav` for `0 ≤ k ≤ 8` Open LP Legs -/

/-- Effective raw basis after ADL scaling, matching `verifyLegMarketEntryKLoop`. -/
def expectedEffRaw (rawB oiSide rawSide : UInt64) : UInt64 :=
  if rawSide == 0 then 0
  else if oiSide >= rawSide then rawB
  else UInt64.ofNat (ceilMulDiv rawB.toNat oiSide.toNat rawSide.toNat)

/-- Pure margin-floor computation matching `pvComputeMarginWithAdlFloor`. -/
def expectedMarginWithAdlFloor (effQty oi raw markPrice bps floor : UInt64) : UInt64 :=
  if effQty == 0 then 0
  else
    let r1 := ceilMulDiv effQty.toNat markPrice.toNat POS_SCALE.toNat
    let r0 := ceilMulDiv r1 bps.toNat BPS_DEN.toNat
    let r := r0 + (pvAdlDustMargin effQty oi raw).toNat
    let r64 := UInt64.ofNat r
    if r64 < floor then floor else r64

/-- Read-level freshness, ADL, and margin coherence between an open leg `lp` and matching market `m`. -/
structure LegMarketFresh (m : AccountView) (lp percKey curSlot : Ptr) (mode : UInt8) (s : SvmState) : Prop where
  nd : s.readU8 m = ABI.nonDupMarker
  key : readPubkey s (AccountView.keyPtr m) = readPubkey s (lp + LegOff.market)
  own : readPubkey s (AccountView.ownerPtr m) = readPubkey s percKey
  dlen : s.readU64 (m + ABI.accDataLenOffset) = MktOff.size
  magic : s.readU32 (AccountView.dataPtr m + MktOff.magic) = MAGIC_MARKET
  entryK : s.readU64 (lp + LegOff.entryK) = s.readU64 (AccountView.dataPtr m +
    (if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
  fStrict : (mode == 1 || (mode == 2 && s.readU8 (AccountView.dataPtr m + MktOff.status) == STATUS_ACTIVE)) = true →
    s.readU64 (AccountView.dataPtr m + MktOff.lastOracleSlot) = curSlot ∧ s.readU8 (lp + LegOff.postOracle) = 1
  fLax : (mode == 1 || (mode == 2 && s.readU8 (AccountView.dataPtr m + MktOff.status) == STATUS_ACTIVE)) = false →
    s.readU64 (AccountView.dataPtr m + MktOff.lastOracleSlot) ≠ curSlot ∨ s.readU8 (lp + LegOff.postOracle) = 1
  fit1 : let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let oiSide := s.readU64 (AccountView.dataPtr m + (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort))
    let rawSide := s.readU64 (AccountView.dataPtr m +
      (if side == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort))
    let effRaw := expectedEffRaw rawB oiSide rawSide
    effRaw ≠ 0 → ceilMulDiv effRaw.toNat (s.readU64 (AccountView.dataPtr m + MktOff.markPrice)).toNat
      POS_SCALE.toNat < 2 ^ 64
  fit2 : let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let oiSide := s.readU64 (AccountView.dataPtr m + (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort))
    let rawSide := s.readU64 (AccountView.dataPtr m +
      (if side == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort))
    let effRaw := expectedEffRaw rawB oiSide rawSide
    let markP := s.readU64 (AccountView.dataPtr m + MktOff.markPrice)
    let mmBps := s.readU64 (AccountView.dataPtr m + MktOff.mmBps)
    let r1 := ceilMulDiv effRaw.toNat markP.toNat POS_SCALE.toNat
    effRaw ≠ 0 → ceilMulDiv r1 mmBps.toNat BPS_DEN.toNat + (pvAdlDustMargin effRaw oiSide rawSide).toNat < 2 ^ 64
  cachedMm : let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let oiSide := s.readU64 (AccountView.dataPtr m + (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort))
    let rawSide := s.readU64 (AccountView.dataPtr m +
      (if side == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort))
    let effRaw := expectedEffRaw rawB oiSide rawSide
    let markP := s.readU64 (AccountView.dataPtr m + MktOff.markPrice)
    let mmBps := s.readU64 (AccountView.dataPtr m + MktOff.mmBps)
    let minMm := s.readU64 (AccountView.dataPtr m + MktOff.minMm)
    let expMm0 := expectedMarginWithAdlFloor effRaw oiSide rawSide markP mmBps minMm
    let expMm := if rawB > 0 && expMm0 < minMm then minMm else expMm0
    s.readU64 (lp + LegOff.cachedMm) = expMm

theorem LegMarketFresh.local_frame {k : Nat} {s t : SvmState} {m : AccountView} {lp percKey curSlot : Ptr}
    {mode : UInt8} (h : LocalStackRun k s t)
    (mm : inAccMem m 88) (mmD : inAccMem (AccountView.dataPtr m) MktOff.size.toNat)
    (mlp : inAccMem lp LegOff.size.toNat) (mp : inAccMem percKey 32)
    (f : LegMarketFresh m lp percKey curSlot mode s) : LegMarketFresh m lp percKey curSlot mode t := by
  have r8m : ∀ {off : Ptr}, off.toNat + 1 ≤ MktOff.size.toNat →
      t.readU8 (AccountView.dataPtr m + off) = s.readU8 (AccountView.dataPtr m + off) :=
    fun ho => h.readU8 (inAccMem_sub mmD ho)
  have r64m : ∀ {off : Ptr}, off.toNat + 8 ≤ MktOff.size.toNat →
      t.readU64 (AccountView.dataPtr m + off) = s.readU64 (AccountView.dataPtr m + off) :=
    fun ho => h.readU64 (inAccMem_sub mmD ho)
  have r8l : ∀ {off : Ptr}, off.toNat + 1 ≤ LegOff.size.toNat → t.readU8 (lp + off) = s.readU8 (lp + off) :=
    fun ho => h.readU8 (inAccMem_sub mlp ho)
  have r64l : ∀ {off : Ptr}, off.toNat + 8 ≤ LegOff.size.toNat → t.readU64 (lp + off) = s.readU64 (lp + off) :=
    fun ho => h.readU64 (inAccMem_sub mlp ho)
  have eSide : t.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) := r8l (by decide)
  have eNd : t.readU8 m = s.readU8 m := h.readU8 (inAccMem_byte0 (by omega) mm)
  have eKey : readPubkey t (AccountView.keyPtr m) = readPubkey s (AccountView.keyPtr m) :=
    h.readPubkey (CpiBufAuto.inAccMem_hdr_key mm)
  have eLKey : readPubkey t (lp + LegOff.market) = readPubkey s (lp + LegOff.market) :=
    h.readPubkey (inAccMem_sub mlp (off := LegOff.market) (w := 32) (by decide))
  have eOwn : readPubkey t (AccountView.ownerPtr m) = readPubkey s (AccountView.ownerPtr m) :=
    h.readPubkey (CpiBufAuto.inAccMem_hdr_owner mm)
  have ePKey : readPubkey t percKey = readPubkey s percKey := h.readPubkey mp
  have eLen : t.readU64 (m + ABI.accDataLenOffset) = s.readU64 (m + ABI.accDataLenOffset) :=
    h.readU64 (CpiBufAuto.inAccMem_hdr_dataLen mm)
  have eMag : t.readU32 (AccountView.dataPtr m + MktOff.magic) =
      s.readU32 (AccountView.dataPtr m + MktOff.magic) :=
    h.readU32 (inAccMem_sub mmD (off := MktOff.magic) (w := 4) (by decide))
  have eEk : t.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK) := r64l (by decide)
  have eSt : t.readU8 (AccountView.dataPtr m + MktOff.status) = s.readU8 (AccountView.dataPtr m + MktOff.status) :=
    r8m (by decide)
  have eLo : t.readU64 (AccountView.dataPtr m + MktOff.lastOracleSlot) =
      s.readU64 (AccountView.dataPtr m + MktOff.lastOracleSlot) := r64m (by decide)
  have ePo : t.readU8 (lp + LegOff.postOracle) = s.readU8 (lp + LegOff.postOracle) := r8l (by decide)
  have eRaw : t.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) := r64l (by decide)
  have eCm : t.readU64 (lp + LegOff.cachedMm) = s.readU64 (lp + LegOff.cachedMm) := r64l (by decide)
  have eMk : t.readU64 (AccountView.dataPtr m + MktOff.markPrice) =
      s.readU64 (AccountView.dataPtr m + MktOff.markPrice) := r64m (by decide)
  have eMm : t.readU64 (AccountView.dataPtr m + MktOff.mmBps) =
      s.readU64 (AccountView.dataPtr m + MktOff.mmBps) := r64m (by decide)
  have eMn : t.readU64 (AccountView.dataPtr m + MktOff.minMm) =
      s.readU64 (AccountView.dataPtr m + MktOff.minMm) := r64m (by decide)
  have eKside : t.readU64 (AccountView.dataPtr m +
      (if t.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)) =
      s.readU64 (AccountView.dataPtr m +
      (if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)) := by
    rw [eSide]
    by_cases hs : s.readU8 (lp + LegOff.side) == SIDE_LONG
    · simp only [hs, ↓reduceIte]
      exact r64m (by decide)
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      exact r64m (by decide)
  have eOiSide : t.readU64 (AccountView.dataPtr m +
      (if t.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)) =
      s.readU64 (AccountView.dataPtr m +
      (if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)) := by
    rw [eSide]
    by_cases hs : s.readU8 (lp + LegOff.side) == SIDE_LONG
    · simp only [hs, ↓reduceIte]
      exact r64m (by decide)
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      exact r64m (by decide)
  have eRawSide : t.readU64 (AccountView.dataPtr m +
      (if t.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort)) =
      s.readU64 (AccountView.dataPtr m +
      (if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort)) := by
    rw [eSide]
    by_cases hs : s.readU8 (lp + LegOff.side) == SIDE_LONG
    · simp only [hs, ↓reduceIte]
      exact r64m (by decide)
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      exact r64m (by decide)
  refine ⟨eNd ▸ f.nd, eKey.trans (f.key.trans eLKey.symm), eOwn.trans (f.own.trans ePKey.symm),
    eLen.trans f.dlen, eMag.trans f.magic, eEk.trans (f.entryK.trans eKside.symm),
    fun hst => ?_, fun hlx => ?_, ?_, ?_, ?_⟩
  · rw [eSt] at hst
    have hst' := f.fStrict hst
    rw [eLo, ePo]
    exact hst'
  · rw [eSt] at hlx
    have hlx' := f.fLax hlx
    rw [eLo, ePo]
    exact hlx'
  · dsimp only
    rw [eOiSide, eRawSide, eRaw, eMk]
    exact f.fit1
  · dsimp only
    rw [eOiSide, eRawSide, eRaw, eMk, eMm]
    exact f.fit2
  · dsimp only
    rw [eOiSide, eRawSide, eCm, eRaw, eMk, eMm, eMn]
    exact f.cachedMm

private theorem computeMargin_ok (effQty oi raw markPrice bps floor : UInt64) (s : SvmState)
    (room : StackRoom s 16)
    (fit1 : effQty ≠ 0 → ceilMulDiv effQty.toNat markPrice.toNat POS_SCALE.toNat < 2 ^ 64)
    (fit2 : effQty ≠ 0 →
      ceilMulDiv (ceilMulDiv effQty.toNat markPrice.toNat POS_SCALE.toNat) bps.toNat BPS_DEN.toNat +
        (pvAdlDustMargin effQty oi raw).toNat < 2 ^ 64) :
    ∃ t, pvComputeMarginWithAdlFloor effQty oi raw markPrice bps floor s =
      .ok (expectedMarginWithAdlFloor effQty oi raw markPrice bps floor) t ∧ LocalStackRun 16 s t := by
  unfold pvComputeMarginWithAdlFloor expectedMarginWithAdlFloor
  by_cases hz : effQty == 0
  · simp only [hz, ↓reduceIte]
    exact ⟨s, rfl, LocalStackRun.refl s 16⟩
  · have hne : effQty ≠ 0 := fun h => by simp [h] at hz
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have nz1 : POS_SCALE ≠ 0 := by decide
    have nz2 : BPS_DEN ≠ 0 := by decide
    obtain ⟨r1, t1, h1, v1, ls1⟩ := mulDiv64Ceil_local nz1 (fit1 hne) (room.mono (by omega))
    have rm1 : StackRoom t1 8 := ls1.step.room_after (room.mono (by omega))
    have b2 : ceilMulDiv r1.toNat bps.toNat BPS_DEN.toNat < 2 ^ 64 := by
      have h2 := fit2 hne
      rw [v1]
      omega
    obtain ⟨r0, t2, h2, v0, ls2⟩ := mulDiv64Ceil_local nz2 b2 rm1
    have hadd : r0.toNat + (pvAdlDustMargin effQty oi raw).toNat < 2 ^ 64 := by
      rw [v0, v1]
      exact fit2 hne
    have hc : checkedAdd64 r0 (pvAdlDustMargin effQty oi raw) t2 =
        .ok (r0 + pvAdlDustMargin effQty oi raw) t2 :=
      checkedAdd64_succeeds r0 (pvAdlDustMargin effQty oi raw) t2 hadd
    have eqSum : r0 + pvAdlDustMargin effQty oi raw =
        UInt64.ofNat (ceilMulDiv (ceilMulDiv effQty.toNat markPrice.toNat POS_SCALE.toNat)
          bps.toNat BPS_DEN.toNat + (pvAdlDustMargin effQty oi raw).toNat) := by
      refine UInt64.toNat_inj.mp ?_
      rw [u64_add_toNat_noWrap hadd, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (fit2 hne), v0, v1]
    refine ⟨t2, ?_, ls1.trans ls2⟩
    rw [bind_ok h1, bind_ok h2, bind_ok hc, eqSum]
    rfl

private theorem verifyLeg_match {m : AccountView} {lp percKey curSlot rem : UInt64} {mode : UInt8}
    {s : SvmState} (hrem : rem > 0) (room : StackRoom s 24) (mlp : inAccMem lp LegOff.size.toNat)
    (h : LegMarketFresh m lp percKey curSlot mode s) :
    ∃ t, verifyLegMarketEntryKLoop m lp percKey curSlot rem mode s = .ok () t ∧ LocalStackRun 24 s t := by
  rw [verifyLegMarketEntryKLoop]
  simp only [hrem, ↓reduceDIte]
  have hnd : PercolatorVault.requireNonDup m s = .ok () s := by
    unfold PercolatorVault.requireNonDup
    have hr : rawLoadU8 m s = .ok (s.readU8 m) s := rfl
    rw [bind_ok hr, h.nd, beq_self_eq_true]
    rfl
  have hkEq : pubkeyEq (AccountView.keyPtr m) (lp + LegOff.market) s = .ok true s := by
    rw [(pubkeyEq_ok_iff _ _ _ s s).mpr ⟨rfl, rfl⟩, h.key, decide_eq_true rfl]
  have hown : pubkeyEq (AccountView.ownerPtr m) percKey s = .ok true s := by
    rw [(pubkeyEq_ok_iff _ _ _ s s).mpr ⟨rfl, rfl⟩, h.own, decide_eq_true rfl]
  have hlen : SolanaM.require ((s.readU64 (m + ABI.accDataLenOffset)) == MktOff.size)
      Err.invalidAccountData s = .ok () s := by
    apply require_succeeds
    rw [h.dlen]
    exact beq_self_eq_true _
  have hmag : SolanaM.require ((s.readU32 (AccountView.dataPtr m + MktOff.magic)) == MAGIC_MARKET)
      PErr.invalidMagic s = .ok () s := by
    apply require_succeeds
    rw [h.magic]
    exact beq_self_eq_true _
  have hek : SolanaM.require ((s.readU64 (lp + LegOff.entryK)) == s.readU64 (AccountView.dataPtr m +
      (if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)))
      PErr.stalePortfolioLeg s = .ok () s := by
    apply require_succeeds
    rw [h.entryK]
    exact beq_self_eq_true _
  let side := s.readU8 (lp + LegOff.side)
  let rawB := s.readU64 (lp + LegOff.rawBasis)
  let oiSide := s.readU64 (AccountView.dataPtr m + (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort))
  let rawSide := s.readU64 (AccountView.dataPtr m +
    (if side == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort))
  let markP := s.readU64 (AccountView.dataPtr m + MktOff.markPrice)
  let mmBps := s.readU64 (AccountView.dataPtr m + MktOff.mmBps)
  let minMm := s.readU64 (AccountView.dataPtr m + MktOff.minMm)
  have heff : ∃ t1, (if rawSide == 0 then pure 0
      else if oiSide >= rawSide then pure rawB
      else LeanSVM.Math.mulDiv64Ceil rawB oiSide rawSide) s = .ok (expectedEffRaw rawB oiSide rawSide) t1 ∧
      LocalStackRun 8 s t1 := by
    unfold expectedEffRaw
    by_cases hrs : (rawSide == 0) = true
    · simp only [hrs, ↓reduceIte]
      exact ⟨s, rfl, LocalStackRun.refl s 8⟩
    · have hrsF : rawSide ≠ 0 := fun e => by simp [e] at hrs
      have hrsB : (rawSide == 0) = false := Bool.eq_false_iff.mpr hrs
      simp only [hrsB, Bool.false_eq_true, ↓reduceIte]
      by_cases hge : oiSide ≥ rawSide
      · simp only [hge, ↓reduceIte]
        exact ⟨s, rfl, LocalStackRun.refl s 8⟩
      · simp only [hge, ↓reduceIte]
        have hlt : oiSide.toNat ≤ rawSide.toNat := by
          have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)
          omega
        have bnd : ceilMulDiv rawB.toNat oiSide.toNat rawSide.toNat < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (ceilMulDiv_le_left rawB.toNat oiSide.toNat rawSide.toNat hlt) rawB.toNat_lt
        obtain ⟨r, t1, hr, vr, ls1⟩ := mulDiv64Ceil_local hrsF bnd (room.mono (by omega))
        have er : r = UInt64.ofNat (ceilMulDiv rawB.toNat oiSide.toNat rawSide.toNat) :=
          UInt64.toNat_inj.mp (by rw [vr, UInt64.toNat_ofNat', Nat.mod_eq_of_lt bnd])
        rw [er] at hr
        exact ⟨t1, hr, ls1⟩
  obtain ⟨t1, ht1, ls1⟩ := heff
  have rm1 : StackRoom t1 16 := ls1.step.room_after (room.mono (by omega))
  obtain ⟨t2, ht2, ls2⟩ := computeMargin_ok (expectedEffRaw rawB oiSide rawSide) oiSide rawSide markP mmBps minMm t1 rm1
    h.fit1 h.fit2
  have ls := ls1.trans ls2
  have hcache : t2.readU64 (lp + LegOff.cachedMm) = s.readU64 (lp + LegOff.cachedMm) :=
    ls.readU64 (inAccMem_sub mlp (off := LegOff.cachedMm) (w := 8) (by decide))
  have hcreq : SolanaM.require (t2.readU64 (lp + LegOff.cachedMm) ==
      (if rawB > 0 && expectedMarginWithAdlFloor (expectedEffRaw rawB oiSide rawSide) oiSide rawSide markP mmBps minMm <
          minMm
        then minMm
        else expectedMarginWithAdlFloor (expectedEffRaw rawB oiSide rawSide) oiSide rawSide markP mmBps minMm))
      PErr.stalePortfolioLeg t2 = .ok () t2 := by
    apply require_succeeds
    rw [hcache, h.cachedMm]
    exact beq_self_eq_true _
  refine ⟨t2, ?_, ls⟩
  have l_dl : AccountView.dataLen m s = .ok (s.readU64 (m + ABI.accDataLenOffset)) s := rfl
  have l_mag : loadU32 (AccountView.dataPtr m) MktOff.magic s =
      .ok (s.readU32 (AccountView.dataPtr m + MktOff.magic)) s := rfl
  have l_side : loadU8 lp LegOff.side s = .ok side s := rfl
  have l_k : loadU64 (AccountView.dataPtr m) (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort) s =
      .ok (s.readU64 (AccountView.dataPtr m + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))) s := rfl
  have l_ek : loadU64 lp LegOff.entryK s = .ok (s.readU64 (lp + LegOff.entryK)) s := rfl
  have l_lo : loadU64 (AccountView.dataPtr m) MktOff.lastOracleSlot s =
      .ok (s.readU64 (AccountView.dataPtr m + MktOff.lastOracleSlot)) s := rfl
  have l_st : loadU8 (AccountView.dataPtr m) MktOff.status s =
      .ok (s.readU8 (AccountView.dataPtr m + MktOff.status)) s := rfl
  have l_po : loadU8 lp LegOff.postOracle s = .ok (s.readU8 (lp + LegOff.postOracle)) s := rfl
  have l_raw : loadU64 lp LegOff.rawBasis s = .ok rawB s := rfl
  have l_oi : loadU64 (AccountView.dataPtr m) (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort) s =
      .ok oiSide s := rfl
  have l_rs : loadU64 (AccountView.dataPtr m)
      (if side == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort) s = .ok rawSide s := rfl
  have l_mk : loadU64 (AccountView.dataPtr m) MktOff.markPrice s = .ok markP s := rfl
  have l_mm : loadU64 (AccountView.dataPtr m) MktOff.mmBps s = .ok mmBps s := rfl
  have l_mn : loadU64 (AccountView.dataPtr m) MktOff.minMm s = .ok minMm s := rfl
  have l_cm : loadU64 lp LegOff.cachedMm t2 = .ok (t2.readU64 (lp + LegOff.cachedMm)) t2 := rfl
  have hrest : (do
      let rawB' ← loadU64 lp LegOff.rawBasis
      let oiSide' ← loadU64 (AccountView.dataPtr m) (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
      let rawSide' ← loadU64 (AccountView.dataPtr m)
        (if side == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort)
      let markP' ← loadU64 (AccountView.dataPtr m) MktOff.markPrice
      let mmBps' ← loadU64 (AccountView.dataPtr m) MktOff.mmBps
      let minMm' ← loadU64 (AccountView.dataPtr m) MktOff.minMm
      let effRaw ←
        if rawSide' == 0 then pure 0
        else if oiSide' >= rawSide' then pure rawB'
        else LeanSVM.Math.mulDiv64Ceil rawB' oiSide' rawSide'
      let expMm0 ← pvComputeMarginWithAdlFloor effRaw oiSide' rawSide' markP' mmBps' minMm'
      let expMm := if rawB' > 0 && expMm0 < minMm' then minMm' else expMm0
      SolanaM.require ((← loadU64 lp LegOff.cachedMm) == expMm) PErr.stalePortfolioLeg
      return ()) s = .ok () t2 := by
    rw [bind_ok l_raw, bind_ok l_oi, bind_ok l_rs, bind_ok l_mk, bind_ok l_mm, bind_ok l_mn]
    by_cases hrs : (rawSide == 0) = true
    · simp only [hrs, ↓reduceIte] at ht1 ⊢
      rw [bind_ok ht1, bind_ok ht2, bind_ok l_cm, bind_ok hcreq]
      rfl
    · have hrsB : (rawSide == 0) = false := Bool.eq_false_iff.mpr hrs
      simp only [hrsB, Bool.false_eq_true, ↓reduceIte] at ht1 ⊢
      by_cases hge : oiSide ≥ rawSide
      · simp only [hge, ↓reduceIte] at ht1 ⊢
        rw [bind_ok ht1, bind_ok ht2, bind_ok l_cm, bind_ok hcreq]
        rfl
      · simp only [hge, ↓reduceIte] at ht1 ⊢
        rw [bind_ok ht1, bind_ok ht2, bind_ok l_cm, bind_ok hcreq]
        rfl
  rw [bind_ok hnd, bind_ok hkEq]
  simp only [↓reduceIte]
  rw [bind_ok hown, bind_ok (require_succeeds _ _ s (by simp)), bind_ok l_dl, bind_ok hlen,
    bind_ok l_mag, bind_ok hmag, bind_ok l_side, bind_ok l_k, bind_ok l_ek, bind_ok hek,
    bind_ok l_lo, bind_ok l_st]
  by_cases hs : (mode == 1 ||
      (mode == 2 && s.readU8 (AccountView.dataPtr m + MktOff.status) == STATUS_ACTIVE)) = true
  · obtain ⟨hlo, hpo⟩ := h.fStrict hs
    simp only [hs, ↓reduceIte]
    have r1 : SolanaM.require (s.readU64 (AccountView.dataPtr m + MktOff.lastOracleSlot) == curSlot)
        PErr.oracleStale s = .ok () s := by
      apply require_succeeds
      rw [hlo]
      exact beq_self_eq_true _
    have r2 : SolanaM.require (s.readU8 (lp + LegOff.postOracle) == 1)
        PErr.stalePortfolioLeg s = .ok () s := by
      apply require_succeeds
      rw [hpo]
      exact beq_self_eq_true _
    rw [bind_ok r1, bind_ok l_po, bind_ok r2]
    exact hrest
  · have hs' : (mode == 1 ||
        (mode == 2 && s.readU8 (AccountView.dataPtr m + MktOff.status) == STATUS_ACTIVE)) = false :=
      Bool.eq_false_iff.mpr hs
    simp only [hs', Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok l_po]
    have r2 : SolanaM.require (s.readU64 (AccountView.dataPtr m + MktOff.lastOracleSlot) != curSlot ||
        s.readU8 (lp + LegOff.postOracle) == 1) PErr.stalePortfolioLeg s = .ok () s := by
      apply require_succeeds
      rcases h.fLax hs' with hne | hpo
      · simp [bne_iff_ne.mpr hne]
      · rw [hpo]
        simp
    rw [bind_ok r2]
    exact hrest

theorem verifyLegMarketEntryKLoop_ok {mktStart lp percKey curSlot rem : UInt64} {mode : UInt8}
    {s : SvmState} (mkts : List AccountView) (hc : TrailCursors mktStart mkts s)
    (hlen : rem.toNat = mkts.length) (room : StackRoom s 24) (mlp : inAccMem lp LegOff.size.toNat)
    (hnd : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker)
    (hex : ∃ m ∈ mkts, accKey s m = readPubkey s (lp + LegOff.market))
    (hf : ∀ m ∈ mkts, accKey s m = readPubkey s (lp + LegOff.market) → LegMarketFresh m lp percKey curSlot mode s) :
    ∃ t, verifyLegMarketEntryKLoop mktStart lp percKey curSlot rem mode s = .ok () t ∧ LocalStackRun 24 s t := by
  induction mkts generalizing mktStart rem with
  | nil =>
    obtain ⟨m, hm, -⟩ := hex
    simp at hm
  | cons m0 rest ih =>
    have hrem : rem > 0 := by
      refine UInt64.lt_iff_toNat_lt.mpr ?_
      rw [hlen]
      simp
    have hcur : mktStart = m0 := by
      cases rest with
      | nil => exact hc
      | cons _ _ => exact hc.1
    rw [hcur] at hc ⊢
    by_cases hmatch : accKey s m0 = readPubkey s (lp + LegOff.market)
    · exact verifyLeg_match hrem room mlp (hf m0 (by simp) hmatch)
    · cases rest with
      | nil =>
        obtain ⟨m', hm', heq⟩ := hex
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
        rw [hm'] at heq
        exact absurd heq hmatch
      | cons m1 tl =>
        have hndm : PercolatorVault.requireNonDup m0 s = .ok () s := by
          unfold PercolatorVault.requireNonDup
          have hr : rawLoadU8 m0 s = .ok (s.readU8 m0) s := rfl
          rw [bind_ok hr, hnd m0 (by simp), beq_self_eq_true]
          rfl
        have hkF : pubkeyEq (AccountView.keyPtr m0) (lp + LegOff.market) s = .ok false s := by
          rw [(pubkeyEq_ok_iff _ _ _ s s).mpr ⟨rfl, rfl⟩]
          have hne : decide (readPubkey s (AccountView.keyPtr m0) = readPubkey s (lp + LegOff.market)) = false :=
            decide_eq_false hmatch
          rw [hne]
        have hsub : (rem - 1).toNat = (m1 :: tl).length := by
          have h1 : (1 : UInt64).toNat = 1 := rfl
          have hl : (m0 :: m1 :: tl).length = (m1 :: tl).length + 1 := rfl
          have hnw : (1 : UInt64) ≤ rem := UInt64.le_iff_toNat_le.mpr (by
            rw [hlen, hl, h1]
            omega)
          rw [u64_sub_toNat_noWrap hnw, hlen, h1, hl]
          omega
        have hex' : ∃ x ∈ (m1 :: tl), accKey s x = readPubkey s (lp + LegOff.market) := by
          obtain ⟨x, hx, heq⟩ := hex
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd heq hmatch
          · exact ⟨x, hx', heq⟩
        obtain ⟨t, ht, ls⟩ := ih hc.2.2 hsub (fun x hx => hnd x (List.mem_cons_of_mem _ hx)) hex'
          (fun x hx => hf x (List.mem_cons_of_mem _ hx))
        refine ⟨t, ?_, ls⟩
        rw [verifyLegMarketEntryKLoop]
        simp only [hrem, ↓reduceDIte]
        rw [bind_ok hndm, bind_ok hkF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [bind_ok hc.2.1]
        exact ht

/-- Sum of `posPnl` across active legs `[idx .. 7]` of a portfolio `fData`. -/
def posPnlFrom (fData : Ptr) (s : SvmState) : Nat → Nat
  | idx =>
    if _h : idx < 8 then
      let lp := fData + PflOff.headerSize + UInt64.ofNat idx * PflOff.legStride
      let contrib := if s.readU8 (lp + LegOff.active) != 0 then (s.readU64 (lp + LegOff.posPnl)).toNat else 0
      contrib + posPnlFrom fData s (idx + 1)
    else 0
termination_by idx => 8 - idx

/-- Total unclaimed positive PnL summed over all 8 leg slots of `fData`. -/
def posPnlSumAt (s : SvmState) (fData : Ptr) : Nat :=
  posPnlFrom fData s 0

theorem posPnlFrom_ge8 (fData : Ptr) (s : SvmState) {idx : Nat} (h : 8 ≤ idx) : posPnlFrom fData s idx = 0 := by
  rw [posPnlFrom]
  have hn : ¬ idx < 8 := by omega
  simp [hn]

theorem posPnlFrom_lt8 (fData : Ptr) (s : SvmState) {idx : Nat} (h : idx < 8) :
    posPnlFrom fData s idx =
      (if s.readU8 (fData + PflOff.headerSize + UInt64.ofNat idx * PflOff.legStride + LegOff.active) != 0
        then (s.readU64 (fData + PflOff.headerSize + UInt64.ofNat idx * PflOff.legStride + LegOff.posPnl)).toNat
        else 0) + posPnlFrom fData s (idx + 1) := by
  rw [posPnlFrom]
  simp only [h, ↓reduceDIte]

theorem legPtr_inAccMem {fData : Ptr} (mP : inAccMem fData PflOff.size.toNat) {j : UInt64} (hj : j.toNat < 8) :
    inAccMem (fData + PflOff.headerSize + j * PflOff.legStride) LegOff.size.toNat := by
  have m1 := mP.1
  have m2 := mP.2
  have eH : PflOff.headerSize.toNat = 144 := rfl
  have eS : PflOff.legStride.toNat = 104 := rfl
  have eL : LegOff.size.toNat = 104 := rfl
  have eP : PflOff.size.toNat = 976 := rfl
  have hm : (j * PflOff.legStride).toNat = j.toNat * 104 := by
    rw [UInt64.toNat_mul, eS, Nat.mod_eq_of_lt (by omega)]
  have s1 : (fData + PflOff.headerSize).toNat = fData.toNat + 144 := u64_add_toNat_noWrap (by omega)
  have s2 : (fData + PflOff.headerSize + j * PflOff.legStride).toNat = fData.toNat + 144 + j.toNat * 104 := by
    rw [UInt64.toNat_add, s1, hm, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega⟩

theorem posPnlFrom_local_frame {k : Nat} {s t : SvmState} {fData : Ptr} (h : LocalStackRun k s t)
    (mP : inAccMem fData PflOff.size.toNat) : ∀ idx : Nat, posPnlFrom fData t idx = posPnlFrom fData s idx := by
  intro idx
  by_cases hlt : idx < 8
  · rw [posPnlFrom_lt8 fData t hlt, posPnlFrom_lt8 fData s hlt]
    have hj : (UInt64.ofNat idx).toNat < 8 := by
      have h0 := UInt64.toNat_lt (0 : UInt64)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hlt
    have hleg := legPtr_inAccMem mP hj
    have ea : t.readU8 (fData + PflOff.headerSize + UInt64.ofNat idx * PflOff.legStride + LegOff.active) =
        s.readU8 (fData + PflOff.headerSize + UInt64.ofNat idx * PflOff.legStride + LegOff.active) :=
      h.readU8 (inAccMem_sub hleg (off := LegOff.active) (w := 1) (by decide))
    have ep : t.readU64 (fData + PflOff.headerSize + UInt64.ofNat idx * PflOff.legStride + LegOff.posPnl) =
        s.readU64 (fData + PflOff.headerSize + UInt64.ofNat idx * PflOff.legStride + LegOff.posPnl) :=
      h.readU64 (inAccMem_sub hleg (off := LegOff.posPnl) (w := 8) (by decide))
    rw [ea, ep, posPnlFrom_local_frame h mP (idx + 1)]
  · rw [posPnlFrom_ge8 fData t (by omega), posPnlFrom_ge8 fData s (by omega)]
termination_by idx => 8 - idx

/-- Per-leg freshness condition for all active non-flat legs of a portfolio `fData`. -/
def PflLegsFresh (fData percKey curSlot : Ptr) (mode : UInt8) (mkts : List AccountView)
    (s : SvmState) : Prop :=
  ∀ j : UInt64, j.toNat < 8 →
    s.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.active) ≠ 0 →
    s.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.side) ≠ SIDE_FLAT →
      s.readU64 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.lastRefreshSlot) = curSlot ∧
      s.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.bankruptMark) = 0 ∧
      (∃ m ∈ mkts, accKey s m = readPubkey s (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.market)) ∧
      (∀ m ∈ mkts, accKey s m = readPubkey s (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.market) →
        LegMarketFresh m (fData + PflOff.headerSize + j * PflOff.legStride) percKey curSlot mode s)

theorem PflLegsFresh.local_frame {k : Nat} {s t : SvmState} {fData percKey curSlot : Ptr} {mode : UInt8}
    {mkts : List AccountView} (h : LocalStackRun k s t)
    (mP : inAccMem fData PflOff.size.toNat) (mp : inAccMem percKey 32)
    (hm : ∀ m ∈ mkts, inAccMem m 88) (hmD : ∀ m ∈ mkts, inAccMem (AccountView.dataPtr m) MktOff.size.toNat)
    (hf : PflLegsFresh fData percKey curSlot mode mkts s) :
    PflLegsFresh fData percKey curSlot mode mkts t := by
  intro j hj hact hside
  have mlp := legPtr_inAccMem mP hj
  have ea : t.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.active) =
      s.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.active) :=
    h.readU8 (inAccMem_sub mlp (off := LegOff.active) (w := 1) (by decide))
  have es : t.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.side) =
      s.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.side) :=
    h.readU8 (inAccMem_sub mlp (off := LegOff.side) (w := 1) (by decide))
  rw [ea] at hact
  rw [es] at hside
  obtain ⟨hrf, hbk, hex, hlm⟩ := hf j hj hact hside
  have elr : t.readU64 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.lastRefreshSlot) =
      s.readU64 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.lastRefreshSlot) :=
    h.readU64 (inAccMem_sub mlp (off := LegOff.lastRefreshSlot) (w := 8) (by decide))
  have ebk : t.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.bankruptMark) =
      s.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.bankruptMark) :=
    h.readU8 (inAccMem_sub mlp (off := LegOff.bankruptMark) (w := 1) (by decide))
  have emk : readPubkey t (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.market) =
      readPubkey s (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.market) :=
    h.readPubkey (inAccMem_sub mlp (off := LegOff.market) (w := 32) (by decide))
  refine ⟨elr.trans hrf, ebk.trans hbk, ?_, ?_⟩
  · obtain ⟨m, hmm, hkeq⟩ := hex
    exact ⟨m, hmm, (h.accKey (hm m hmm)).trans (hkeq.trans emk.symm)⟩
  · intro m hmm hkeq
    have hkeq' : accKey s m = readPubkey s (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.market) :=
      (h.accKey (hm m hmm)).symm.trans (hkeq.trans emk)
    exact (hlm m hmm hkeq').local_frame h (hm m hmm) (hmD m hmm) mlp mp

theorem scanPvPflPosPnlLoop_ok {fData mCtx curSlot percKey : Ptr} {mode : UInt8}
    {mkts : List AccountView} (mP : inAccMem fData PflOff.size.toNat) (mp : inAccMem percKey 32)
    (hm : ∀ m ∈ mkts, inAccMem m 88) (hmD : ∀ m ∈ mkts, inAccMem (AccountView.dataPtr m) MktOff.size.toNat)
    (hlen : mkts.length ≤ 8) (hmCtx : mCtx.toNat + 24 ≤ STACK_MEM_HI.toNat) :
    ∀ (k : Nat) (idx acc : UInt64) (s : SvmState), k = 8 - idx.toNat →
      s.stackSp.toNat ≤ mCtx.toNat → StackRoom s (k * 24) →
      s.readU64 (mCtx + 0) = trailStartOf mkts → s.readU64 (mCtx + 8) = percKey →
      s.readU64 (mCtx + 16) = UInt64.ofNat mkts.length →
      TrailCursors (trailStartOf mkts) mkts s → (∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker) →
      PflLegsFresh fData percKey curSlot mode mkts s →
      acc.toNat + posPnlFrom fData s idx.toNat < 2 ^ 64 →
      ∃ t, scanPvPflPosPnlLoop fData mCtx curSlot idx acc mode s =
        .ok (UInt64.ofNat (acc.toNat + posPnlFrom fData s idx.toNat)) t ∧ LocalStackRun (k * 24) s t := by
  intro k
  induction k with
  | zero =>
    intro idx acc s hk hsp _ _ _ _ _ _ _ hfit
    have hge : 8 ≤ idx.toNat := by omega
    have hnot : ¬ (idx < MAX_LEGS) := by
      intro hlt
      have := UInt64.lt_iff_toNat_lt.mp hlt
      have : MAX_LEGS.toNat = 8 := rfl
      omega
    rw [scanPvPflPosPnlLoop, posPnlFrom_ge8 fData s hge, Nat.add_zero]
    simp only [hnot, ↓reduceDIte]
    have eacc : UInt64.ofNat acc.toNat = acc := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt acc.toNat_lt])
    rw [eacc]
    exact ⟨s, rfl, LocalStackRun.refl s 0⟩
  | succ k ih =>
    intro idx acc s hk hsp room hc0 hc8 hc16 htr hnd hlegs hfit
    have hltNat : idx.toNat < 8 := by omega
    have hlt : idx < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr hltNat
    have hidx1 : (idx + 1).toNat = idx.toNat + 1 := by
      have e1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_add, e1, Nat.mod_eq_of_lt (by omega)]
    have hk' : k = 8 - (idx + 1).toNat := by omega
    have eidx : UInt64.ofNat idx.toNat = idx := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
    let lp := fData + PflOff.headerSize + idx * PflOff.legStride
    have mlp := legPtr_inAccMem mP hltNat
    have hposPnl : posPnlFrom fData s idx.toNat =
        (if s.readU8 (lp + LegOff.active) != 0 then (s.readU64 (lp + LegOff.posPnl)).toNat else 0) +
          posPnlFrom fData s (idx + 1).toNat := by
      rw [posPnlFrom_lt8 fData s hltNat, eidx, hidx1]
    have hlim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hc16n : (UInt64.ofNat mkts.length).toNat = mkts.length := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    by_cases hact : (s.readU8 (lp + LegOff.active) != 0) = true
    · have hactNe : s.readU8 (lp + LegOff.active) ≠ 0 := bne_iff_ne.mp hact
      have legStep : ∃ t1, (if s.readU8 (lp + LegOff.side) != SIDE_FLAT then do
            SolanaM.require ((← loadU64 lp LegOff.lastRefreshSlot) == curSlot) PErr.stalePortfolioLeg
            SolanaM.require ((← loadU8 lp LegOff.bankruptMark) == 0) PErr.insufficientMargin
            let mktStart ← loadU64 mCtx 0
            let percK ← loadU64 mCtx 8
            let nMkts ← loadU64 mCtx 16
            verifyLegMarketEntryKLoop mktStart lp percK curSlot nMkts mode
          else pure ()) s = .ok () t1 ∧ LocalStackRun 24 s t1 := by
        have hltNat' : idx.toNat < 8 := hltNat
        by_cases hside : (s.readU8 (lp + LegOff.side) != SIDE_FLAT) = true
        · have hsideNe : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT := bne_iff_ne.mp hside
          obtain ⟨hrf, hbk, hex, hlm⟩ := hlegs idx hltNat hactNe hsideNe
          have rm24 : StackRoom s 24 := room.mono (by omega)
          obtain ⟨t1, ht1, ls1⟩ := verifyLegMarketEntryKLoop_ok (s := s) mkts htr hc16n rm24 mlp hnd hex hlm
          refine ⟨t1, ?_, ls1⟩
          simp only [hside, ↓reduceIte]
          have l_rf : loadU64 lp LegOff.lastRefreshSlot s = .ok (s.readU64 (lp + LegOff.lastRefreshSlot)) s := rfl
          have r_rf : SolanaM.require (s.readU64 (lp + LegOff.lastRefreshSlot) == curSlot)
              PErr.stalePortfolioLeg s = .ok () s := by
            apply require_succeeds
            rw [hrf]
            exact beq_self_eq_true _
          have l_bk : loadU8 lp LegOff.bankruptMark s = .ok (s.readU8 (lp + LegOff.bankruptMark)) s := rfl
          have r_bk : SolanaM.require (s.readU8 (lp + LegOff.bankruptMark) == 0)
              PErr.insufficientMargin s = .ok () s := by
            apply require_succeeds
            rw [hbk]
            exact beq_self_eq_true _
          have l_c0 : loadU64 mCtx 0 s = .ok (s.readU64 (mCtx + 0)) s := rfl
          have l_c8 : loadU64 mCtx 8 s = .ok (s.readU64 (mCtx + 8)) s := rfl
          have l_c16 : loadU64 mCtx 16 s = .ok (s.readU64 (mCtx + 16)) s := rfl
          rw [bind_ok l_rf, bind_ok r_rf, bind_ok l_bk, bind_ok r_bk,
            bind_ok l_c0, bind_ok l_c8, bind_ok l_c16, hc0, hc8, hc16]
          exact ht1
        · simp only [hside, Bool.false_eq_true, ↓reduceIte]
          exact ⟨s, rfl, LocalStackRun.refl s 24⟩
      obtain ⟨t1, hleg1, ls1⟩ := legStep
      have ep : t1.readU64 (lp + LegOff.posPnl) = s.readU64 (lp + LegOff.posPnl) :=
        ls1.readU64 (inAccMem_sub mlp (off := LegOff.posPnl) (w := 8) (by decide))
      have haddFit : acc.toNat + (s.readU64 (lp + LegOff.posPnl)).toNat < 2 ^ 64 := by
        rw [hposPnl, hact] at hfit
        simp only [↓reduceIte] at hfit
        omega
      have hchk : checkedAdd64 acc (t1.readU64 (lp + LegOff.posPnl)) t1 =
          .ok (acc + t1.readU64 (lp + LegOff.posPnl)) t1 := by
        refine checkedAdd64_succeeds acc (t1.readU64 (lp + LegOff.posPnl)) t1 ?_
        rw [ep]
        exact haddFit
      have haccEq : (acc + t1.readU64 (lp + LegOff.posPnl)).toNat =
          acc.toNat + (s.readU64 (lp + LegOff.posPnl)).toNat := by
        rw [ep, u64_add_toNat_noWrap haddFit]
      have hfit1 : (acc + t1.readU64 (lp + LegOff.posPnl)).toNat + posPnlFrom fData t1 (idx + 1).toNat < 2 ^ 64 := by
        rw [haccEq, posPnlFrom_local_frame ls1 mP]
        rw [hposPnl, hact] at hfit
        simp only [↓reduceIte] at hfit
        omega
      have hsp1 : t1.stackSp.toNat ≤ mCtx.toNat := Nat.le_trans ls1.step.2 hsp
      have rm1 : StackRoom t1 (k * 24) := by
        refine ls1.step.room_after ⟨?_, room.2⟩
        have r1 := room.1
        rw [Nat.succ_mul] at r1
        omega
      have e8n : (8 : UInt64).toNat = 8 := rfl
      have e16n : (16 : UInt64).toNat = 16 := rfl
      have hc0_1 : t1.readU64 (mCtx + 0) = trailStartOf mkts := by
        have ha : (mCtx + 0).toNat = mCtx.toNat := by rw [u64_add_0]
        rw [ls1.readU64_above (by omega) (by omega)]
        exact hc0
      have hc8_1 : t1.readU64 (mCtx + 8) = percKey := by
        have ha : (mCtx + 8).toNat = mCtx.toNat + 8 := u64_add_toNat_noWrap (by omega)
        rw [ls1.readU64_above (by omega) (by omega)]
        exact hc8
      have hc16_1 : t1.readU64 (mCtx + 16) = UInt64.ofNat mkts.length := by
        have ha : (mCtx + 16).toNat = mCtx.toNat + 16 := u64_add_toNat_noWrap (by omega)
        rw [ls1.readU64_above (by omega) (by omega)]
        exact hc16
      have hnd1 : ∀ m ∈ mkts, t1.readU8 m = ABI.nonDupMarker := fun m hmm =>
        (ls1.readU8 (inAccMem_byte0 (by omega) (hm m hmm))).trans (hnd m hmm)
      obtain ⟨t2, ht2, ls2⟩ := ih (idx + 1) (acc + t1.readU64 (lp + LegOff.posPnl)) t1 hk' hsp1 rm1
        hc0_1 hc8_1 hc16_1 (TrailCursors.local_frame ls1 mkts hm htr) hnd1 (hlegs.local_frame ls1 mP mp hm hmD) hfit1
      have hval : (acc + t1.readU64 (lp + LegOff.posPnl)).toNat + posPnlFrom fData t1 (idx + 1).toNat =
          acc.toNat + posPnlFrom fData s idx.toNat := by
        rw [haccEq, posPnlFrom_local_frame ls1 mP, hposPnl, hact]
        simp only [↓reduceIte]
        omega
      rw [hval] at ht2
      refine ⟨t2, ?_, ?_⟩
      · rw [scanPvPflPosPnlLoop]
        simp only [hlt, ↓reduceDIte]
        have l_act : loadU8 lp LegOff.active s = .ok (s.readU8 (lp + LegOff.active)) s := rfl
        have l_side : loadU8 lp LegOff.side s = .ok (s.readU8 (lp + LegOff.side)) s := rfl
        have l_pos : loadU64 lp LegOff.posPnl t1 = .ok (t1.readU64 (lp + LegOff.posPnl)) t1 := rfl
        rw [bind_ok l_act, hact]
        simp only [↓reduceIte]
        rw [bind_ok l_side]
        by_cases hside : (s.readU8 (lp + LegOff.side) != SIDE_FLAT) = true
        · simp only [hside, ↓reduceIte] at hleg1 ⊢
          have hsideNe : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT := bne_iff_ne.mp hside
          obtain ⟨hrf, hbk, hex, hlm⟩ := hlegs idx hltNat hactNe hsideNe
          have l_rf : loadU64 lp LegOff.lastRefreshSlot s = .ok (s.readU64 (lp + LegOff.lastRefreshSlot)) s := rfl
          have r_rf : SolanaM.require (s.readU64 (lp + LegOff.lastRefreshSlot) == curSlot)
              PErr.stalePortfolioLeg s = .ok () s := by
            apply require_succeeds
            rw [hrf]
            exact beq_self_eq_true _
          have l_bk : loadU8 lp LegOff.bankruptMark s = .ok (s.readU8 (lp + LegOff.bankruptMark)) s := rfl
          have r_bk : SolanaM.require (s.readU8 (lp + LegOff.bankruptMark) == 0)
              PErr.insufficientMargin s = .ok () s := by
            apply require_succeeds
            rw [hbk]
            exact beq_self_eq_true _
          have l_c0 : loadU64 mCtx 0 s = .ok (s.readU64 (mCtx + 0)) s := rfl
          have l_c8 : loadU64 mCtx 8 s = .ok (s.readU64 (mCtx + 8)) s := rfl
          have l_c16 : loadU64 mCtx 16 s = .ok (s.readU64 (mCtx + 16)) s := rfl
          rw [bind_ok l_rf, bind_ok r_rf, bind_ok l_bk, bind_ok r_bk,
            bind_ok l_c0, bind_ok l_c8, bind_ok l_c16, hc0, hc8, hc16] at hleg1 ⊢
          rw [bind_ok hleg1, bind_ok l_pos, bind_ok hchk]
          exact ht2
        · simp only [hside, Bool.false_eq_true, ↓reduceIte] at hleg1 ⊢
          cases hleg1
          rw [bind_ok l_pos, bind_ok hchk]
          exact ht2
      · rw [Nat.succ_mul, Nat.add_comm (k * 24) 24]
        exact ls1.trans ls2
    · have hactF : (s.readU8 (lp + LegOff.active) != 0) = false := Bool.eq_false_iff.mpr hact
      have hfit1 : acc.toNat + posPnlFrom fData s (idx + 1).toNat < 2 ^ 64 := by
        rw [hposPnl, hactF] at hfit
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hfit
        exact hfit
      have rm1 : StackRoom s (k * 24) := room.mono (by omega)
      obtain ⟨t2, ht2, ls2⟩ := ih (idx + 1) acc s hk' hsp rm1 hc0 hc8 hc16 htr hnd hlegs hfit1
      have hval : acc.toNat + posPnlFrom fData s (idx + 1).toNat = acc.toNat + posPnlFrom fData s idx.toNat := by
        rw [hposPnl, hactF]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [hval] at ht2
      refine ⟨t2, ?_, ls2.mono (by omega)⟩
      rw [scanPvPflPosPnlLoop]
      simp only [hlt, ↓reduceDIte]
      have l_act : loadU8 lp LegOff.active s = .ok (s.readU8 (lp + LegOff.active)) s := rfl
      rw [bind_ok l_act, hactF]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ht2

/-- Full read-level freshness & coherence hypotheses for `loadFreshPvNav` with `0 ≤ k ≤ 8` markets. -/
structure FreshHypN (vault vaultPfl percProg afterAcc : AccountView) (mkts : List AccountView)
    (curSlot : Ptr) (mode : UInt8) (s : SvmState) : Prop where
  k1 : readPubkey s (AccountView.keyPtr vaultPfl) =
    readPubkey s (AccountView.dataPtr vault + PvOff.vaultPortfolio)
  k2 : readPubkey s (AccountView.ownerPtr vaultPfl) = readPubkey s (AccountView.keyPtr percProg)
  k3 : s.readU64 (vaultPfl + ABI.accDataLenOffset) = PflOff.size
  k4 : s.readU32 (AccountView.dataPtr vaultPfl + PflOff.magic) = MAGIC_PORTFOLIO
  mktsLen : mkts.length ≤ 8
  mktsAt : MktsAt afterAcc mkts s
  mktsNd : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker
  legs : PflLegsFresh (AccountView.dataPtr vaultPfl) (AccountView.keyPtr percProg) curSlot mode mkts s
  posPnlFit : posPnlSumAt s (AccountView.dataPtr vaultPfl) < 2 ^ 64
  fitCap : (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital)).toNat +
    (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64
  fitNav : (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital)).toNat +
    (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm)).toNat +
    posPnlSumAt s (AccountView.dataPtr vaultPfl) < 2 ^ 64

theorem FreshHypN.local_frame {k : Nat} {s t : SvmState}
    {vault vaultPfl percProg afterAcc : AccountView} {mkts : List AccountView}
    {curSlot : Ptr} {mode : UInt8} (h : LocalStackRun k s t)
    (mV : inAccMem (AccountView.dataPtr vault) PvOff.size.toNat)
    (mP : inAccMem (AccountView.dataPtr vaultPfl) PflOff.size.toNat)
    (mHp : inAccMem vaultPfl 88) (mHg : inAccMem percProg 88) (mHa : inAccMem afterAcc 88)
    (hm : ∀ m ∈ mkts, inAccMem m 88) (hmD : ∀ m ∈ mkts, inAccMem (AccountView.dataPtr m) MktOff.size.toNat)
    (fh : FreshHypN vault vaultPfl percProg afterAcc mkts curSlot mode s) :
    FreshHypN vault vaultPfl percProg afterAcc mkts curSlot mode t := by
  have av0 : ∀ x, ¬ (fun _ : Ptr => False) x := fun _ h => h
  have e1 := h.readPubkey (CpiBufAuto.inAccMem_hdr_key mHp)
  have e2 := h.readPubkey (inAccMem_sub mV (off := PvOff.vaultPortfolio) (w := 32) (by decide))
  have e3 := h.readPubkey (CpiBufAuto.inAccMem_hdr_owner mHp)
  have e4 := h.readPubkey (CpiBufAuto.inAccMem_hdr_key mHg)
  have e5 := h.readU64 (CpiBufAuto.inAccMem_hdr_dataLen mHp)
  have e6 := h.readU32 (inAccMem_sub mP (off := PflOff.magic) (w := 4) (by decide))
  have e7 := h.readU64 (inAccMem_sub mP (off := PflOff.capital) (w := 8) (by decide))
  have e8 := h.readU64 (inAccMem_sub mP (off := PflOff.totalLockedMm) (w := 8) (by decide))
  have e9 : posPnlSumAt t (AccountView.dataPtr vaultPfl) = posPnlSumAt s (AccountView.dataPtr vaultPfl) :=
    posPnlFrom_local_frame h mP 0
  have mktsAt' : MktsAt afterAcc mkts t := MktsAt.mem_frame h.frame mHa
    (fun _ _ hw => False.elim hw) hm (fun _ _ _ _ hw => False.elim hw) fh.mktsAt
  refine ⟨e1.trans (fh.k1.trans e2.symm), e3.trans (fh.k2.trans e4.symm), e5.trans fh.k3, e6.trans fh.k4,
    fh.mktsLen, mktsAt', fun m hmm => (h.readU8 (inAccMem_byte0 (by omega) (hm m hmm))).trans
      (fh.mktsNd m hmm), fh.legs.local_frame h mP (CpiBufAuto.inAccMem_hdr_key mHg) hm hmD, ?_, ?_, ?_⟩
  · rw [e9]
    exact fh.posPnlFit
  · rw [e7, e8]
    exact fh.fitCap
  · rw [e7, e8, e9]
    exact fh.fitNav

private theorem posPnlFrom_mem_frame {s t : SvmState} {W : Ptr → Prop} (f : MemStackOr s t W)
    {fData : Ptr} (mP : inAccMem fData PflOff.size.toNat) (avP : CpiBufAuto.Avoids fData PflOff.size W)
    (rLeg : ∀ {j : UInt64}, j.toNat < 8 →
      CpiBufAuto.Avoids (fData + PflOff.headerSize + j * PflOff.legStride) LegOff.size W) :
    ∀ idx : Nat, posPnlFrom fData t idx = posPnlFrom fData s idx := by
  intro idx
  by_cases hlt : idx < 8
  · rw [posPnlFrom_lt8 _ t hlt, posPnlFrom_lt8 _ s hlt]
    have hj : (UInt64.ofNat idx).toNat < 8 := by
      have h0 := UInt64.toNat_lt (0 : UInt64)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hlt
    have mlp := legPtr_inAccMem mP hj
    have ea : t.readU8 (fData + PflOff.headerSize + UInt64.ofNat idx * PflOff.legStride + LegOff.active) =
        s.readU8 (fData + PflOff.headerSize + UInt64.ofNat idx * PflOff.legStride + LegOff.active) :=
      CpiBufAuto.readU8_outside_writes f (inAccMem_sub mlp (off := LegOff.active) (w := 1) (by decide))
        (av_sub_acc mlp (rLeg hj) (by decide))
    have ep : t.readU64 (fData + PflOff.headerSize + UInt64.ofNat idx * PflOff.legStride + LegOff.posPnl) =
        s.readU64 (fData + PflOff.headerSize + UInt64.ofNat idx * PflOff.legStride + LegOff.posPnl) :=
      CpiBufAuto.readU64_outside_writes f (inAccMem_sub mlp (off := LegOff.posPnl) (w := 8) (by decide))
        (av_sub_acc mlp (rLeg hj) (by decide))
    rw [ea, ep, posPnlFrom_mem_frame f mP avP rLeg (idx + 1)]
  · rw [posPnlFrom_ge8 _ t (by omega), posPnlFrom_ge8 _ s (by omega)]
termination_by idx => 8 - idx

theorem FreshHypN.mem_frame {s t : SvmState} {W : Ptr → Prop} (f : MemStackOr s t W)
    {vault vaultPfl percProg afterAcc : AccountView} {mkts : List AccountView}
    {curSlot : Ptr} {mode : UInt8}
    (mV : inAccMem (AccountView.dataPtr vault) PvOff.size.toNat)
    (mP : inAccMem (AccountView.dataPtr vaultPfl) PflOff.size.toNat)
    (mHp : inAccMem vaultPfl 88) (mHg : inAccMem percProg 88) (mHa : inAccMem afterAcc 88)
    (hm : ∀ m ∈ mkts, inAccMem m 88) (hmD : ∀ m ∈ mkts, inAccMem (AccountView.dataPtr m) MktOff.size.toNat)
    (avVp : CpiBufAuto.Avoids (AccountView.dataPtr vault + PvOff.vaultPortfolio) 32 W)
    (avP : CpiBufAuto.Avoids (AccountView.dataPtr vaultPfl) PflOff.size W)
    (avHp : CpiBufAuto.Avoids vaultPfl 88 W) (avHg : CpiBufAuto.Avoids percProg 88 W)
    (avHa : CpiBufAuto.Avoids afterAcc 88 W)
    (avM : ∀ m ∈ mkts, CpiBufAuto.Avoids m 88 W)
    (avMD : ∀ m ∈ mkts, CpiBufAuto.Avoids (AccountView.dataPtr m) MktOff.size W)
    (fh : FreshHypN vault vaultPfl percProg afterAcc mkts curSlot mode s) :
    FreshHypN vault vaultPfl percProg afterAcc mkts curSlot mode t := by
  have e1 := CpiBufAuto.readPubkey_outside_writes f (CpiBufAuto.inAccMem_hdr_key mHp)
    (avoid_sub (off := ABI.accKeyOffset) (len := 32) mHp avHp (by decide))
  have e2 := CpiBufAuto.readPubkey_outside_writes f
    (inAccMem_sub mV (off := PvOff.vaultPortfolio) (w := 32) (by decide)) avVp
  have e3 := CpiBufAuto.readPubkey_outside_writes f (CpiBufAuto.inAccMem_hdr_owner mHp)
    (avoid_sub (off := ABI.accOwnerOffset) (len := 32) mHp avHp (by decide))
  have e4 := CpiBufAuto.readPubkey_outside_writes f (CpiBufAuto.inAccMem_hdr_key mHg)
    (avoid_sub (off := ABI.accKeyOffset) (len := 32) mHg avHg (by decide))
  have e5 := CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_dataLen mHp)
    (avoid_sub (off := ABI.accDataLenOffset) (len := 8) mHp avHp (by decide))
  have e6 : t.readU32 (AccountView.dataPtr vaultPfl + PflOff.magic) =
      s.readU32 (AccountView.dataPtr vaultPfl + PflOff.magic) :=
    CpiBufAuto.readU32_outside_writes f (inAccMem_sub mP (off := PflOff.magic) (w := 4) (by decide))
      (av_sub_acc mP avP (by decide))
  have rP64 : ∀ {off : Ptr}, off.toNat + 8 ≤ PflOff.size.toNat →
      t.readU64 (AccountView.dataPtr vaultPfl + off) = s.readU64 (AccountView.dataPtr vaultPfl + off) :=
    fun ho => CpiBufAuto.readU64_outside_writes f (inAccMem_sub mP ho) (av_sub_acc mP avP ho)
  have e7 := rP64 (off := PflOff.capital) (by decide)
  have e8 := rP64 (off := PflOff.totalLockedMm) (by decide)
  have rLeg : ∀ {j : UInt64}, j.toNat < 8 →
      CpiBufAuto.Avoids (AccountView.dataPtr vaultPfl + PflOff.headerSize + j * PflOff.legStride) LegOff.size W := by
    intro j hj x hx hw
    have mlp := legPtr_inAccMem mP hj
    have eL : LegOff.size.toNat = 104 := rfl
    have eP : PflOff.size.toNat = 976 := rfl
    have m1 := mP.1
    have m2 := mP.2
    have eH : PflOff.headerSize.toNat = 144 := rfl
    have eS : PflOff.legStride.toNat = 104 := rfl
    have hm0 : (j * PflOff.legStride).toNat = j.toNat * 104 := by
      rw [UInt64.toNat_mul, eS, Nat.mod_eq_of_lt (by omega)]
    have s1 : (AccountView.dataPtr vaultPfl + PflOff.headerSize).toNat =
        (AccountView.dataPtr vaultPfl).toNat + 144 := u64_add_toNat_noWrap (by omega)
    have s2 : (AccountView.dataPtr vaultPfl + PflOff.headerSize + j * PflOff.legStride).toNat =
        (AccountView.dataPtr vaultPfl).toNat + 144 + j.toNat * 104 := by
      rw [UInt64.toNat_add, s1, hm0, Nat.mod_eq_of_lt (by omega)]
    unfold inSpan at hx
    exact avP x ⟨by omega, by omega⟩ hw
  have e9 : posPnlSumAt t (AccountView.dataPtr vaultPfl) = posPnlSumAt s (AccountView.dataPtr vaultPfl) :=
    posPnlFrom_mem_frame f mP avP rLeg 0
  have mktsAt' : MktsAt afterAcc mkts t := MktsAt.mem_frame f mHa avHa hm avM fh.mktsAt
  refine ⟨e1.trans (fh.k1.trans e2.symm), e3.trans (fh.k2.trans e4.symm), e5.trans fh.k3, e6.trans fh.k4,
    fh.mktsLen, mktsAt', fun m hmm => (CpiBufAuto.readU8_outside_writes f
      (inAccMem_byte0 (by omega) (hm m hmm))
      (avoid_byte0_88 (avM m hmm))).trans (fh.mktsNd m hmm), ?_, ?_, ?_, ?_⟩
  · intro j hj hact hside
    have mlp := legPtr_inAccMem mP hj
    have avL := rLeg hj
    have ea := CpiBufAuto.readU8_outside_writes f (inAccMem_sub mlp (off := LegOff.active) (w := 1) (by decide))
      (av_sub_acc mlp avL (by decide))
    have es := CpiBufAuto.readU8_outside_writes f (inAccMem_sub mlp (off := LegOff.side) (w := 1) (by decide))
      (av_sub_acc mlp avL (by decide))
    rw [ea] at hact
    rw [es] at hside
    obtain ⟨hrf, hbk, hex, hlm⟩ := fh.legs j hj hact hside
    have elr := CpiBufAuto.readU64_outside_writes f
      (inAccMem_sub mlp (off := LegOff.lastRefreshSlot) (w := 8) (by decide))
      (av_sub_acc mlp avL (by decide))
    have ebk := CpiBufAuto.readU8_outside_writes f
      (inAccMem_sub mlp (off := LegOff.bankruptMark) (w := 1) (by decide))
      (av_sub_acc mlp avL (by decide))
    have emk := CpiBufAuto.readPubkey_outside_writes f
      (inAccMem_sub mlp (off := LegOff.market) (w := 32) (by decide))
      (av_sub_acc mlp avL (by decide))
    refine ⟨elr.trans hrf, ebk.trans hbk, ?_, ?_⟩
    · obtain ⟨m, hmm, hkeq⟩ := hex
      have ek := CpiBufAuto.readPubkey_outside_writes f (CpiBufAuto.inAccMem_hdr_key (hm m hmm))
        (avoid_sub (off := ABI.accKeyOffset) (len := 32) (hm m hmm) (avM m hmm) (by decide))
      exact ⟨m, hmm, ek.trans (hkeq.trans emk.symm)⟩
    · intro m hmm hkeq
      have ek := CpiBufAuto.readPubkey_outside_writes f (CpiBufAuto.inAccMem_hdr_key (hm m hmm))
        (avoid_sub (off := ABI.accKeyOffset) (len := 32) (hm m hmm) (avM m hmm) (by decide))
      have hkeq' := ek.symm.trans (hkeq.trans emk)
      have lmf := hlm m hmm hkeq'
      have avMD' := avMD m hmm
      have mmD := hmD m hmm
      have mm := hm m hmm
      have avM' := avM m hmm
      have rm64 : ∀ {off : Ptr}, off.toNat + 8 ≤ MktOff.size.toNat →
          t.readU64 (AccountView.dataPtr m + off) = s.readU64 (AccountView.dataPtr m + off) :=
        fun ho => CpiBufAuto.readU64_outside_writes f (inAccMem_sub mmD ho) (av_sub_acc mmD avMD' ho)
      have rm8 : ∀ {off : Ptr}, off.toNat + 1 ≤ MktOff.size.toNat →
          t.readU8 (AccountView.dataPtr m + off) = s.readU8 (AccountView.dataPtr m + off) :=
        fun ho => CpiBufAuto.readU8_outside_writes f (inAccMem_sub mmD ho) (av_sub_acc mmD avMD' ho)
      have rl64 : ∀ {off : Ptr}, off.toNat + 8 ≤ LegOff.size.toNat →
          t.readU64 (AccountView.dataPtr vaultPfl + PflOff.headerSize + j * PflOff.legStride + off) =
          s.readU64 (AccountView.dataPtr vaultPfl + PflOff.headerSize + j * PflOff.legStride + off) :=
        fun ho => CpiBufAuto.readU64_outside_writes f (inAccMem_sub mlp ho) (av_sub_acc mlp avL ho)
      have eNd := CpiBufAuto.readU8_outside_writes f (inAccMem_byte0 (by omega) mm)
        (avoid_byte0_88 avM')
      have eOwn := CpiBufAuto.readPubkey_outside_writes f (CpiBufAuto.inAccMem_hdr_owner mm)
        (avoid_sub (off := ABI.accOwnerOffset) (len := 32) mm avM' (by decide))
      have eLen := CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_dataLen mm)
        (avoid_sub (off := ABI.accDataLenOffset) (len := 8) mm avM' (by decide))
      have eMag := CpiBufAuto.readU32_outside_writes f (inAccMem_sub mmD (off := MktOff.magic) (w := 4) (by decide))
        (av_sub_acc mmD avMD' (by decide))
      have eEk := rl64 (off := LegOff.entryK) (by decide)
      have eSt := rm8 (off := MktOff.status) (by decide)
      have eLo := rm64 (off := MktOff.lastOracleSlot) (by decide)
      have ePo := CpiBufAuto.readU8_outside_writes f (inAccMem_sub mlp (off := LegOff.postOracle) (w := 1) (by decide))
        (av_sub_acc mlp avL (by decide))
      have eRaw := rl64 (off := LegOff.rawBasis) (by decide)
      have eCm := rl64 (off := LegOff.cachedMm) (by decide)
      have eMk := rm64 (off := MktOff.markPrice) (by decide)
      have eMm := rm64 (off := MktOff.mmBps) (by decide)
      have eMn := rm64 (off := MktOff.minMm) (by decide)
      have eKside : t.readU64 (AccountView.dataPtr m +
          (if t.readU8 (AccountView.dataPtr vaultPfl + PflOff.headerSize + j * PflOff.legStride + LegOff.side) ==
              SIDE_LONG then MktOff.kLong else MktOff.kShort)) =
          s.readU64 (AccountView.dataPtr m +
          (if s.readU8 (AccountView.dataPtr vaultPfl + PflOff.headerSize + j * PflOff.legStride + LegOff.side) ==
              SIDE_LONG then MktOff.kLong else MktOff.kShort)) := by
        rw [es]
        by_cases hs0 :
            s.readU8 (AccountView.dataPtr vaultPfl + PflOff.headerSize + j * PflOff.legStride + LegOff.side) ==
              SIDE_LONG
        · simp only [hs0, ↓reduceIte]
          exact rm64 (by decide)
        · simp only [hs0, Bool.false_eq_true, ↓reduceIte]
          exact rm64 (by decide)
      have eOiSide : t.readU64 (AccountView.dataPtr m +
          (if t.readU8 (AccountView.dataPtr vaultPfl + PflOff.headerSize + j * PflOff.legStride + LegOff.side) ==
              SIDE_LONG then MktOff.oiLong else MktOff.oiShort)) =
          s.readU64 (AccountView.dataPtr m +
          (if s.readU8 (AccountView.dataPtr vaultPfl + PflOff.headerSize + j * PflOff.legStride + LegOff.side) ==
              SIDE_LONG then MktOff.oiLong else MktOff.oiShort)) := by
        rw [es]
        by_cases hs0 :
            s.readU8 (AccountView.dataPtr vaultPfl + PflOff.headerSize + j * PflOff.legStride + LegOff.side) ==
              SIDE_LONG
        · simp only [hs0, ↓reduceIte]
          exact rm64 (by decide)
        · simp only [hs0, Bool.false_eq_true, ↓reduceIte]
          exact rm64 (by decide)
      have eRawSide : t.readU64 (AccountView.dataPtr m +
          (if t.readU8 (AccountView.dataPtr vaultPfl + PflOff.headerSize + j * PflOff.legStride + LegOff.side) ==
              SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort)) =
          s.readU64 (AccountView.dataPtr m +
          (if s.readU8 (AccountView.dataPtr vaultPfl + PflOff.headerSize + j * PflOff.legStride + LegOff.side) ==
              SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort)) := by
        rw [es]
        by_cases hs0 :
            s.readU8 (AccountView.dataPtr vaultPfl + PflOff.headerSize + j * PflOff.legStride + LegOff.side) ==
              SIDE_LONG
        · simp only [hs0, ↓reduceIte]
          exact rm64 (by decide)
        · simp only [hs0, Bool.false_eq_true, ↓reduceIte]
          exact rm64 (by decide)
      refine ⟨eNd ▸ lmf.nd, ek.trans (lmf.key.trans emk.symm), eOwn.trans (lmf.own.trans e4.symm),
        eLen.trans lmf.dlen, eMag.trans lmf.magic, eEk.trans (lmf.entryK.trans eKside.symm),
        fun hst => ?_, fun hlx => ?_, ?_, ?_, ?_⟩
      · rw [eSt] at hst
        have hst' := lmf.fStrict hst
        rw [eLo, ePo]
        exact hst'
      · rw [eSt] at hlx
        have hlx' := lmf.fLax hlx
        rw [eLo, ePo]
        exact hlx'
      · dsimp only
        rw [eOiSide, eRawSide, eRaw, eMk]
        exact lmf.fit1
      · dsimp only
        rw [eOiSide, eRawSide, eRaw, eMk, eMm]
        exact lmf.fit2
      · dsimp only
        rw [eOiSide, eRawSide, eCm, eRaw, eMk, eMm, eMn]
        exact lmf.cachedMm
  · rw [e9]
    exact fh.posPnlFit
  · rw [e7, e8]
    exact fh.fitCap
  · rw [e7, e8, e9]
    exact fh.fitNav

theorem loadFreshPvNav_ok {vault vaultPfl percProg afterAcc : AccountView} {mkts : List AccountView}
    {mCtx curSlot : Ptr} {mode : UInt8} {s : SvmState}
    (_mV : inAccMem (AccountView.dataPtr vault) PvOff.size.toNat)
    (mP : inAccMem (AccountView.dataPtr vaultPfl) PflOff.size.toNat)
    (_mHp : inAccMem vaultPfl 88) (mHg : inAccMem percProg 88)
    (hm : ∀ m ∈ mkts, inAccMem m 88) (hmD : ∀ m ∈ mkts, inAccMem (AccountView.dataPtr m) MktOff.size.toNat)
    (hmCtx : mCtx.toNat + 24 ≤ STACK_MEM_HI.toNat) (hsp : s.stackSp.toNat ≤ mCtx.toNat)
    (room : StackRoom s 192)
    (hc0 : s.readU64 (mCtx + 0) = trailStartOf mkts)
    (hc8 : s.readU64 (mCtx + 8) = AccountView.keyPtr percProg)
    (hc16 : s.readU64 (mCtx + 16) = UInt64.ofNat mkts.length)
    (fh : FreshHypN vault vaultPfl percProg afterAcc mkts curSlot mode s) :
    ∃ t, loadFreshPvNav (AccountView.dataPtr vault) vaultPfl percProg mCtx curSlot mode s =
      .ok (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital) +
          s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm),
        s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital) +
          s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm) +
          UInt64.ofNat (posPnlSumAt s (AccountView.dataPtr vaultPfl))) t ∧
      LocalStackRun 192 s t := by
  unfold loadFreshPvNav
  have hk1 : pubkeyEq (AccountView.keyPtr vaultPfl) (AccountView.dataPtr vault + PvOff.vaultPortfolio) s =
      .ok true s := by
    rw [(pubkeyEq_ok_iff _ _ _ s s).mpr ⟨rfl, rfl⟩, fh.k1, decide_eq_true rfl]
  have hk2 : pubkeyEq (AccountView.ownerPtr vaultPfl) (AccountView.keyPtr percProg) s = .ok true s := by
    rw [(pubkeyEq_ok_iff _ _ _ s s).mpr ⟨rfl, rfl⟩, fh.k2, decide_eq_true rfl]
  have r1 : SolanaM.require true VErr.pflMismatch s = .ok () s := rfl
  have r2 : SolanaM.require true Err.illegalOwner s = .ok () s := rfl
  have l_dl : AccountView.dataLen vaultPfl s = .ok (s.readU64 (vaultPfl + ABI.accDataLenOffset)) s := rfl
  have r3 : SolanaM.require (s.readU64 (vaultPfl + ABI.accDataLenOffset) == PflOff.size)
      Err.invalidAccountData s = .ok () s := by
    apply require_succeeds
    rw [fh.k3]
    exact beq_self_eq_true _
  have l_mag : loadU32 (AccountView.dataPtr vaultPfl) PflOff.magic s =
      .ok (s.readU32 (AccountView.dataPtr vaultPfl + PflOff.magic)) s := rfl
  have r4 : SolanaM.require (s.readU32 (AccountView.dataPtr vaultPfl + PflOff.magic) == MAGIC_PORTFOLIO)
      PErr.invalidMagic s = .ok () s := by
    apply require_succeeds
    rw [fh.k4]
    exact beq_self_eq_true _
  have hfit0 : (0 : UInt64).toNat + posPnlFrom (AccountView.dataPtr vaultPfl) s (0 : UInt64).toNat < 2 ^ 64 := by
    simpa [posPnlSumAt] using fh.posPnlFit
  obtain ⟨t, hsc, ls⟩ := scanPvPflPosPnlLoop_ok mP (CpiBufAuto.inAccMem_hdr_key mHg) hm hmD fh.mktsLen hmCtx
    8 0 0 s rfl hsp (room.mono (by decide)) hc0 hc8 hc16 fh.mktsAt.trail fh.mktsNd fh.legs hfit0
  have eCap : t.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital) =
      s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital) :=
    ls.readU64 (inAccMem_sub mP (off := PflOff.capital) (w := 8) (by decide))
  have eLock : t.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm) =
      s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm) :=
    ls.readU64 (inAccMem_sub mP (off := PflOff.totalLockedMm) (w := 8) (by decide))
  have l_cap : loadU64 (AccountView.dataPtr vaultPfl) PflOff.capital t =
      .ok (t.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital)) t := rfl
  have l_lock : loadU64 (AccountView.dataPtr vaultPfl) PflOff.totalLockedMm t =
      .ok (t.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm)) t := rfl
  have h1 : checkedAdd64 (t.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital))
      (t.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm)) t =
      .ok (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital) +
        s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm)) t := by
    rw [eCap, eLock]
    exact checkedAdd64_succeeds _ _ t fh.fitCap
  have ePosNat : (UInt64.ofNat (posPnlSumAt s (AccountView.dataPtr vaultPfl))).toNat =
      posPnlSumAt s (AccountView.dataPtr vaultPfl) := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fh.posPnlFit]
  have eCapNat : (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital) +
      s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm)).toNat =
      (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital)).toNat +
        (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm)).toNat :=
    u64_add_toNat_noWrap fh.fitCap
  have h2 : checkedAdd64
      (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital) +
        s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm))
      (UInt64.ofNat ((0 : UInt64).toNat + posPnlFrom (AccountView.dataPtr vaultPfl) s (0 : UInt64).toNat)) t =
      .ok (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital) +
          s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm) +
          UInt64.ofNat (posPnlSumAt s (AccountView.dataPtr vaultPfl))) t := by
    have ezero : (0 : UInt64).toNat + posPnlFrom (AccountView.dataPtr vaultPfl) s (0 : UInt64).toNat =
        posPnlSumAt s (AccountView.dataPtr vaultPfl) := by
      simp [posPnlSumAt]
    rw [ezero]
    refine checkedAdd64_succeeds _ _ t ?_
    rw [eCapNat, ePosNat]
    exact fh.fitNav
  refine ⟨t, ?_, ls⟩
  rw [bind_ok hk1, bind_ok r1, bind_ok hk2, bind_ok r2, bind_ok l_dl, bind_ok r3,
    bind_ok l_mag, bind_ok r4, bind_ok hsc, bind_ok l_cap, bind_ok l_lock, bind_ok h1, bind_ok h2]
  rfl

/-! ### 3. Constructive `handleRequestWithdrawVault` (Op 5, `0 ≤ k ≤ 8` markets) -/

/-- The five fixed accounts of `RequestWithdrawVault`. -/
structure ReqAccs where
  vault : AccountView
  receipt : AccountView
  owner : AccountView
  vaultPfl : AccountView
  percProg : AccountView

def reqCommit (r : ReqAccs) (curSlot reqShares unlockSlot capPayout : UInt64) : SolanaM Unit := do
  let vData := AccountView.dataPtr r.vault
  let rData := AccountView.dataPtr r.receipt
  SolanaM.require (← AccountView.isWritable r.vault) Err.invalidAccountData
  let oldPend ← loadU64 vData PvOff.totalPendingShares
  storeU64 vData PvOff.totalPendingShares (← checkedAdd64 oldPend reqShares)
  accruePvReceipt rData curSlot
  storeU64 rData PvRecOff.pendingWithdrawShares reqShares
  storeU64 rData PvRecOff.withdrawRequestSlot curSlot
  storeU64 rData PvRecOff.withdrawUnlockSlot unlockSlot
  storeU64 rData PvRecOff.exitCapPayout capPayout

def reqNavTail (r : ReqAccs) (mktStart nMkts curSlot reqShares totSh unlockSlot : UInt64) :
    SolanaM Unit := do
  let vData := AccountView.dataPtr r.vault
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr r.percProg)
  storeU64 mCtx 16 nMkts
  let (totCap, _) ← loadFreshPvNav vData r.vaultPfl r.percProg mCtx curSlot 2
  let capPayout ← if totCap == 0 then pure 0 else LeanSVM.Math.mulDiv64 reqShares totCap totSh
  reqCommit r curSlot reqShares unlockSlot capPayout

def reqNav (r : ReqAccs) (n : UInt64) (_ix : LeanSVM.ByteSlice) (curSlot reqShares totSh : UInt64) :
    SolanaM Unit := do
  let vData := AccountView.dataPtr r.vault
  let delay ← loadU64 vData PvOff.withdrawDelaySlots
  let unlockSlot ← checkedAdd64 curSlot delay
  let nMkts := n - 5
  let mktStart ← if nMkts > 0 then AccountView.nextCursor r.percProg else pure 0
  reqNavTail r mktStart nMkts curSlot reqShares totSh unlockSlot

def reqPre (input : Ptr) : SolanaM Unit := do
  let (n, vault, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 5 && ix.len >= 9) Err.invalidInstructionData
  let receipt  ← AccountView.nextCursor vault
  let owner    ← AccountView.nextCursor receipt
  let vaultPfl ← AccountView.nextCursor owner
  let percProg ← AccountView.nextCursor vaultPfl
  PercolatorVault.requireNonDup vault
  PercolatorVault.requireNonDup receipt
  PercolatorVault.requireNonDup owner
  PercolatorVault.requireNonDup vaultPfl
  PercolatorVault.requireNonDup percProg
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  checkPvVault vault progId
  let vData := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (vData + PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == PvRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt
  SolanaM.require ((← loadU32 rData PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (rData + PvRecOff.vault) (AccountView.keyPtr vault)) VErr.vaultMismatch
  SolanaM.require (← pubkeyEq (rData + PvRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch
  let reqShares ← loadU64 ix.ptr 1
  let curSh ← loadU64 rData PvRecOff.shares
  let totSh ← loadU64 vData PvOff.totalShares
  SolanaM.require (reqShares > 0 && reqShares <= curSh && curSh <= totSh &&
                   totSh - reqShares >= DEAD_PV_SHARES) PErr.insufficientFunds
  SolanaM.require ((← loadU64 rData PvRecOff.pendingWithdrawShares) == 0) VErr.withdrawAlreadyPending
  let curSlot ← PercolatorVault.getClockSlot
  reqNav ⟨vault, receipt, owner, vaultPfl, percProg⟩ n ix curSlot reqShares totSh

theorem req_split : handleRequestWithdrawVault = reqPre := by
  funext input
  unfold handleRequestWithdrawVault
  rfl

attribute [irreducible] reqNav reqPre

/-- Address-space layout for `RequestWithdrawVault` with trailing market accounts. -/
structure ReqLay (r : ReqAccs) (ix : LeanSVM.ByteSlice) (mkts : List AccountView) : Prop where
  mI : inAccMem ix.ptr 9
  mV : inAccMem (AccountView.dataPtr r.vault) PvOff.size.toNat
  mHv : inAccMem r.vault 88
  mR : inAccMem (AccountView.dataPtr r.receipt) PvRecOff.size.toNat
  mHr : inAccMem r.receipt 88
  mP : inAccMem (AccountView.dataPtr r.vaultPfl) PflOff.size.toNat
  mHp : inAccMem r.vaultPfl 88
  mHg : inAccMem r.percProg 88
  mM : ∀ m ∈ mkts, inAccMem m 88
  mMD : ∀ m ∈ mkts, inAccMem (AccountView.dataPtr m) MktOff.size.toNat
  dVR : spansDisjoint (AccountView.dataPtr r.vault) PvOff.size (AccountView.dataPtr r.receipt) PvRecOff.size
  dVP : spansDisjoint (AccountView.dataPtr r.vault) PvOff.size (AccountView.dataPtr r.vaultPfl) PflOff.size
  dVHp : spansDisjoint (AccountView.dataPtr r.vault) PvOff.size r.vaultPfl 88
  dVHg : spansDisjoint (AccountView.dataPtr r.vault) PvOff.size r.percProg 88
  dVHv : spansDisjoint (AccountView.dataPtr r.vault) PvOff.size r.vault 88
  dVM : ∀ m ∈ mkts, spansDisjoint (AccountView.dataPtr r.vault) PvOff.size m 88
  dVMD : ∀ m ∈ mkts, spansDisjoint (AccountView.dataPtr r.vault) PvOff.size (AccountView.dataPtr m) MktOff.size
  dIV : spansDisjoint ix.ptr 9 (AccountView.dataPtr r.vault) PvOff.size
  dIR : spansDisjoint ix.ptr 9 (AccountView.dataPtr r.receipt) PvRecOff.size
  dRP : spansDisjoint (AccountView.dataPtr r.receipt) PvRecOff.size (AccountView.dataPtr r.vaultPfl) PflOff.size
  dRV : spansDisjoint (AccountView.dataPtr r.receipt) PvRecOff.size r.vault 88
  dRPf : spansDisjoint (AccountView.dataPtr r.receipt) PvRecOff.size r.vaultPfl 88
  dRPg : spansDisjoint (AccountView.dataPtr r.receipt) PvRecOff.size r.percProg 88
  dRM : ∀ m ∈ mkts, spansDisjoint (AccountView.dataPtr r.receipt) PvRecOff.size m 88
  dRMD : ∀ m ∈ mkts, spansDisjoint (AccountView.dataPtr r.receipt) PvRecOff.size (AccountView.dataPtr m) MktOff.size

/-- Header and validation facts of the five `RequestWithdrawVault` accounts. -/
structure ReqHdr (n : UInt64) (input : Ptr) (r : ReqAccs) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s : SvmState) : Prop where
  hp : Input.parseIxOnly input s = .ok (n, r.vault, ix, progId) s
  c1 : AccountView.nextCursor r.vault s = .ok r.receipt s
  c2 : AccountView.nextCursor r.receipt s = .ok r.owner s
  c3 : AccountView.nextCursor r.owner s = .ok r.vaultPfl s
  c4 : AccountView.nextCursor r.vaultPfl s = .ok r.percProg s
  g0 : (decide (n ≥ 5) && decide (ix.len ≥ 9)) = true
  g1 : (s.readU8 r.vault == ABI.nonDupMarker) = true
  g2 : (s.readU8 r.receipt == ABI.nonDupMarker) = true
  g3 : (s.readU8 r.owner == ABI.nonDupMarker) = true
  g4 : (s.readU8 r.vaultPfl == ABI.nonDupMarker) = true
  g5 : (s.readU8 r.percProg == ABI.nonDupMarker) = true
  g6 : (s.readU8 (r.owner + ABI.accIsSignerOffset) != 0) = true
  g7 : (s.readU8 (r.receipt + ABI.accIsWritableOffset) != 0) = true
  g8 : decide (readPubkey s r.vault.ownerPtr = readPubkey s progId) = true
  g9 : (s.readU64 (r.vault + ABI.accDataLenOffset) == PvOff.size) = true
  g10 : (s.readU32 (r.vault.dataPtr + PvOff.magic) == MAGIC_PVAULT) = true
  g11 : decide (readPubkey s r.percProg.keyPtr = readPubkey s (r.vault.dataPtr + PvOff.percProg)) = true
  g12 : decide (readPubkey s r.receipt.ownerPtr = readPubkey s progId) = true
  g13 : (s.readU64 (r.receipt + ABI.accDataLenOffset) == PvRecOff.size) = true
  g14 : (s.readU32 (r.receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC) = true
  g15 : decide (readPubkey s (r.receipt.dataPtr + PvRecOff.vault) = readPubkey s r.vault.keyPtr) = true
  g16 : decide (readPubkey s (r.receipt.dataPtr + PvRecOff.owner) = readPubkey s r.owner.keyPtr) = true
  g17 : (decide (s.readU64 (ix.ptr + 1) > 0) &&
      decide (s.readU64 (ix.ptr + 1) ≤ s.readU64 (r.receipt.dataPtr + PvRecOff.shares)) &&
      decide (s.readU64 (r.receipt.dataPtr + PvRecOff.shares) ≤ s.readU64 (r.vault.dataPtr + PvOff.totalShares)) &&
      decide (s.readU64 (r.vault.dataPtr + PvOff.totalShares) - s.readU64 (ix.ptr + 1) ≥ DEAD_PV_SHARES)) = true
  g18 : (s.readU64 (r.receipt.dataPtr + PvRecOff.pendingWithdrawShares) == 0) = true

/-- Queue-request numeric & writability premises at the entry state `s`. -/
structure ReqHyp (r : ReqAccs) (ix : LeanSVM.ByteSlice) (s : SvmState) : Prop where
  wVault : (s.readU8 (r.vault + ABI.accIsWritableOffset) != 0) = true
  fitUnlock : s.slot.toNat + (s.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots)).toNat < 2 ^ 64
  fitPend : (s.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares)).toNat +
    (s.readU64 (ix.ptr + 1)).toNat < 2 ^ 64

/-- Memory write footprint of `handleRequestWithdrawVault`: only `vault.totalPendingShares` and
    `receipt` data bytes `88..152` (queue fields + accrual fields). -/
def ReqWall (r : ReqAccs) : Ptr → Prop := fun x =>
  inSpan (AccountView.dataPtr r.vault + PvOff.totalPendingShares) 8 x ∨
  inSpan (AccountView.dataPtr r.receipt + 88) 64 x

/-- Post-state of `handleRequestWithdrawVault`: exact snapshot valuation cap, unlock slot, and counters. -/
def ReqPost (r : ReqAccs) (ix : LeanSVM.ByteSlice) (s0 s1 : SvmState) : Prop :=
  MemStackOr s0 s1 (ReqWall r) ∧
  Plain s0 s1 ∧
  s1.readU64 (AccountView.dataPtr r.receipt + PvRecOff.pendingWithdrawShares) = s0.readU64 (ix.ptr + 1) ∧
  s1.readU64 (AccountView.dataPtr r.receipt + PvRecOff.withdrawUnlockSlot) =
    s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) ∧
  s1.readU64 (AccountView.dataPtr r.receipt + PvRecOff.withdrawRequestSlot) = s0.slot ∧
  s1.readU64 (AccountView.dataPtr r.receipt + PvRecOff.exitCapPayout) =
    UInt64.ofNat (floorMulDiv (s0.readU64 (ix.ptr + 1)).toNat
      (s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.capital) +
        s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.totalLockedMm)).toNat
      (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat) ∧
  s1.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares) =
    s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares) + s0.readU64 (ix.ptr + 1)

private theorem req_store64_ex {p off v : UInt64} {s : SvmState} (hm : inAccMem (p + off) 8) :
    ∃ u, storeU64 p off v s = .ok () u ∧ MemStackOr s u (fun x => inSpan (p + off) 8 x) ∧
      Plain s u ∧ u.readU64 (p + off) = v :=
  ⟨_, (fwd_storeU64 p off v s hm.noWrap).run, CpiBufAuto.memStackOr_writeU64 v hm.noWrap, ⟨_, _, rfl⟩,
    SvmState.readU64_writeU64_same _ _ _⟩

private theorem accrue_ex_tight (rData : Ptr) (cur : UInt64) (w : SvmState) (mR : inAccMem rData 152) :
    ∃ u, accruePvReceipt rData cur w = .ok () u ∧
      MemStackOr w u (fun x => inSpan (rData + 88) 64 x) ∧ Plain w u := by
  have hSub : ∀ {off : Ptr}, 88 ≤ off.toNat → off.toNat + 8 ≤ 152 →
      ∀ x, inSpan (rData + off) 8 x → inSpan (rData + 88) 64 x := by
    intro off ho1 ho2 x hx
    have a1 := mR.add_toNat (off := off) (by omega)
    have a2 := mR.add_toNat (off := 88) (by decide)
    have e88n : (88 : UInt64).toNat = 88 := rfl
    have e64n : (64 : UInt64).toNat = 64 := rfl
    have e8n : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan at hx ⊢
    omega
  unfold accruePvReceipt
  refine seq_ld rfl (seq_ld rfl (seq_ld rfl (seq_ld rfl ?_)))
  have h1 := CpiBufAuto.inAccMem_sub mR (off := PvRecOff.cumShareSlots) (w := 8) (by decide)
  have h2 := CpiBufAuto.inAccMem_sub mR (off := PvRecOff.lastAccrualSlot) (w := 8) (by decide)
  refine seq_u (Q := fun t1 => MemStackOr w t1 (fun x => inSpan (rData + 88) 64 x) ∧ Plain w t1)
    ⟨_, (fwd_storeU64 rData PvRecOff.cumShareSlots _ w h1.noWrap).run,
      (CpiBufAuto.memStackOr_writeU64 _ h1.noWrap).weaken (hSub (by decide) (by decide)), ⟨_, _, rfl⟩⟩
    fun t1 f1 => ?_
  refine ⟨_, (fwd_storeU64 rData PvRecOff.lastAccrualSlot cur t1 h2.noWrap).run, ?_, f1.2.trans ⟨_, _, rfl⟩⟩
  exact (f1.1.trans (CpiBufAuto.memStackOr_writeU64 cur h2.noWrap)).weaken fun x hx =>
    hx.elim id (hSub (by decide) (by decide) x)

private theorem reqCommit_ok (r : ReqAccs) (s0 t5 : SvmState)
    (reqShares capPay delVal : UInt64) (lay : ReqLay r ix mkts)
    (hWrt : t5.readU8 (r.vault + ABI.accIsWritableOffset) = s0.readU8 (r.vault + ABI.accIsWritableOffset))
    (hPend : t5.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares) =
      s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares))
    (hReq : reqShares = s0.readU64 (ix.ptr + 1))
    (hCap : capPay = UInt64.ofNat (floorMulDiv (s0.readU64 (ix.ptr + 1)).toNat
      (s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.capital) +
        s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.totalLockedMm)).toNat
      (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat))
    (hDel : delVal = s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots))
    (hw : MemStackOr s0 t5 (fun _ => False)) (p5 : Plain s0 t5) (rh : ReqHyp r ix s0) :
    ∃ s1, reqCommit r s0.slot reqShares delVal capPay t5 = .ok () s1 ∧ ReqPost r ix s0 s1 := by
  unfold reqCommit
  have rwrt : (t5.readU8 (r.vault + ABI.accIsWritableOffset) != 0) = true := by
    rw [hWrt]
    exact rh.wVault
  refine seq_ld rfl (seq_req rwrt (seq_ld rfl ?_))
  rw [hPend, hReq]
  refine seq_add rh.fitPend ?_
  have mVP := inAccMem_sub lay.mV (off := PvOff.totalPendingShares) (w := 8) (by decide)
  have mR88 := inAccMem_sub lay.mR (off := PvRecOff.pendingWithdrawShares) (w := 8) (by decide)
  have mR96 := inAccMem_sub lay.mR (off := PvRecOff.withdrawUnlockSlot) (w := 8) (by decide)
  have mR112 := inAccMem_sub lay.mR (off := PvRecOff.withdrawRequestSlot) (w := 8) (by decide)
  have mR120 := inAccMem_sub lay.mR (off := PvRecOff.exitCapPayout) (w := 8) (by decide)
  have hRecSub : ∀ {off : Ptr}, 88 ≤ off.toNat → off.toNat + 8 ≤ 152 →
      ∀ x, inSpan (AccountView.dataPtr r.receipt + off) 8 x → inSpan (AccountView.dataPtr r.receipt + 88) 64 x := by
    intro off ho1 ho2 x hx
    have e152n : PvRecOff.size.toNat = 152 := rfl
    have e88n : (88 : UInt64).toNat = 88 := rfl
    have e64n : (64 : UInt64).toNat = 64 := rfl
    have e8n : (8 : UInt64).toNat = 8 := rfl
    have a1 := lay.mR.add_toNat (off := off) (by omega)
    have a2 := lay.mR.add_toNat (off := 88) (by omega)
    unfold inSpan at hx ⊢
    omega
  have avRec : ∀ {o1 o2 : Ptr}, o1.toNat + 8 ≤ 152 → o2.toNat + 8 ≤ 152 →
      (o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) →
      CpiBufAuto.Avoids (AccountView.dataPtr r.receipt + o1) 8
        (fun x => inSpan (AccountView.dataPtr r.receipt + o2) 8 x) := by
    intro o1 o2 ho1 ho2 hd x hx hw0
    have hr1 := lay.mR.1
    have hr2 := lay.mR.2
    have e152n : PvRecOff.size.toNat = 152 := rfl
    have a1 := lay.mR.add_toNat (off := o1) (by omega)
    have a2 := lay.mR.add_toNat (off := o2) (by omega)
    have e8n : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan at hx hw0
    omega
  have avVP : CpiBufAuto.Avoids (AccountView.dataPtr r.vault + PvOff.totalPendingShares) 8
      (fun x => inSpan (AccountView.dataPtr r.receipt + 88) 64 x) := by
    intro x hx hw0
    have hv1 := lay.mV.1
    have hv2 := lay.mV.2
    have hr1 := lay.mR.1
    have hr2 := lay.mR.2
    have eV : PvOff.size.toNat = 304 := rfl
    have eR : PvRecOff.size.toNat = 152 := rfl
    have eP : PvOff.totalPendingShares.toNat = 296 := rfl
    have e88n : (88 : UInt64).toNat = 88 := rfl
    have a1 := lay.mV.add_toNat (off := PvOff.totalPendingShares) (by omega)
    have a2 := lay.mR.add_toNat (off := 88) (by omega)
    have dv := lay.dVR
    have e8n : (8 : UInt64).toNat = 8 := rfl
    have e64n : (64 : UInt64).toNat = 64 := rfl
    unfold spansDisjoint at dv
    unfold inSpan at hx hw0
    omega
  refine seq_u (Q := fun t6 => MemStackOr s0 t6 (ReqWall r) ∧ Plain s0 t6 ∧
    t6.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares) =
      s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares) + s0.readU64 (ix.ptr + 1)) ?_ fun t6 q6 => ?_
  · obtain ⟨t6, h6, f6, p6, rd6⟩ := req_store64_ex (s := t5) mVP
      (v := s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares) + s0.readU64 (ix.ptr + 1))
    refine ⟨t6, h6, (hw.trans f6).weaken fun x hx => hx.elim False.elim Or.inl, p5.trans p6, rd6⟩
  refine seq_u (Q := fun t7 => MemStackOr t6 t7 (fun x => inSpan (AccountView.dataPtr r.receipt + 88) 64 x) ∧
    Plain t6 t7) (accrue_ex_tight (AccountView.dataPtr r.receipt) s0.slot t6 lay.mR) fun t7 q7 => ?_
  refine seq_u (Q := fun t8 => MemStackOr t7 t8 (fun x => inSpan (AccountView.dataPtr r.receipt + 88) 64 x) ∧
    Plain t7 t8 ∧ t8.readU64 (AccountView.dataPtr r.receipt + PvRecOff.pendingWithdrawShares) =
      s0.readU64 (ix.ptr + 1)) ?_ fun t8 q8 => ?_
  · obtain ⟨t8, h8, f8, p8, rd8⟩ := req_store64_ex (s := t7) mR88 (v := s0.readU64 (ix.ptr + 1))
    exact ⟨t8, h8, f8.weaken (hRecSub (by decide) (by decide)), p8, rd8⟩
  refine seq_u (Q := fun t9 => MemStackOr t8 t9 (fun x => inSpan (AccountView.dataPtr r.receipt + 88) 64 x) ∧
    Plain t8 t9 ∧
    t9.readU64 (AccountView.dataPtr r.receipt + PvRecOff.pendingWithdrawShares) = s0.readU64 (ix.ptr + 1) ∧
    t9.readU64 (AccountView.dataPtr r.receipt + PvRecOff.withdrawRequestSlot) = s0.slot) ?_ fun t9 q9 => ?_
  · obtain ⟨t9, h9, f9, p9, rd9⟩ := req_store64_ex (s := t8) mR112 (v := s0.slot)
    refine ⟨t9, h9, f9.weaken (hRecSub (by decide) (by decide)), p9, ?_, rd9⟩
    rw [CpiBufAuto.readU64_outside_writes f9 mR88 (avRec (by decide) (by decide) (by decide))]
    exact q8.2.2
  refine seq_u (Q := fun t10 => MemStackOr t9 t10 (fun x => inSpan (AccountView.dataPtr r.receipt + 88) 64 x) ∧
    Plain t9 t10 ∧
    t10.readU64 (AccountView.dataPtr r.receipt + PvRecOff.pendingWithdrawShares) = s0.readU64 (ix.ptr + 1) ∧
    t10.readU64 (AccountView.dataPtr r.receipt + PvRecOff.withdrawRequestSlot) = s0.slot ∧
    t10.readU64 (AccountView.dataPtr r.receipt + PvRecOff.withdrawUnlockSlot) =
      s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots)) ?_ fun t10 q10 => ?_
  · obtain ⟨t10, h10, f10, p10, rd10⟩ := req_store64_ex (s := t9) mR96 (v := delVal)
    refine ⟨t10, h10, f10.weaken (hRecSub (by decide) (by decide)), p10, ?_, ?_, hDel ▸ rd10⟩
    · rw [CpiBufAuto.readU64_outside_writes f10 mR88 (avRec (by decide) (by decide) (by decide))]
      exact q9.2.2.1
    · rw [CpiBufAuto.readU64_outside_writes f10 mR112 (avRec (by decide) (by decide) (by decide))]
      exact q9.2.2.2
  obtain ⟨s1, hs1, fs1, ps1, rds1⟩ := req_store64_ex (s := t10) mR120 (v := capPay)
  have fRec : MemStackOr t6 s1 (fun x => inSpan (AccountView.dataPtr r.receipt + 88) 64 x) :=
    (((q7.1.trans q8.1).trans q9.1).trans q10.1 |>.trans
      (fs1.weaken (hRecSub (by decide) (by decide)))).weaken fun x hx =>
      hx.elim (fun h => h.elim (fun h => h.elim (fun h => h.elim id id) id) id) id
  have fTot : MemStackOr s0 s1 (ReqWall r) :=
    (q6.1.trans fRec).weaken fun x hx => hx.elim id Or.inr
  have pTot : Plain s0 s1 := q6.2.1.trans (q7.2.trans (q8.2.1.trans (q9.2.1.trans (q10.2.1.trans ps1))))
  refine ⟨s1, hs1, fTot, pTot, ?_, ?_, ?_, hCap ▸ rds1, ?_⟩
  · rw [CpiBufAuto.readU64_outside_writes fs1 mR88 (avRec (by decide) (by decide) (by decide))]
    exact q10.2.2.1
  · rw [CpiBufAuto.readU64_outside_writes fs1 mR96 (avRec (by decide) (by decide) (by decide))]
    exact q10.2.2.2.2
  · rw [CpiBufAuto.readU64_outside_writes fs1 mR112 (avRec (by decide) (by decide) (by decide))]
    exact q10.2.2.2.1
  · rw [CpiBufAuto.readU64_outside_writes fRec mVP avVP]
    exact q6.2.2

private theorem stk_store_read (t : SvmState) (p off v : UInt64)
    (h : (p + off).toNat + 8 ≤ STACK_MEM_HI.toNat) :
    ∃ u, storeU64 p off v t = .ok () u ∧ MemStackOr t u (fun _ => False) ∧ u.stackSp = t.stackSp ∧
      Plain t u ∧ u.readU64 (p + off) = v ∧
      (∀ p2, spansDisjoint (p + off) 8 p2 8 → p2.toNat + 8 ≤ 2 ^ 64 → u.readU64 p2 = t.readU64 p2) ∧
      (∀ x, ¬ inSpan (p + off) 8 x → u.mem x = t.mem x) :=
  have hh := UInt64.toNat_lt STACK_MEM_HI
  ⟨_, (fwd_storeU64 p off v t (by omega)).run, CpiBufAuto.stackOnly_writeU64 v h, rfl, ⟨_, _, rfl⟩,
    SvmState.readU64_writeU64_same _ _ _,
    fun _ hd hp2 => readU64_writeU64_disjoint_span _ _ _ _ (by omega) hp2 hd,
    fun x hx => mem_writeU64_outside_span t (p + off) x v (by omega) hx⟩

private theorem reqNavTail_ok (r : ReqAccs) (mkts : List AccountView) (ix : LeanSVM.ByteSlice)
    (s0 w : SvmState) (hw : MemStackOr s0 w (fun _ => False)) (p0 : Plain s0 w)
    (room : StackRoom w 300) (lay : ReqLay r ix mkts)
    (hreq : (decide (w.readU64 (ix.ptr + 1) > 0) &&
      decide (w.readU64 (ix.ptr + 1) ≤ w.readU64 (AccountView.dataPtr r.receipt + PvRecOff.shares)) &&
      decide (w.readU64 (AccountView.dataPtr r.receipt + PvRecOff.shares) ≤
        w.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)) &&
      decide (w.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares) - w.readU64 (ix.ptr + 1) ≥
        DEAD_PV_SHARES)) = true)
    (rh : ReqHyp r ix s0) (fh : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mkts s0.slot 2 w)
    (unlockSlot : UInt64)
    (hUnl : unlockSlot = s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots)) :
    ∃ s1, reqNavTail r (trailStartOf mkts) (UInt64.ofNat mkts.length) s0.slot (w.readU64 (ix.ptr + 1))
        (w.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)) unlockSlot w = .ok () s1 ∧
      ReqPost r ix s0 s1 := by
  unfold reqNavTail
  have rd0 : ∀ {p : Ptr}, inAccMem p 8 → w.readU64 p = s0.readU64 p :=
    fun m => CpiBufAuto.readU64_outside_writes hw m (fun _ _ h => h)
  have eReq := rd0 (inAccMem_sub lay.mI (off := 1) (w := 8) (by decide))
  have eTot := rd0 (inAccMem_sub lay.mV (off := PvOff.totalShares) (w := 8) (by decide))
  have ePend := rd0 (inAccMem_sub lay.mV (off := PvOff.totalPendingShares) (w := 8) (by decide))
  have eCap0 := rd0 (inAccMem_sub lay.mP (off := PflOff.capital) (w := 8) (by decide))
  have eLock0 := rd0 (inAccMem_sub lay.mP (off := PflOff.totalLockedMm) (w := 8) (by decide))
  have eWrt : w.readU8 (r.vault + ABI.accIsWritableOffset) = s0.readU8 (r.vault + ABI.accIsWritableOffset) :=
    CpiBufAuto.readU8_outside_writes hw (inAccMem_sub lay.mHv (off := ABI.accIsWritableOffset) (w := 1) (by decide))
      (fun _ _ h => h)
  have hh := UInt64.toNat_lt STACK_MEM_HI
  have r1 := room.1
  have r2 := room.2
  have e24 : (24 : UInt64).toNat = 24 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have s24 : (w.stackSp - 24).toNat = w.stackSp.toNat - 24 :=
    u64_sub_toNat_noWrap (a := w.stackSp) (b := 24) (by omega)
  let mCtx := w.stackSp - 24
  have hmCtx : mCtx.toNat = w.stackSp.toNat - 24 := s24
  have ad : ∀ o : UInt64, o.toNat + 8 ≤ 24 → (mCtx + o).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    intro o ho
    rw [UInt64.toNat_add, hmCtx, Nat.mod_eq_of_lt (by omega)]
    omega
  refine seq (Q := fun p t => p = mCtx ∧ t = { w with stackSp := mCtx }) ⟨_, _, rfl, rfl, rfl⟩ fun p t qp => ?_
  obtain ⟨rfl, rfl⟩ := qp
  have hnw0 : (mCtx + 0).toNat = mCtx.toNat := by rw [u64_add_0]
  have hnw1 : (mCtx + 8).toNat = mCtx.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hnw2 : (mCtx + 16).toNat = mCtx.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have hd10 : spansDisjoint (mCtx + 8) 8 (mCtx + 0) 8 := by
    unfold spansDisjoint
    omega
  have hd20 : spansDisjoint (mCtx + 16) 8 (mCtx + 0) 8 := by
    unfold spansDisjoint
    omega
  have hd21 : spansDisjoint (mCtx + 16) 8 (mCtx + 8) 8 := by
    unfold spansDisjoint
    omega
  refine seq_u (Q := fun t1 => MemStackOr w t1 (fun _ => False) ∧ t1.stackSp = mCtx ∧ Plain w t1 ∧
    t1.readU64 (mCtx + 0) = trailStartOf mkts ∧
    ∀ x : Ptr, w.stackSp.toNat ≤ x.toNat → t1.mem x = w.mem x) ?_ fun t1 q1 => ?_
  · obtain ⟨t1, r1s, f1, s1s, p1, rd1, -, ab1⟩ :=
      stk_store_read { w with stackSp := mCtx } mCtx 0 (trailStartOf mkts) (ad 0 (by omega))
    refine ⟨t1, r1s, f1, s1s, Plain.trans ⟨_, _, rfl⟩ p1, rd1, fun x hx => ab1 x ?_⟩
    unfold inSpan
    omega
  refine seq_u (Q := fun t2 => MemStackOr w t2 (fun _ => False) ∧ t2.stackSp = mCtx ∧ Plain w t2 ∧
    t2.readU64 (mCtx + 0) = trailStartOf mkts ∧ t2.readU64 (mCtx + 8) = AccountView.keyPtr r.percProg ∧
    ∀ x : Ptr, w.stackSp.toNat ≤ x.toNat → t2.mem x = w.mem x) ?_ fun t2 q2 => ?_
  · obtain ⟨t2, r2s, f2, s2s, p2, rd2, pr2, ab2⟩ :=
      stk_store_read t1 mCtx 8 (AccountView.keyPtr r.percProg) (ad 8 (by omega))
    refine ⟨t2, r2s, q1.1.trans_same f2, s2s.trans q1.2.1, q1.2.2.1.trans p2, ?_, rd2, fun x hx => ?_⟩
    · exact (pr2 (mCtx + 0) hd10 (by omega)).trans q1.2.2.2.1
    · exact (ab2 x (fun hin => by
        unfold inSpan at hin
        omega)).trans (q1.2.2.2.2 x hx)
  refine seq_u (Q := fun t3 => MemStackOr w t3 (fun _ => False) ∧ t3.stackSp = mCtx ∧ Plain w t3 ∧
    t3.readU64 (mCtx + 0) = trailStartOf mkts ∧ t3.readU64 (mCtx + 8) = AccountView.keyPtr r.percProg ∧
    t3.readU64 (mCtx + 16) = UInt64.ofNat mkts.length ∧
    ∀ x : Ptr, w.stackSp.toNat ≤ x.toNat → t3.mem x = w.mem x) ?_ fun t3 q3 => ?_
  · obtain ⟨t3, r3s, f3, s3s, p3, rd3, pr3, ab3⟩ :=
      stk_store_read t2 mCtx 16 (UInt64.ofNat mkts.length) (ad 16 (by omega))
    refine ⟨t3, r3s, q2.1.trans_same f3, s3s.trans q2.2.1, q2.2.2.1.trans p3, ?_, ?_, rd3, fun x hx => ?_⟩
    · exact (pr3 (mCtx + 0) hd20 (by omega)).trans q2.2.2.2.1
    · exact (pr3 (mCtx + 8) hd21 (by omega)).trans q2.2.2.2.2.1
    · exact (ab3 x (fun hin => by
        unfold inSpan at hin
        omega)).trans (q2.2.2.2.2.2 x hx)
  have ls3 : LocalStackRun 24 w t3 := by
    have eq3 : t3.stackSp.toNat = w.stackSp.toNat - 24 := by
      rw [q3.2.1, hmCtx]
    exact ⟨q3.1, q3.2.2.1, ⟨by omega, by omega⟩, q3.2.2.2.2.2.2, fun ha => by omega⟩
  have fh3 := fh.local_frame ls3 lay.mV lay.mP lay.mHp lay.mHg lay.mHg lay.mM lay.mMD
  have rm3 : StackRoom t3 192 := by
    unfold StackRoom
    rw [q3.2.1, hmCtx]
    exact ⟨by omega, by omega⟩
  have eCap3 : t3.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.capital) =
      s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.capital) :=
    (ls3.readU64 (inAccMem_sub lay.mP (off := PflOff.capital) (w := 8) (by decide))).trans eCap0
  have eLock3 : t3.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.totalLockedMm) =
      s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.totalLockedMm) :=
    (ls3.readU64 (inAccMem_sub lay.mP (off := PflOff.totalLockedMm) (w := 8) (by decide))).trans eLock0
  let totCap := s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.capital) +
    s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.totalLockedMm)
  refine seq (Q := fun res t4 => res.1 = totCap ∧ LocalStackRun 192 t3 t4) ?_ fun res t4 q4 => ?_
  · obtain ⟨t4, hnav, ls4⟩ := loadFreshPvNav_ok lay.mV lay.mP lay.mHp lay.mHg lay.mM lay.mMD
      (by omega) (by rw [q3.2.1]
                     exact Nat.le_refl _) rm3 q3.2.2.2.1 q3.2.2.2.2.1 q3.2.2.2.2.2.1 fh3
    rw [eCap3, eLock3] at hnav
    exact ⟨_, t4, hnav, rfl, ls4⟩
  dsimp only
  rw [q4.1]
  have ls34 := ls3.trans q4.2
  have hreq' := hreq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hreq'
  obtain ⟨⟨⟨hr1, hr2⟩, hr3⟩, -⟩ := hreq'
  have htotPos : w.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares) ≠ 0 := by
    have hlt := UInt64.lt_of_lt_of_le hr1 (UInt64.le_trans hr2 hr3)
    intro h0
    rw [h0] at hlt
    exact absurd hlt (by decide)
  have hleTot : (w.readU64 (ix.ptr + 1)).toNat ≤
      (w.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat :=
    UInt64.le_iff_toNat_le.mp (UInt64.le_trans hr2 hr3)
  have rm4 : StackRoom t4 8 := ls34.step.room_after (room.mono (by omega))
  by_cases hzc : (totCap == 0) = true
  · have hc0' : totCap = 0 := beq_iff_eq.mp hzc
    simp only [hzc, ↓reduceIte]
    refine seq_pure ?_
    have eWrt4 : t4.readU8 (r.vault + ABI.accIsWritableOffset) =
        s0.readU8 (r.vault + ABI.accIsWritableOffset) :=
      (ls34.readU8 (inAccMem_sub lay.mHv (off := ABI.accIsWritableOffset) (w := 1) (by decide))).trans eWrt
    have ePend4 : t4.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares) =
        s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares) :=
      (ls34.readU64 (inAccMem_sub lay.mV (off := PvOff.totalPendingShares) (w := 8) (by decide))).trans ePend
    have eZeroCap : (0 : UInt64) = UInt64.ofNat (floorMulDiv (s0.readU64 (ix.ptr + 1)).toNat totCap.toNat
        (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat) := by
      rw [hc0']
      have e0n : (0 : UInt64).toNat = 0 := rfl
      simp [floorMulDiv, e0n]
    exact reqCommit_ok r s0 t4 (w.readU64 (ix.ptr + 1)) 0 unlockSlot lay eWrt4 ePend4 eReq eZeroCap hUnl
      (hw.trans_same ls34.frame) (p0.trans ls34.plain) rh
  · have hzcB : (totCap == 0) = false := Bool.eq_false_iff.mpr hzc
    simp only [hzcB, Bool.false_eq_true, ↓reduceIte]
    have bnd : floorMulDiv (w.readU64 (ix.ptr + 1)).toNat totCap.toNat
        (w.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ hleTot) totCap.toNat_lt
    let expCapPay := UInt64.ofNat (floorMulDiv (s0.readU64 (ix.ptr + 1)).toNat totCap.toNat
      (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat)
    refine seq (Q := fun cp t5 => cp = expCapPay ∧ LocalStackRun 8 t4 t5) ?_ fun cp t5 q5 => ?_
    · obtain ⟨cp, t5, hcp, vcp, ls5⟩ := mulDiv64_local htotPos bnd rm4
      refine ⟨cp, t5, hcp, UInt64.toNat_inj.mp ?_, ls5⟩
      dsimp only [expCapPay]
      rw [← eReq, ← eTot, vcp, UInt64.toNat_ofNat', Nat.mod_eq_of_lt bnd]
    have ls45 := ls34.trans q5.2
    have eWrt5 : t5.readU8 (r.vault + ABI.accIsWritableOffset) =
        s0.readU8 (r.vault + ABI.accIsWritableOffset) :=
      (ls45.readU8 (inAccMem_sub lay.mHv (off := ABI.accIsWritableOffset) (w := 1) (by decide))).trans eWrt
    have ePend5 : t5.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares) =
        s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares) :=
      (ls45.readU64 (inAccMem_sub lay.mV (off := PvOff.totalPendingShares) (w := 8) (by decide))).trans ePend
    exact reqCommit_ok r s0 t5 (w.readU64 (ix.ptr + 1)) cp unlockSlot lay eWrt5 ePend5 eReq q5.1 hUnl
      (hw.trans_same ls45.frame) (p0.trans ls45.plain) rh

private theorem reqNav_ok (r : ReqAccs) (mkts : List AccountView) (ix : LeanSVM.ByteSlice)
    (s0 w : SvmState) (hw : MemStackOr s0 w (fun _ => False)) (p0 : Plain s0 w)
    (room : StackRoom w 300) (lay : ReqLay r ix mkts)
    (hreq : (decide (w.readU64 (ix.ptr + 1) > 0) &&
      decide (w.readU64 (ix.ptr + 1) ≤ w.readU64 (AccountView.dataPtr r.receipt + PvRecOff.shares)) &&
      decide (w.readU64 (AccountView.dataPtr r.receipt + PvRecOff.shares) ≤
        w.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)) &&
      decide (w.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares) - w.readU64 (ix.ptr + 1) ≥
        DEAD_PV_SHARES)) = true)
    (rh : ReqHyp r ix s0) (fh : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mkts s0.slot 2 w) :
    ∃ s1, reqNav r (11 - 6 + UInt64.ofNat mkts.length) ix s0.slot
        (w.readU64 (ix.ptr + 1)) (w.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)) w =
      .ok () s1 ∧ ReqPost r ix s0 s1 := by
  have nMktsEq : (11 - 6 + UInt64.ofNat mkts.length) - 5 = UInt64.ofNat mkts.length := by
    have hle : mkts.length ≤ 8 := fh.mktsLen
    apply UInt64.toNat_inj.mp
    have h1 : ((11 : UInt64) - 6).toNat = 5 := rfl
    have h2 : (UInt64.ofNat mkts.length).toNat = mkts.length := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h3 : ((11 : UInt64) - 6 + UInt64.ofNat mkts.length).toNat = 5 + mkts.length := by
      rw [UInt64.toNat_add, h1, h2, Nat.mod_eq_of_lt (by omega)]
    have h4 : (5 : UInt64).toNat = 5 := rfl
    have hnw : 5 ≤ ((11 : UInt64) - 6 + UInt64.ofNat mkts.length).toNat := by
      rw [h3]
      omega
    have hsub : ((11 : UInt64) - 6 + UInt64.ofNat mkts.length - 5).toNat =
        ((11 : UInt64) - 6 + UInt64.ofNat mkts.length).toNat - (5 : UInt64).toNat := by
      refine u64_sub_toNat_noWrap ?_
      rw [h4]
      exact hnw
    rw [hsub, h3, h4, h2]
    omega
  have rd0 : ∀ {p : Ptr}, inAccMem p 8 → w.readU64 p = s0.readU64 p :=
    fun m => CpiBufAuto.readU64_outside_writes hw m (fun _ _ h => h)
  have eDel := rd0 (inAccMem_sub lay.mV (off := PvOff.withdrawDelaySlots) (w := 8) (by decide))
  have hmkt : (if UInt64.ofNat mkts.length > 0 then AccountView.nextCursor r.percProg
      else pure 0) w = .ok (trailStartOf mkts) w := mktStart_eval fh.mktsLen fh.mktsAt
  unfold reqNav
  refine seq_ld rfl ?_
  rw [eDel]
  refine seq_add rh.fitUnlock ?_
  rw [nMktsEq]
  have tailOk := reqNavTail_ok r mkts ix s0 w hw p0 room lay hreq rh fh
    (s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots)) rfl
  cases mkts with
  | nil =>
    have hn0 : ¬ (UInt64.ofNat ([] : List AccountView).length > 0) := by decide
    simp only [hn0, ↓reduceIte]
    exact seq_pure tailOk
  | cons m0 rest =>
    have hl : (m0 :: rest).length ≤ 8 := fh.mktsLen
    have hnPos : UInt64.ofNat (m0 :: rest).length > 0 := by
      refine UInt64.lt_iff_toNat_lt.mpr ?_
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      simp
    simp only [hnPos, ↓reduceIte] at hmkt ⊢
    refine seq (Q := fun ms t => ms = trailStartOf (m0 :: rest) ∧ t = w) ⟨_, w, hmkt, rfl, rfl⟩ fun _ _ q => ?_
    rw [q.1, q.2]
    exact tailOk

/-- Constructive forward execution of `PercolatorVault.handleRequestWithdrawVault` (Op 5) for both
    flat and open LP portfolios (`n = 5 + k`, `0 ≤ k ≤ 8`) and arbitrary `withdrawDelaySlots`. -/
theorem handleRequestWithdrawVault_exists (input : Ptr) (r : ReqAccs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hdr : ReqHdr (11 - 6 + UInt64.ofNat mkts.length) input r ix progId s)
    (room : StackRoom s 400) (align : s.stackSp.toNat % 8 = 0)
    (lay : ReqLay r ix mkts) (rh : ReqHyp r ix s)
    (fh : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mkts s.slot 2 s) :
    ∃ s1, handleRequestWithdrawVault input s = .ok () s1 ∧ ReqPost r ix s s1 := by
  rw [req_split]
  obtain ⟨hp, c1, c2, c3, c4, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14,
    g15, g16, g17, g18⟩ := hdr
  have e40 : ((40 : UInt64) + 7 &&& 18446744073709551608) = 40 := by decide
  have hh := UInt64.toNat_lt STACK_MEM_HI
  have e40n : (40 : UInt64).toNat = 40 := rfl
  have e0n : (0 : UInt64).toNat = 0 := rfl
  have r1 := room.1
  have r2 := room.2
  have s40 : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega)
  have q1 : StackRoom s ((40 : UInt64) + 7 &&& 18446744073709551608).toNat := by
    rw [e40]
    exact room.mono (by decide)
  have q2 : s.stackSp - ((40 : UInt64) + 7 &&& 18446744073709551608) ≠ 0 := by
    rw [e40]
    intro h0
    have := congrArg UInt64.toNat h0
    rw [s40] at this
    omega
  have q3 : (s.stackSp - ((40 : UInt64) + 7 &&& 18446744073709551608)).toNat % 8 = 0 := by
    rw [e40, s40]
    omega
  have q4 : (s.stackSp - ((40 : UInt64) + 7 &&& 18446744073709551608)).toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [e40, s40]
    omega
  unfold reqPre
  show ∃ u, _ ∧ _
  repeat
    svm_fwd_step using [fwd_of_eq hp, fwd_of_eq c1, fwd_of_eq c2, fwd_of_eq c3, fwd_of_eq c4]
  rename_i fmA rc w cert pAll pRc pSp pSlot pEp pEpoch pLs pTs fm1 fm
  have hF : MemStackOr s w (fun _ => False) := fm.weaken fun x hx => by simp at hx
  have hsp : w.stackSp = s.stackSp - 40 := by rw [pSp, e40]
  have hcs : w.readU64 (s.stackSp - ((40 : UInt64) + 7 &&& 18446744073709551608) + 0) = s.slot := by
    rw [UInt64.add_zero, pSlot]
  rw [hcs]
  have rw' : StackRoom w 300 := by
    unfold StackRoom at room ⊢
    rw [hsp, s40]
    omega
  have pS : Plain s w := Plain.trans ⟨_, _, rfl⟩ (PlainM.sysClock _ _ rc w (Nat.zero_le _) cert.run).1
  have rd0 : ∀ {p : Ptr}, inAccMem p 8 → w.readU64 p = s.readU64 p :=
    fun m => CpiBufAuto.readU64_outside_writes hF m (fun _ _ h => h)
  have eI := rd0 (inAccMem_sub lay.mI (off := 1) (w := 8) (by decide))
  have eS := rd0 (inAccMem_sub lay.mR (off := PvRecOff.shares) (w := 8) (by decide))
  have eT := rd0 (inAccMem_sub lay.mV (off := PvOff.totalShares) (w := 8) (by decide))
  have hreqW : (decide (w.readU64 (ix.ptr + 1) > 0) &&
      decide (w.readU64 (ix.ptr + 1) ≤ w.readU64 (AccountView.dataPtr r.receipt + PvRecOff.shares)) &&
      decide (w.readU64 (AccountView.dataPtr r.receipt + PvRecOff.shares) ≤
        w.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)) &&
      decide (w.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares) - w.readU64 (ix.ptr + 1) ≥
        DEAD_PV_SHARES)) = true := by
    rw [eI, eS, eT]
    exact g17
  have av0 : ∀ {p : Ptr} {w0 : UInt64}, CpiBufAuto.Avoids p w0 (fun _ => False) := fun _ _ h => h
  have fhW := fh.mem_frame hF lay.mV lay.mP lay.mHp lay.mHg lay.mHg lay.mM lay.mMD
    av0 av0 av0 av0 av0 (fun _ _ => av0) (fun _ _ => av0)
  rw [← eI, ← eT]
  exact reqNav_ok r mkts ix s w hF pS rw' lay hreqW rh fhW

/-- Path 1 Step 1 specialization: constructive `handleRequestWithdrawVault` when `withdrawDelaySlots > 0`. -/
theorem handleRequestWithdrawVault_delayed_exists (input : Ptr) (r : ReqAccs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (_hDelay : s.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) > 0)
    (hdr : ReqHdr (11 - 6 + UInt64.ofNat mkts.length) input r ix progId s)
    (room : StackRoom s 400) (align : s.stackSp.toNat % 8 = 0)
    (lay : ReqLay r ix mkts) (rh : ReqHyp r ix s)
    (fh : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mkts s.slot 2 s) :
    ∃ s1, handleRequestWithdrawVault input s = .ok () s1 ∧ ReqPost r ix s s1 :=
  handleRequestWithdrawVault_exists input r mkts ix progId s hdr room align lay rh fh

/-! ### 4. Generalized `cpiVaultTransfer7` for `0 ≤ k ≤ 8` Trailing Markets -/

/-- Trailing read-only CPI meta entries (`isWritable = 0`, `isSigner = 0`) for market accounts. -/
def trailEntries (mkts : List AccountView) : List MetaEntry :=
  mkts.map fun m => (m, 0, 0)

/-- CPI meta entries of `cpiVaultTransfer7` with `mkts` trailing read-only markets. -/
def vtEntriesTrail (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView)
    (mkts : List AccountView) : List MetaEntry :=
  vtEntries dex vaultPfl pda tokAcc mint dexVault tokProg ++ trailEntries mkts

/-- CPI account views of `cpiVaultTransfer7` with `mkts` trailing markets. -/
def vtViewsTrail (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView)
    (mkts : List AccountView) : List AccountView :=
  [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg] ++ mkts

/-- CPI buffer layout of `cpiVaultTransfer7` with `mkts` trailing markets (`buf + 40` metas, `buf + 280` infos). -/
def vtLayoutTrail (buf : Ptr) (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView)
    (mkts : List AccountView) : CpiBufLayout :=
  ⟨buf, buf + 40, buf + 280, vtEntriesTrail dex vaultPfl pda tokAcc mint dexVault tokProg mkts,
    vtViewsTrail dex vaultPfl pda tokAcc mint dexVault tokProg mkts, buf + 1136 + 56, 1⟩

/-- Marshalled `WithdrawCollateral` layout at caller state `s` with `mkts` trailing markets. -/
abbrev VLTrail (s : SvmState) (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView)
    (mkts : List AccountView) : CpiBufLayout :=
  vtLayoutTrail (s.stackSp - 1208) dex vaultPfl pda tokAcc mint dexVault tokProg mkts

/-- Account geometry of the seven CPI accounts plus `mkts` trailing markets at the caller state. -/
structure VtGeomTrail (s : SvmState) (dex vaultPfl pda destTok mint dexVault tokProg : AccountView)
    (mkts : List AccountView) : Prop where
  span : ∀ a ∈ vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts,
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  lenMax : ∀ a ∈ [vaultPfl, destTok, dexVault], s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  pFit : PflOff.size.toNat ≤ (s.readU64 (vaultPfl + ABI.accDataLenOffset)).toNat
  dFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (destTok + ABI.accDataLenOffset)).toNat
  vFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (dexVault + ABI.accDataLenOffset)).toNat

/-- Core's `WithdrawCollateral` contract for `[7] ++ amount_le` with `7 + k` (`0 ≤ k ≤ 8`) accounts:
    the callee succeeds with a committed-safe proposal that credits `destTok`, debits `dexVault` by `amount`,
    and leaves `vaultPfl` satisfying the post-withdraw exit-gate words. -/
def CoreVaultWithdrawTrailPaymentContract (s : SvmState)
    (percProg dex vaultPfl pda destTok mint dexVault tokProg : AccountView)
    (mkts : List AccountView) (amount : UInt64) : Prop :=
  ∀ u, u.txDataAllocated = s.txDataAllocated →
    CpiInvokeSpec s u (VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call percProg
      ⟨s.stackSp - 1208 + 1120, 9⟩
      (VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).entries
      (VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).views →
    memReadBytes u.mem ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u).dataPtr 9 =
      [IxOp.withdrawCollateral] ++ u64ToLeBytes amount →
    cpiPrivilegesValid u.mem ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u) = true →
    ∃ prop, cpiDataLensValid u.mem prop
        ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u)
        ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u).infos = true ∧
      s.cpiHandler u.mem ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u) = (0, prop) ∧
      (cpiModeOf u ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u) == .committed →
        cpiCommittedWritebackOk u.mem prop
          ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u) = true) ∧
      s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease u.mem prop
        ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u)
        ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u).infos ∧
      s.txDataAllocated + cpiTotalDataIncrease u.mem prop
        ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u)
        ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u).infos ≤ MAX_TX_DATA_ALLOC ∧
      memReadU64 prop (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) =
        memReadU64 u.mem (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) + amount ∧
      memReadU64 prop (AccountView.dataPtr dexVault + SPL_TOKEN_AMOUNT_OFF) =
        memReadU64 u.mem (AccountView.dataPtr dexVault + SPL_TOKEN_AMOUNT_OFF) - amount ∧
      (memReadU64 u.mem (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF)).toNat + amount.toNat < 2 ^ 64 ∧
      amount.toNat ≤ (memReadU64 u.mem (AccountView.dataPtr dexVault + SPL_TOKEN_AMOUNT_OFF)).toNat ∧
      GateWords (memReadU64 prop) (AccountView.dataPtr vaultPfl)

private def MemOnly (s t : SvmState) : Prop := ∃ m, t = { s with mem := m }

private theorem MemOnly.refl (s : SvmState) : MemOnly s s := ⟨s.mem, rfl⟩

private theorem MemOnly.trans {s t u : SvmState} (h1 : MemOnly s t) (h2 : MemOnly t u) : MemOnly s u := by
  obtain ⟨m1, rfl⟩ := h1
  obtain ⟨m2, rfl⟩ := h2
  exact ⟨m2, rfl⟩

private theorem MemOnly.cfg {s t : SvmState} (h : MemOnly s t) : CfgKept s t := by
  obtain ⟨_, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

private theorem writeMetasList_memOnly (p : Ptr) (es : List MetaEntry) {s t : SvmState}
    (h : writeMetasList p es s = .ok () t) : MemOnly s t := by
  induction es generalizing p s with
  | nil =>
    cases h
    exact MemOnly.refl _
  | cons _ _ ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp h
    have hu : MemOnly s u := by
      cases head
      exact ⟨_, rfl⟩
    exact hu.trans (ih (p + 16) tail)

private theorem writeInfosList_memOnly (p : Ptr) (vs : List AccountView) {s t : SvmState}
    (h : writeInfosList p vs s = .ok () t) : MemOnly s t := by
  induction vs generalizing p s with
  | nil =>
    cases h
    exact MemOnly.refl _
  | cons _ _ ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp h
    have hu : MemOnly s u := by
      cases head
      exact ⟨_, rfl⟩
    exact hu.trans (ih (p + 56) tail)

private theorem expectedCpiMetasList_append (es1 es2 : List MetaEntry) :
    expectedCpiMetasList (es1 ++ es2) = expectedCpiMetasList es1 ++ expectedCpiMetasList es2 := by
  induction es1 with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨_, _, _⟩
    simp only [List.cons_append, expectedCpiMetasList]
    exact congrArg _ ih

private theorem expectedCpiInfosList_append (s : SvmState) (p : Ptr) (vs1 vs2 : List AccountView)
    (hNW : p.toNat + 56 * vs1.length < 2 ^ 64) :
    expectedCpiInfosList s p (vs1 ++ vs2) =
      expectedCpiInfosList s p vs1 ++ expectedCpiInfosList s (p + UInt64.ofNat (56 * vs1.length)) vs2 := by
  induction vs1 generalizing p with
  | nil => simp [expectedCpiInfosList]
  | cons a rest ih =>
    have e56 : (56 : UInt64).toNat = 56 := rfl
    have ha : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by
      simp only [List.length_cons] at hNW
      omega)
    have hp' : p + 56 + UInt64.ofNat (56 * rest.length) = p + UInt64.ofNat (56 * (a :: rest).length) := by
      apply UInt64.toNat_inj.mp
      simp only [List.length_cons] at hNW ⊢
      have hm1 : (UInt64.ofNat (56 * rest.length)).toNat = 56 * rest.length := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hm2 : (UInt64.ofNat (56 * (rest.length + 1))).toNat = 56 * (rest.length + 1) := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hw1 : p.toNat + 56 + (UInt64.ofNat (56 * rest.length)).toNat < 2 ^ 64 := by
        rw [hm1]
        omega
      have hw2 : p.toNat + (UInt64.ofNat (56 * (rest.length + 1))).toNat < 2 ^ 64 := by
        rw [hm2]
        omega
      rw [u64_add_toNat_noWrap (by omega), hm1, ha, u64_add_toNat_noWrap (by omega), hm2]
      omega
    simp only [List.cons_append, expectedCpiInfosList]
    congr 1
    rw [ih (p + 56) (by
      simp only [List.length_cons] at hNW
      omega), hp']

private theorem decodeCpiMetas_add (mem : Ptr → UInt8) (p : Ptr) (a b : Nat)
    (hNW : p.toNat + 16 * a < 2 ^ 64) :
    decodeCpiMetas mem p (a + b) =
      decodeCpiMetas mem p a ++ decodeCpiMetas mem (p + UInt64.ofNat (16 * a)) b := by
  induction a generalizing p with
  | zero => simp [decodeCpiMetas]
  | succ k ih =>
    have e16 : (16 : UInt64).toNat = 16 := rfl
    have ha : (p + 16).toNat = p.toNat + 16 := u64_add_toNat_noWrap (by omega)
    have hp' : p + 16 + UInt64.ofNat (16 * k) = p + UInt64.ofNat (16 * (k + 1)) := by
      apply UInt64.toNat_inj.mp
      have hm1 : (UInt64.ofNat (16 * k)).toNat = 16 * k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hm2 : (UInt64.ofNat (16 * (k + 1))).toNat = 16 * (k + 1) := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hw1 : p.toNat + 16 + (UInt64.ofNat (16 * k)).toNat < 2 ^ 64 := by
        rw [hm1]
        omega
      have hw2 : p.toNat + (UInt64.ofNat (16 * (k + 1))).toNat < 2 ^ 64 := by
        rw [hm2]
        omega
      rw [u64_add_toNat_noWrap (by omega), hm1, ha, u64_add_toNat_noWrap (by omega), hm2]
      omega
    rw [Nat.succ_add, decodeCpiMetas, decodeCpiMetas, List.cons_append]
    congr 1
    rw [ih (p + 16) (by omega), hp']

private theorem decodeCpiInfos_add (mem : Ptr → UInt8) (p : Ptr) (a b : Nat)
    (hNW : p.toNat + 56 * a < 2 ^ 64) :
    decodeCpiInfos mem p (a + b) =
      decodeCpiInfos mem p a ++ decodeCpiInfos mem (p + UInt64.ofNat (56 * a)) b := by
  induction a generalizing p with
  | zero => simp [decodeCpiInfos]
  | succ k ih =>
    have e56 : (56 : UInt64).toNat = 56 := rfl
    have ha : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
    have hp' : p + 56 + UInt64.ofNat (56 * k) = p + UInt64.ofNat (56 * (k + 1)) := by
      apply UInt64.toNat_inj.mp
      have hm1 : (UInt64.ofNat (56 * k)).toNat = 56 * k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hm2 : (UInt64.ofNat (56 * (k + 1))).toNat = 56 * (k + 1) := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hw1 : p.toNat + 56 + (UInt64.ofNat (56 * k)).toNat < 2 ^ 64 := by
        rw [hm1]
        omega
      have hw2 : p.toNat + (UInt64.ofNat (56 * (k + 1))).toNat < 2 ^ 64 := by
        rw [hm2]
        omega
      rw [u64_add_toNat_noWrap (by omega), hm1, ha, u64_add_toNat_noWrap (by omega), hm2]
      omega
    rw [Nat.succ_add, decodeCpiInfos, decodeCpiInfos, List.cons_append]
    congr 1
    rw [ih (p + 56) (by omega), hp']

private theorem appendTrailReadonlyLoop_ok (s0 : SvmState) (mBase iBase : Ptr) (nTotal : Nat)
    (hn8 : nTotal ≤ 8) (hmBound : mBase.toNat + 16 * nTotal ≤ iBase.toNat)
    (hiBound : iBase.toNat + 56 * nTotal ≤ STACK_MEM_HI.toNat) :
    ∀ (tail : List AccountView) (cur i : Ptr) (s : SvmState),
      i.toNat + tail.length = nTotal → 0 < tail.length →
      (∀ m ∈ tail, inAccMem m 88) → (∀ m ∈ tail, s.readU8 m = ABI.nonDupMarker) →
      TrailCursors cur tail s → (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = s0.mem x) →
      ∃ t, appendTrailReadonlyLoop cur mBase iBase i (UInt64.ofNat nTotal) s = .ok () t ∧
        MemOnly s t ∧ MetasReady t (mBase + i * 16) (trailEntries tail) ∧
        InfosReady s0 t (iBase + i * 56) tail ∧
        ∀ x : Ptr, ¬ inSpanNat (mBase + i * 16) (16 * tail.length) x →
          ¬ inSpanNat (iBase + i * 56) (56 * tail.length) x → t.mem x = s.mem x := by
  intro tail
  induction tail with
  | nil =>
    intro cur i s _ hpos
    cases hpos
  | cons m rest ih =>
    intro cur i s hiEq hpos hm hnd hc hAbv
    have hm' := hm
    have hnd' := hnd
    have hS : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hnLT : nTotal < 2 ^ 64 := by omega
    have hiLT : i.toNat < nTotal := by
      simp only [List.length_cons] at hiEq
      omega
    have hiLe : i.toNat + 1 ≤ nTotal := by omega
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h56 : (56 : UInt64).toNat = 56 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hcur : cur = m := by
      cases rest with
      | nil => exact hc
      | cons m' tl => exact hc.1
    subst hcur
    have hm16 : (mBase + i * 16).toNat = mBase.toNat + 16 * i.toNat := by
      have hi16 : (i * 16).toNat = i.toNat * 16 := by
        rw [UInt64.toNat_mul, h16, Nat.mod_eq_of_lt (by omega)]
      have hw : mBase.toNat + (i * 16).toNat < 2 ^ 64 := by
        rw [hi16]
        omega
      rw [u64_add_toNat_noWrap hw, hi16]
      omega
    have hi56 : (iBase + i * 56).toNat = iBase.toNat + 56 * i.toNat := by
      have hi56' : (i * 56).toNat = i.toNat * 56 := by
        rw [UInt64.toNat_mul, h56, Nat.mod_eq_of_lt (by omega)]
      have hw : iBase.toNat + (i * 56).toNat < 2 ^ 64 := by
        rw [hi56']
        omega
      rw [u64_add_toNat_noWrap hw, hi56']
      omega
    have hCond1 : i < 16 := UInt64.lt_iff_toNat_lt.mpr (by
      rw [h16]
      omega)
    have hCond2 : i < UInt64.ofNat nTotal := UInt64.lt_iff_toNat_lt.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hnLT]
      exact hiLT)
    have hDup : PercolatorVault.requireNonDup cur s = .ok () s := by
      have hcur0 : rawLoadU8 cur s = .ok (s.readU8 cur) s := rfl
      have hndCur : s.readU8 cur = ABI.nonDupMarker := hnd' cur (by simp)
      unfold PercolatorVault.requireNonDup
      rw [bind_ok hcur0, hndCur]
      rfl
    obtain ⟨t1, hM1raw⟩ := writeMetasList_ok [(cur, 0, 0)] (mBase + i * 16) s
    have hM1 : CPI.writeMeta (mBase + i * 16) cur 0 0 s = .ok () t1 := by
      cases h1c : CPI.writeMeta (mBase + i * 16) cur 0 0 s with
      | err c w =>
        simp [writeMetasList, Bind.bind, SolanaM.bind, h1c] at hM1raw
      | ok _ w =>
        simp [writeMetasList, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h1c] at hM1raw
        subst hM1raw
        rfl
    have hmSpec := writeMetasList_ok_spec [(cur, 0, 0)] (mBase + i * 16) s t1 (by
      simp only [List.length_cons, List.length_nil]
      omega) hM1raw
    have hMem1 : MemOnly s t1 := by
      cases hM1
      exact ⟨_, rfl⟩
    have hMr1 : MetasReady t1 (mBase + i * 16) [(cur, 0, 0)] :=
      MetasReady.of_write (by
        simp only [List.length_cons, List.length_nil]
        omega) hM1raw
    obtain ⟨t2, hI1raw⟩ := writeInfosList_ok [cur] (iBase + i * 56) t1
    have hI1 : CPI.writeAccountInfo (iBase + i * 56) cur t1 = .ok () t2 := by
      cases h2c : CPI.writeAccountInfo (iBase + i * 56) cur t1 with
      | err c w =>
        simp [writeInfosList, Bind.bind, SolanaM.bind, h2c] at hI1raw
      | ok _ w =>
        simp [writeInfosList, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h2c] at hI1raw
        subst hI1raw
        rfl
    have hAbv1 : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t1.mem x = s0.mem x := fun x hx => by
      rw [hmSpec.2.2.2.2.2.2 x (fun hin => by
        unfold inSpanNat at hin
        simp only [List.length_cons, List.length_nil] at hin
        omega), hAbv x hx]
    have hWin1 : ∀ a ∈ [cur], AccWindow a := fun a ha => by
      rw [List.mem_singleton.mp ha]
      exact AccWindow.of_inAccMem88 (hm' cur (by simp))
    have hiSpec := writeInfosList_accMem_spec (s₀ := s0) (s := t1) (t := t2) (views := [cur])
      (p := iBase + i * 56) (by
        simp only [List.length_cons, List.length_nil]
        omega) hWin1 hAbv1 hI1raw
    have hMem2 : MemOnly t1 t2 := by
      cases hI1
      exact ⟨_, rfl⟩
    have hIr2 : InfosReady s0 t2 (iBase + i * 56) [cur] :=
      InfosReady.of_write (by
        simp only [List.length_cons, List.length_nil]
        omega) hWin1 hAbv1 hI1raw
    have hMr2 : MetasReady t2 (mBase + i * 16) [(cur, 0, 0)] :=
      hMr1.preserve (W := inSpanNat (iBase + i * 56) 56) hiSpec.2.2.2.2.2.2.2 fun x hx => by
        unfold inSpanNat at hx ⊢
        simp only [List.length_cons, List.length_nil] at hx ⊢
        omega
    have hFrame2 : ∀ x : Ptr, ¬ inSpanNat (mBase + i * 16) 16 x → ¬ inSpanNat (iBase + i * 56) 56 x →
        t2.mem x = s.mem x := fun x hnx1 hnx2 => by
      rw [hiSpec.2.2.2.2.2.2.2 x (by simpa only [List.length_cons, List.length_nil] using hnx2),
        hmSpec.2.2.2.2.2.2 x (by simpa only [List.length_cons, List.length_nil] using hnx1)]
    rw [appendTrailReadonlyLoop]
    simp only [hCond1, ↓reduceDIte, hCond2, ↓reduceIte]
    rw [bind_ok hDup, bind_ok hM1, bind_ok hI1]
    cases rest with
    | nil =>
      have hnNext : ¬ (i + 1 < UInt64.ofNat nTotal) := by
        simp only [List.length_cons, List.length_nil] at hiEq
        have hiAdd : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
        intro hlt
        have hltNat := UInt64.lt_iff_toNat_lt.mp hlt
        rw [hiAdd, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hnLT] at hltNat
        omega
      simp only [hnNext, ↓reduceIte, pure]
      refine ⟨t2, rfl, hMem1.trans hMem2, hMr2, hIr2, fun x hx1 hx2 => ?_⟩
      simp only [List.length_cons, List.length_nil] at hx1 hx2
      exact hFrame2 x (by simpa using hx1) (by simpa using hx2)
    | cons m' tl =>
      have hiAdd : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
      have hnNext : i + 1 < UInt64.ofNat nTotal := UInt64.lt_iff_toNat_lt.mpr (by
        simp only [List.length_cons] at hiEq
        rw [hiAdd, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hnLT]
        omega)
      have hAbv2 : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t2.mem x = s.mem x := fun x hx =>
        hFrame2 x (by
          unfold inSpanNat
          omega) (by
          unfold inSpanNat
          omega)
      have hNc2 : AccountView.nextCursor cur t2 = .ok m' t2 := by
        have mCur := hm' cur (by simp)
        have hd1 : t2.readU8 cur = s.readU8 cur := by
          unfold SvmState.readU8
          exact hAbv2 cur mCur.1
        have hd2 : t2.readU64 (cur + ABI.accDataLenOffset) = s.readU64 (cur + ABI.accDataLenOffset) := by
          have md := CpiBufAuto.inAccMem_hdr_dataLen mCur
          refine readU64_eq_of_memEqRange (by
            have hmd := md.2
            omega) fun y hy => ?_
          have hmd1 := md.1
          unfold inSpan at hy
          exact hAbv2 y (by omega)
        exact nextCursor_congr hd1 hd2 hc.2.1
      have hndRest : ∀ q ∈ m' :: tl, t2.readU8 q = ABI.nonDupMarker := fun q hq => by
        have mq := hm' q (List.mem_cons_of_mem _ hq)
        unfold SvmState.readU8
        rw [hAbv2 q mq.1]
        exact hnd' q (List.mem_cons_of_mem _ hq)
      have hcRest : TrailCursors m' (m' :: tl) t2 := by
        have hEqHi : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t2.mem x = s.mem x := hAbv2
        clear ih
        cases tl with
        | nil => exact hc.2.2
        | cons m'' tl2 =>
          refine ⟨hc.2.2.1, ?_, ?_⟩
          · have mm' := hm' m' (by simp)
            exact nextCursor_congr (hEqHi m' mm'.1) (readU64_eq_of_memEqRange (by
              have h2 := (CpiBufAuto.inAccMem_hdr_dataLen mm').2
              omega) fun y hy => hEqHi y (by
              have h1 := (CpiBufAuto.inAccMem_hdr_dataLen mm').1
              unfold inSpan at hy
              omega)) hc.2.2.2.1
          · refine TrailCursors.mem_frame (s := s) (t := t2) (W := fun x => x.toNat < STACK_MEM_HI.toNat)
              (fun x hx => hEqHi x (by
                simp only [stackOrRegion, not_or, Nat.not_lt] at hx
                exact hx.1)) (m'' :: tl2)
              (fun q hq => hm' q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
              (fun q hq x hx hw => by
                have mq := hm' q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
                have hq1 := mq.1
                have hq2 := mq.2
                have e88 : (88 : UInt64).toNat = 88 := rfl
                have hq88 : (q + 88).toNat = q.toNat + 88 := u64_add_toNat_noWrap (by omega)
                unfold inSpan at hx
                omega) hc.2.2.2.2
      obtain ⟨t, hTail, hMemTail, hMrTail, hIrTail, hFrTail⟩ :=
        ih m' (i + 1) t2 (by
          simp only [List.length_cons] at hiEq ⊢
          omega) (by simp) (fun q hq => hm' q (List.mem_cons_of_mem _ hq)) hndRest hcRest
          (fun x hx => (hAbv2 x hx).trans (hAbv x hx))
      have hRestLe : i.toNat + 1 + (m' :: tl).length ≤ nTotal := by
        simp only [List.length_cons] at hiEq ⊢
        omega
      have hm16Next : (mBase + (i + 1) * 16).toNat = (mBase + i * 16).toNat + 16 := by
        have hi16' : ((i + 1) * 16).toNat = (i.toNat + 1) * 16 := by
          rw [UInt64.toNat_mul, hiAdd, h16, Nat.mod_eq_of_lt (by omega)]
        have hw : mBase.toNat + ((i + 1) * 16).toNat < 2 ^ 64 := by
          rw [hi16']
          omega
        rw [u64_add_toNat_noWrap hw, hi16']
        omega
      have hi56Next : (iBase + (i + 1) * 56).toNat = (iBase + i * 56).toNat + 56 := by
        have hi56' : ((i + 1) * 56).toNat = (i.toNat + 1) * 56 := by
          rw [UInt64.toNat_mul, hiAdd, h56, Nat.mod_eq_of_lt (by omega)]
        have hw : iBase.toNat + ((i + 1) * 56).toNat < 2 ^ 64 := by
          rw [hi56']
          omega
        rw [u64_add_toNat_noWrap hw, hi56']
        omega
      have hpMetaEq : mBase + i * 16 + UInt64.ofNat (16 * 1) = mBase + (i + 1) * 16 := by
        apply UInt64.toNat_inj.mp
        have h16n : (UInt64.ofNat (16 * 1)).toNat = 16 := by decide
        have hw : (mBase + i * 16).toNat + (UInt64.ofNat (16 * 1)).toNat < 2 ^ 64 := by
          rw [h16n]
          omega
        rw [u64_add_toNat_noWrap hw, h16n, hm16Next]
      have hpInfoEq : iBase + i * 56 + UInt64.ofNat (56 * 1) = iBase + (i + 1) * 56 := by
        apply UInt64.toNat_inj.mp
        have h56n : (UInt64.ofNat (56 * 1)).toNat = 56 := by decide
        have hw : (iBase + i * 56).toNat + (UInt64.ofNat (56 * 1)).toNat < 2 ^ 64 := by
          rw [h56n]
          omega
        rw [u64_add_toNat_noWrap hw, h56n, hi56Next]
      have hMrHead : MetasReady t (mBase + i * 16) [(cur, 0, 0)] :=
        hMr2.preserve (W := fun x => inSpanNat (mBase + (i + 1) * 16) (16 * (m' :: tl).length) x ∨
          inSpanNat (iBase + (i + 1) * 56) (56 * (m' :: tl).length) x)
          (fun x hx => hFrTail x (fun h1 => hx (Or.inl h1)) (fun h2 => hx (Or.inr h2)))
          fun x (hx : inSpanNat (mBase + i * 16) (16 * 1) x) hw => by
            unfold inSpanNat at hx hw
            rcases hw with hw1 | hw2
            · omega
            · omega
      have hIrHead : InfosReady s0 t (iBase + i * 56) [cur] :=
        hIr2.preserve (W := fun x => inSpanNat (mBase + (i + 1) * 16) (16 * (m' :: tl).length) x ∨
          inSpanNat (iBase + (i + 1) * 56) (56 * (m' :: tl).length) x)
          (fun x hx => hFrTail x (fun h1 => hx (Or.inl h1)) (fun h2 => hx (Or.inr h2)))
          fun x (hx : inSpanNat (iBase + i * 56) (56 * 1) x) hw => by
            unfold inSpanNat at hx hw
            rcases hw with hw1 | hw2
            · omega
            · omega
      have hMrComb : MetasReady t (mBase + i * 16) (trailEntries (cur :: m' :: tl)) := by
        refine ⟨by
          simp only [trailEntries, List.length_map, List.length_cons] at *
          omega, ?_⟩
        have haddLen : (trailEntries (cur :: m' :: tl)).length = 1 + (trailEntries (m' :: tl)).length := by
          simp [trailEntries, Nat.add_comm]
        have hMrH := hMrHead.2
        have hMrL1 : ([(cur, 0, 0)] : List MetaEntry).length = 1 := rfl
        rw [hMrL1] at hMrH
        rw [haddLen, decodeCpiMetas_add t.mem (mBase + i * 16) 1 (trailEntries (m' :: tl)).length (by omega),
          hpMetaEq, hMrH, hMrTail.2]
        simp [trailEntries, expectedCpiMetasList]
      have hIrComb : InfosReady s0 t (iBase + i * 56) (cur :: m' :: tl) := by
        refine ⟨by
          simp only [List.length_cons] at *
          omega, ?_⟩
        have haddLen : (cur :: m' :: tl).length = 1 + (m' :: tl).length := by
          simp [Nat.add_comm]
        have hIrH := hIrHead.2
        have hIrL1 : ([cur] : List AccountView).length = 1 := rfl
        rw [hIrL1] at hIrH
        rw [haddLen, decodeCpiInfos_add t.mem (iBase + i * 56) 1 (m' :: tl).length (by omega),
          hpInfoEq, hIrH, hIrTail.2]
        have hExp : expectedCpiInfosList s0 (iBase + i * 56) (cur :: m' :: tl) =
            expectedCpiInfosList s0 (iBase + i * 56) [cur] ++
              expectedCpiInfosList s0 (iBase + (i + 1) * 56) (m' :: tl) := by
          have := expectedCpiInfosList_append s0 (iBase + i * 56) [cur] (m' :: tl) (by
            simp only [List.length_singleton]
            omega)
          simpa only [List.singleton_append, List.length_singleton, hpInfoEq] using this
        exact hExp.symm
      simp only [hnNext, ↓reduceIte]
      rw [bind_ok hNc2]
      refine ⟨t, hTail, (hMem1.trans hMem2).trans hMemTail, hMrComb, hIrComb, fun x hx1 hx2 => ?_⟩
      simp only [List.length_cons, Nat.mul_succ] at hx1 hx2
      have h1a : ¬ inSpanNat (mBase + i * 16) 16 x := fun hin => hx1 (by
        unfold inSpanNat at hin ⊢
        omega)
      have h1b : ¬ inSpanNat (mBase + (i + 1) * 16) (16 * (m' :: tl).length) x := fun hin => hx1 (by
        simp only [List.length_cons, Nat.mul_succ] at hin
        unfold inSpanNat at hin ⊢
        omega)
      have h2a : ¬ inSpanNat (iBase + i * 56) 56 x := fun hin => hx2 (by
        unfold inSpanNat at hin ⊢
        omega)
      have h2b : ¬ inSpanNat (iBase + (i + 1) * 56) (56 * (m' :: tl).length) x := fun hin => hx2 (by
        simp only [List.length_cons, Nat.mul_succ] at hin
        unfold inSpanNat at hin ⊢
        omega)
      exact (hFrTail x h1b h2b).trans (hFrame2 x h1a h2a)

private theorem vt_fits_trail {s : SvmState} {buf : Ptr} (bg : CpiScratchBudget s 1208 buf)
    (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView)
    (mkts : List AccountView) (hlen : mkts.length ≤ 8) :
    (vtLayoutTrail buf dex vaultPfl pda tokAcc mint dexVault tokProg mkts).Fits buf s.stackSp := by
  have bn : buf.toNat + 1208 = s.stackSp.toNat := by
    have h1 := bg.bNat
    have h2 := bg.room.1
    change buf.toNat = s.stackSp.toNat - (1208 : UInt64).toNat at h1
    have : (1208 : UInt64).toNat = 1208 := rfl
    omega
  have hi := bg.room.2
  have hS : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have e40 : (40 : UInt64).toNat = 40 := rfl
  have e280 : (280 : UInt64).toNat = 280 := rfl
  have m40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have m280 : (buf + 280).toNat = buf.toNat + 280 := u64_add_toNat_noWrap (by omega)
  have eL1 : (vtEntriesTrail dex vaultPfl pda tokAcc mint dexVault tokProg mkts).length = 7 + mkts.length := by
    simp [vtEntriesTrail, vtEntries, trailEntries]
    omega
  have eL2 : (vtViewsTrail dex vaultPfl pda tokAcc mint dexVault tokProg mkts).length = 7 + mkts.length := by
    simp [vtViewsTrail]
    omega
  refine ⟨⟨Nat.le_refl _, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hi, Or.inl ?_, Or.inl ?_, Or.inl ?_,
    by
      simp only [vtLayoutTrail, eL1]
      omega,
    by
      simp only [vtLayoutTrail, eL2]
      omega⟩
  all_goals simp only [vtLayoutTrail, eL1, eL2, m40, m280]
  all_goals omega

private theorem marshal_trail_stage {s : SvmState}
    {percProg dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView}
    {mkts : List AccountView} {op : UInt8} {amount : UInt64} {buf : Ptr}
    (bg : CpiScratchBudget s 1208 buf) (hlen : mkts.length ≤ 8)
    (mems : ∀ a ∈ vtViewsTrail dex vaultPfl pda tokAcc mint dexVault tokProg mkts, inAccMem a 88)
    (hnd : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker)
    (hc : TrailCursors (trailStartOf mkts) mkts s) :
    let L := vtLayoutTrail buf dex vaultPfl pda tokAcc mint dexVault tokProg mkts
    ∃ s2 sM sI sT sX,
      (storeU8 (buf + 1120) 0 op >>= fun _ => storeU64 (buf + 1120) 1 amount) { s with stackSp := buf } = .ok () s2 ∧
      writeMetasList (buf + 40) (vtEntries dex vaultPfl pda tokAcc mint dexVault tokProg) s2 = .ok () sM ∧
      writeInfosList (buf + 280) [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg] sM = .ok () sI ∧
      (if UInt64.ofNat mkts.length > 0 then
          appendTrailReadonlyLoop (trailStartOf mkts) (buf + 40 + 112) (buf + 280 + 392) 0 (UInt64.ofNat mkts.length)
        else pure ()) sI = .ok () sT ∧
      writeInstruction buf percProg.keyPtr (buf + 40) (7 + UInt64.ofNat mkts.length) (buf + 1120) 9 sT = .ok () sX ∧
      CpiScratchFrame buf s.stackSp s sX ∧ CfgKept s sX ∧
      MetasReady sX (buf + 40) L.entries ∧ InfosReady s sX (buf + 280) L.views ∧
      IxHdrReady sX buf percProg.keyPtr (buf + 40) (UInt64.ofNat L.entries.length) (buf + 1120) 9 ∧
      BytesReady sX (buf + 1120) ([op] ++ u64ToLeBytes amount) := by
  intro L
  obtain ⟨_, -, sc0⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 1208) rfl bg.room bg.bufNz bg.bufEq.symm
  have bn : buf.toNat + 1208 = s.stackSp.toNat := by
    have h1 := bg.bNat
    have h2 := bg.room.1
    change buf.toNat = s.stackSp.toNat - (1208 : UInt64).toNat at h1
    have : (1208 : UInt64).toNat = 1208 := rfl
    omega
  have hi := bg.room.2
  have hS : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have e40 : (40 : UInt64).toNat = 40 := rfl
  have e112 : (112 : UInt64).toNat = 112 := rfl
  have e280 : (280 : UInt64).toNat = 280 := rfl
  have e392 : (392 : UInt64).toNat = 392 := rfl
  have e1120 : (1120 : UInt64).toNat = 1120 := rfl
  have b40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have b280 : (buf + 280).toNat = buf.toNat + 280 := u64_add_toNat_noWrap (by omega)
  have b152 : (buf + 40 + 112).toNat = buf.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by omega), b40, e112]
  have b672 : (buf + 280 + 392).toNat = buf.toNat + 672 := by
    rw [u64_add_toNat_noWrap (by omega), b280, e392]
  have b1120 : (buf + 1120).toNat = buf.toNat + 1120 := u64_add_toNat_noWrap (by omega)
  obtain ⟨s2, hOp, sc2, brIx2, -⟩ := bg.op_u64_seq sc0 1120 op amount (by decide)
  have hOpMem : MemOnly { s with stackSp := buf } s2 := by
    obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp hOp
    cases h1
    cases h2
    exact ⟨_, rfl⟩
  obtain ⟨sM, hM⟩ := writeMetasList_ok (vtEntries dex vaultPfl pda tokAcc mint dexVault tokProg) (buf + 40) s2
  have hmSpec := writeMetasList_ok_spec (vtEntries dex vaultPfl pda tokAcc mint dexVault tokProg)
    (buf + 40) s2 sM (by
      simp only [vtEntries, List.length_cons, List.length_nil]
      omega) hM
  have hMrM : MetasReady sM (buf + 40) (vtEntries dex vaultPfl pda tokAcc mint dexVault tokProg) :=
    MetasReady.of_write (by
      simp only [vtEntries, List.length_cons, List.length_nil]
      omega) hM
  obtain ⟨sI, hI⟩ := writeInfosList_ok [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg] (buf + 280) sM
  have hAbvM : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sM.mem x = s.mem x := fun x hx => by
    rw [hmSpec.2.2.2.2.2.2 x (by
      unfold inSpanNat
      simp only [vtEntries, List.length_cons, List.length_nil]
      omega)]
    exact sc2.outside x (Or.inr (by omega))
  have hWin7 : ∀ a ∈ [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (mems a (List.mem_append_left mkts ha))
  have hiSpec := writeInfosList_accMem_spec (s₀ := s) (s := sM) (t := sI)
    (views := [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg]) (p := buf + 280)
    (by
      simp only [List.length_cons, List.length_nil]
      omega) hWin7 hAbvM hI
  have hIrI : InfosReady s sI (buf + 280) [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg] :=
    InfosReady.of_write (by
      simp only [List.length_cons, List.length_nil]
      omega) hWin7 hAbvM hI
  have hMrI : MetasReady sI (buf + 40) (vtEntries dex vaultPfl pda tokAcc mint dexVault tokProg) :=
    hMrM.preserve (W := inSpanNat (buf + 280) (56 * 7)) hiSpec.2.2.2.2.2.2.2 fun x hx => by
      unfold inSpanNat at hx ⊢
      simp only [vtEntries, List.length_cons, List.length_nil] at hx ⊢
      omega
  have brIxI : BytesReady sI (buf + 1120) ([op] ++ u64ToLeBytes amount) := by
    have brM := brIx2.preserve (W := inSpanNat (buf + 40) (16 * 7)) hmSpec.2.2.2.2.2.2 fun x hx => by
      have hlen9 : ([op] ++ u64ToLeBytes amount).length = 9 := by simp [u64ToLeBytes]
      unfold inSpanNat at hx ⊢
      rw [hlen9] at hx
      omega
    exact brM.preserve (W := inSpanNat (buf + 280) (56 * 7)) hiSpec.2.2.2.2.2.2.2 fun x hx => by
      have hlen9 : ([op] ++ u64ToLeBytes amount).length = 9 := by simp [u64ToLeBytes]
      unfold inSpanNat at hx ⊢
      rw [hlen9] at hx
      omega
  have hMemMI : MemOnly s2 sI := (writeMetasList_memOnly _ _ hM).trans (writeInfosList_memOnly _ _ hI)
  have scI : CpiScratchFrame buf s.stackSp s sI := by
    obtain ⟨mI, hEqI⟩ := hMemMI
    have spI : sI.stackSp = buf := by
      rw [hEqI]
      exact sc2.sp
    have hdI : sI.cpiHandler = s.cpiHandler := by
      rw [hEqI]
      exact sc2.handler
    have cpI : sI.callerProgramId = s.callerProgramId := by
      rw [hEqI]
      exact sc2.caller
    have txI : sI.txDataAllocated = s.txDataAllocated := by
      rw [hEqI]
      exact sc2.txAlloc
    have slI : sI.slot = s.slot := by
      rw [hEqI]
      exact sc2.slot
    have trI : sI.cpiTrace = s.cpiTrace := by
      rw [hEqI]
      exact sc2.trace
    have pvI : sI.callerSlotPrivileges = s.callerSlotPrivileges := by
      rw [hEqI]
      exact sc2.privileges
    refine ⟨spI, hdI, cpI, txI, slI, trI, pvI, fun x hx => ?_⟩
    rw [hiSpec.2.2.2.2.2.2.2 x (by
      unfold inSpanNat
      simp only [List.length_cons, List.length_nil]
      rcases hx with hx | hx
      · omega
      · omega),
      hmSpec.2.2.2.2.2.2 x (by
      unfold inSpanNat
      simp only [vtEntries, List.length_cons, List.length_nil]
      rcases hx with hx | hx
      · omega
      · omega)]
    exact sc2.outside x hx
  have cfgI : CfgKept s sI := hMemMI.cfg.trans hOpMem.cfg
  have hTrailStep : ∃ sT,
      (if UInt64.ofNat mkts.length > 0 then
          appendTrailReadonlyLoop (trailStartOf mkts) (buf + 40 + 112) (buf + 280 + 392) 0 (UInt64.ofNat mkts.length)
        else pure ()) sI = .ok () sT ∧
      CpiScratchFrame buf s.stackSp s sT ∧ CfgKept s sT ∧
      MetasReady sT (buf + 40) L.entries ∧ InfosReady s sT (buf + 280) L.views ∧
      BytesReady sT (buf + 1120) ([op] ++ u64ToLeBytes amount) := by
    cases hmk : mkts with
    | nil =>
      have hn0 : ¬ (UInt64.ofNat ([] : List AccountView).length > 0) := by decide
      simp only [hn0, ↓reduceIte]
      have eEnt : L.entries = vtEntries dex vaultPfl pda tokAcc mint dexVault tokProg := by
        simp [L, vtLayoutTrail, vtEntriesTrail, trailEntries, hmk]
      have eVw : L.views = [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg] := by
        simp [L, vtLayoutTrail, vtViewsTrail, hmk]
      refine ⟨sI, rfl, scI, cfgI, ?_, ?_, brIxI⟩
      · rw [eEnt]
        exact hMrI
      · rw [eVw]
        exact hIrI
    | cons m0 rest =>
      have hlenC : (m0 :: rest).length ≤ 8 := hmk ▸ hlen
      have hnPos : UInt64.ofNat (m0 :: rest).length > 0 := UInt64.lt_iff_toNat_lt.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        simp)
      simp only [hnPos, ↓reduceIte]
      have hAbvI : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sI.mem x = s.mem x := fun x hx =>
        scI.agreeAbove x (Nat.le_trans hi hx)
      have hndI : ∀ m ∈ m0 :: rest, sI.readU8 m = ABI.nonDupMarker := fun m hm => by
        have ma := mems m (by simp [vtViewsTrail, hmk, hm])
        unfold SvmState.readU8
        rw [hAbvI m ma.1]
        exact hnd m (hmk ▸ hm)
      have hmC : ∀ m ∈ m0 :: rest, inAccMem m 88 := fun m hm => mems m (by simp [vtViewsTrail, hmk, hm])
      have hcI : TrailCursors (trailStartOf (m0 :: rest)) (m0 :: rest) sI := by
        refine TrailCursors.mem_frame (s := s) (t := sI) (W := fun x => x.toNat < STACK_MEM_HI.toNat)
          (fun x hx => hAbvI x (by
            simp only [stackOrRegion, not_or, Nat.not_lt] at hx
            exact hx.1)) (m0 :: rest) hmC
          (fun m hm x hx hw => by
            have mq := hmC m hm
            have hm1 := mq.1
            have hm2 := mq.2
            have e88 : (88 : UInt64).toNat = 88 := rfl
            have hm88 : (m + 88).toNat = m.toNat + 88 := u64_add_toNat_noWrap (by omega)
            unfold inSpan at hx
            omega) (hmk ▸ hc)
      obtain ⟨sT, hLoop, hMemLoop, hMrTail, hIrTail, hFrLoop⟩ :=
        appendTrailReadonlyLoop_ok s (buf + 40 + 112) (buf + 280 + 392) (m0 :: rest).length hlenC
          (by omega) (by omega) (m0 :: rest) (trailStartOf (m0 :: rest)) 0 sI
          (by simp) (by simp) hmC hndI hcI hAbvI
      have eZeroM : buf + 40 + 112 + (0 : UInt64) * 16 = buf + 40 + 112 := by simp
      have eZeroI : buf + 280 + 392 + (0 : UInt64) * 56 = buf + 280 + 392 := by simp
      rw [eZeroM] at hMrTail hFrLoop
      rw [eZeroI] at hIrTail hFrLoop
      have hMrHead : MetasReady sT (buf + 40) (vtEntries dex vaultPfl pda tokAcc mint dexVault tokProg) :=
        hMrI.preserve (W := fun x => inSpanNat (buf + 40 + 112) (16 * (m0 :: rest).length) x ∨
          inSpanNat (buf + 280 + 392) (56 * (m0 :: rest).length) x)
          (fun x hx => hFrLoop x (fun h1 => hx (Or.inl h1)) (fun h2 => hx (Or.inr h2)))
          fun x (hx : inSpanNat (buf + 40) (16 * 7) x) hw => by
            unfold inSpanNat at hx hw
            rcases hw with hw1 | hw2
            · omega
            · omega
      have hIrHead : InfosReady s sT (buf + 280) [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg] :=
        hIrI.preserve (W := fun x => inSpanNat (buf + 40 + 112) (16 * (m0 :: rest).length) x ∨
          inSpanNat (buf + 280 + 392) (56 * (m0 :: rest).length) x)
          (fun x hx => hFrLoop x (fun h1 => hx (Or.inl h1)) (fun h2 => hx (Or.inr h2)))
          fun x (hx : inSpanNat (buf + 280) (56 * 7) x) hw => by
            unfold inSpanNat at hx hw
            rcases hw with hw1 | hw2
            · omega
            · omega
      have brIxT : BytesReady sT (buf + 1120) ([op] ++ u64ToLeBytes amount) :=
        brIxI.preserve (W := fun x => inSpanNat (buf + 40 + 112) (16 * (m0 :: rest).length) x ∨
          inSpanNat (buf + 280 + 392) (56 * (m0 :: rest).length) x)
          (fun x hx => hFrLoop x (fun h1 => hx (Or.inl h1)) (fun h2 => hx (Or.inr h2)))
          fun x hx hw => by
            have hlen9 : ([op] ++ u64ToLeBytes amount).length = 9 := by simp [u64ToLeBytes]
            unfold inSpanNat at hx hw
            rw [hlen9] at hx
            rcases hw with hw1 | hw2
            · omega
            · omega
      have scT : CpiScratchFrame buf s.stackSp s sT := by
        obtain ⟨mT, rfl⟩ := hMemLoop
        refine ⟨scI.sp, scI.handler, scI.caller, scI.txAlloc, scI.slot, scI.trace, scI.privileges,
          fun x hx => ?_⟩
        rw [hFrLoop x (by
          unfold inSpanNat
          rcases hx with hx | hx
          · omega
          · omega) (by
          unfold inSpanNat
          rcases hx with hx | hx
          · omega
          · omega)]
        exact scI.outside x hx
      have hpMetaEq : buf + 40 + UInt64.ofNat (16 * 7) = buf + 40 + 112 := by
        apply UInt64.toNat_inj.mp
        have h112 : (UInt64.ofNat (16 * 7)).toNat = 112 := by decide
        have hw : (buf + 40).toNat + (UInt64.ofNat (16 * 7)).toNat < 2 ^ 64 := by
          rw [h112]
          omega
        rw [u64_add_toNat_noWrap hw, h112, b40, b152]
      have hpInfoEq : buf + 280 + UInt64.ofNat (56 * 7) = buf + 280 + 392 := by
        apply UInt64.toNat_inj.mp
        have h392 : (UInt64.ofNat (56 * 7)).toNat = 392 := by decide
        have hw : (buf + 280).toNat + (UInt64.ofNat (56 * 7)).toNat < 2 ^ 64 := by
          rw [h392]
          omega
        rw [u64_add_toNat_noWrap hw, h392, b280, b672]
      have hMrComb : MetasReady sT (buf + 40) L.entries := by
        have eLen7 : (vtEntries dex vaultPfl pda tokAcc mint dexVault tokProg).length = 7 := rfl
        have eLen : L.entries.length = 7 + (trailEntries (m0 :: rest)).length := by
          simp [L, vtLayoutTrail, vtEntriesTrail, vtEntries, trailEntries, hmk]
          omega
        refine ⟨by
          rw [eLen]
          simp only [trailEntries, List.length_map, List.length_cons] at *
          omega, ?_⟩
        have hMrH := hMrHead.2
        rw [eLen7] at hMrH
        rw [eLen, decodeCpiMetas_add sT.mem (buf + 40) 7 (trailEntries (m0 :: rest)).length (by omega),
          hpMetaEq, hMrH, hMrTail.2]
        simp [L, vtLayoutTrail, vtEntriesTrail, expectedCpiMetasList_append, hmk]
      have hIrComb : InfosReady s sT (buf + 280) L.views := by
        have eLen7 : [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg].length = 7 := rfl
        have eLen : L.views.length = 7 + (m0 :: rest).length := by
          simp [L, vtLayoutTrail, vtViewsTrail, hmk]
          omega
        refine ⟨by
          rw [eLen]
          simp only [List.length_cons] at *
          omega, ?_⟩
        have hIrH := hIrHead.2
        rw [eLen7] at hIrH
        rw [eLen, decodeCpiInfos_add sT.mem (buf + 280) 7 (m0 :: rest).length (by omega),
          hpInfoEq, hIrH, hIrTail.2]
        have hExp := expectedCpiInfosList_append s (buf + 280)
          [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg] (m0 :: rest) (by
            simp only [List.length_cons, List.length_nil]
            omega)
        rw [eLen7] at hExp
        have h567 : UInt64.ofNat (56 * 7) = 392 := by decide
        rw [h567] at hExp
        have hVw : L.views = [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg] ++ (m0 :: rest) := by
          simp [L, vtLayoutTrail, vtViewsTrail, hmk]
        rw [hVw, hExp]
      exact ⟨sT, hmk ▸ hLoop, scT, hMemLoop.cfg.trans cfgI, hMrComb, hIrComb, brIxT⟩
  obtain ⟨sT, hT, scT, cfgT, mrT, irT, brT⟩ := hTrailStep
  obtain ⟨sX, hX⟩ := writeInstruction_ok buf percProg.keyPtr (buf + 40) (7 + UInt64.ofNat mkts.length)
    (buf + 1120) 9 sT
  have hxSpec := writeInstruction_ok_spec buf percProg.keyPtr (buf + 40) (7 + UInt64.ofNat mkts.length)
    (buf + 1120) 9 sT sX (by omega) hX
  have hMemX : MemOnly sT sX := by
    cases hX
    exact ⟨_, rfl⟩
  have eL1 : L.entries.length = 7 + mkts.length := by
    simp [L, vtLayoutTrail, vtEntriesTrail, vtEntries, trailEntries]
    omega
  have eL2 : L.views.length = 7 + mkts.length := by
    simp [L, vtLayoutTrail, vtViewsTrail]
    omega
  have hNumEq : (7 : UInt64) + UInt64.ofNat mkts.length = UInt64.ofNat L.entries.length := by
    apply UInt64.toNat_inj.mp
    have h7 : (7 : UInt64).toNat = 7 := rfl
    have hm1 : (UInt64.ofNat mkts.length).toNat = mkts.length :=
      UInt64.toNat_ofNat' |>.trans (Nat.mod_eq_of_lt (by omega))
    have hm2 : (UInt64.ofNat L.entries.length).toNat = 7 + mkts.length := by
      rw [eL1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hw : 7 + (UInt64.ofNat mkts.length).toNat < 2 ^ 64 := by
      rw [hm1]
      omega
    rw [u64_add_toNat_noWrap (by omega), h7, hm1, hm2]
  have hdrX : IxHdrReady sX buf percProg.keyPtr (buf + 40) (UInt64.ofNat L.entries.length) (buf + 1120) 9 := by
    rw [← hNumEq]
    exact IxHdrReady.of_write (by omega) hX
  have mrX : MetasReady sX (buf + 40) L.entries :=
    mrT.preserve (W := inSpanNat buf 40) hxSpec.2.2.2.2.2.2.2.2.2 fun x hx => by
      rw [eL1] at hx
      unfold inSpanNat at hx ⊢
      omega
  have irX : InfosReady s sX (buf + 280) L.views :=
    irT.preserve (W := inSpanNat buf 40) hxSpec.2.2.2.2.2.2.2.2.2 fun x hx => by
      rw [eL2] at hx
      unfold inSpanNat at hx ⊢
      omega
  have brX : BytesReady sX (buf + 1120) ([op] ++ u64ToLeBytes amount) :=
    brT.preserve (W := inSpanNat buf 40) hxSpec.2.2.2.2.2.2.2.2.2 fun x hx => by
      have hlen9 : ([op] ++ u64ToLeBytes amount).length = 9 := by simp [u64ToLeBytes]
      unfold inSpanNat at hx ⊢
      rw [hlen9] at hx
      omega
  have scX : CpiScratchFrame buf s.stackSp s sX := by
    obtain ⟨mX, rfl⟩ := hMemX
    refine ⟨scT.sp, scT.handler, scT.caller, scT.txAlloc, scT.slot, scT.trace, scT.privileges, fun x hx => ?_⟩
    rw [hxSpec.2.2.2.2.2.2.2.2.2 x (by
      unfold inSpanNat
      rcases hx with hx | hx
      · omega
      · omega)]
    exact scT.outside x hx
  exact ⟨s2, sM, sI, sT, sX, hOp, hM, hI, hT, hX, scX, hMemX.cfg.trans cfgT, mrX, irX, hdrX, brX⟩

/-- Generalized forward existence of PDA-signed `cpiVaultTransfer7` (`WithdrawCollateral`) for
    `0 ≤ k ≤ 8` trailing read-only market accounts (`7 + k` CPI accounts via `appendTrailReadonlyLoop`),
    with committed-mode economic readback (`destTok`, `dexVault`, `GateWords`). -/
theorem cpiVaultTransfer7_trail_committed_exists {s : SvmState}
    {percProg dex vaultPfl pda destTok mint dexVault tokProg : AccountView}
    {mkts : List AccountView} {accs7 vk : Ptr} {amount : UInt64} {bump : UInt8}
    (table : s.readU64 (accs7 + 0) = dex ∧ s.readU64 (accs7 + 8) = vaultPfl ∧ s.readU64 (accs7 + 16) = pda ∧
      s.readU64 (accs7 + 24) = destTok ∧ s.readU64 (accs7 + 32) = mint ∧ s.readU64 (accs7 + 40) = dexVault ∧
      s.readU64 (accs7 + 48) = tokProg)
    (hlen : mkts.length ≤ 8)
    (room : StackRoom s 1208) (bufNz : (1208 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts, inAccMem a 88)
    (mProg : inAccMem percProg 88)
    (callerSlots : ∀ a ∈ vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts, CallerAccount s a)
    (nodup : ((vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts).map (accKey s)).Nodup)
    (wDex : SplTokenSpecs.accCallerWritable s dex = true)
    (wPfl : SplTokenSpecs.accCallerWritable s vaultPfl = true)
    (wDest : SplTokenSpecs.accCallerWritable s destTok = true)
    (wDexV : SplTokenSpecs.accCallerWritable s dexVault = true)
    (hnd : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker)
    (hc : TrailCursors (trailStartOf mkts) mkts s)
    (vkHi : STACK_MEM_HI.toNat ≤ vk.toNat) (vkNW : vk.toNat + 32 ≤ 2 ^ 64)
    (callerLen : s.callerProgramId.length = 32)
    (pdaEq : pdaDerive (pda3SeedsBytes TAG_PV_AUTH (readPubkey s vk) bump) s.callerProgramId =
      pubkeyToBytes (accKey s pda))
    (offCurve : ConcreteIsOffCurvePda (accKey s pda))
    (noBase : s.cpiBaselineMem = none)
    (link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true)
    (G : VtGeomTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts)
    (C : CoreVaultWithdrawTrailPaymentContract s percProg dex vaultPfl pda destTok mint dexVault tokProg
      mkts amount) :
    ∃ sPost, cpiVaultTransfer7 percProg accs7 IxOp.withdrawCollateral amount vk bump 1
        (trailStartOf mkts) (UInt64.ofNat mkts.length) s = .ok () sPost ∧
      splBalance sPost destTok = splBalance s destTok + amount ∧
      splBalance sPost dexVault = splBalance s dexVault - amount ∧
      (splBalance s destTok).toNat + amount.toNat < 2 ^ 64 ∧
      amount.toNat ≤ (splBalance s dexVault).toNat ∧
      GateWords sPost.readU64 (AccountView.dataPtr vaultPfl) ∧
      MemStackOr s sPost (CpiFoot s (vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts)) ∧
      ∃ u, u.txDataAllocated = s.txDataAllocated ∧
        memReadBytes u.mem ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u).dataPtr 9 =
          [IxOp.withdrawCollateral] ++ u64ToLeBytes amount ∧
        CpiForwardSpec s u sPost (VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call
          percProg ⟨s.stackSp - 1208 + 1120, 9⟩
          (VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).entries
          (VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).views 1208 := by
  unfold CoreVaultWithdrawTrailPaymentContract VLTrail at C
  generalize hbuf : s.stackSp - 1208 = buf at C
  have bg : CpiScratchBudget s 1208 buf := hbuf ▸ CpiScratchBudget.of_room room bufNz
  obtain ⟨hAlloc, -, -⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 1208) rfl room bufNz hbuf
  obtain ⟨s2, sM, sI, sT, sX, hOp, hM, hI, hT, hX, scX, cfgX, metasR, infosR, hdrR, bytesR⟩ :=
    marshal_trail_stage (percProg := percProg) (op := IxOp.withdrawCollateral) (amount := amount)
      bg hlen mems hnd hc
  have bn : buf.toNat + 1208 = s.stackSp.toNat := by
    have h1 := bg.bNat
    have h2 := room.1
    change buf.toNat = s.stackSp.toNat - (1208 : UInt64).toNat at h1
    have : (1208 : UInt64).toNat = 1208 := rfl
    omega
  have hi := room.2
  have hLim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have e40 : (40 : UInt64).toNat = 40 := rfl
  have e280 : (280 : UInt64).toNat = 280 := rfl
  have e1136 : (1136 : UInt64).toNat = 1136 := rfl
  have b40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have b280 : (buf + 280).toNat = buf.toNat + 280 := u64_add_toNat_noWrap (by omega)
  have sb : (buf + 1136).toNat = buf.toNat + 1136 := u64_add_toNat_noWrap (by omega)
  obtain ⟨sS, hS, cfgS, trS, prS, spS, hdS, cpS, txS, slS, pb, fr⟩ :=
    seeds_run (buf + 1136) vk bump sX (by omega)
  have scS : CpiScratchFrame buf s.stackSp s sS := by
    refine ⟨spS.trans scX.sp, hdS.trans scX.handler, cpS.trans scX.caller, txS.trans scX.txAlloc,
      slS.trans scX.slot, trS.trans scX.trace, prS.trans scX.privileges, fun x hx => ?_⟩
    rw [fr x (by
      unfold inSpanNat
      have : (72 : UInt64).toNat = 72 := rfl
      omega)]
    exact scX.outside x hx
  have above : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → sS.mem x = s.mem x := scS.agreeAbove
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have b1104 : (buf + 1104).toNat = buf.toNat + 1104 := u64_add_toNat_noWrap (by
    have : (1104 : UInt64).toNat = 1104 := rfl
    omega)
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := pb
  have mPda := mems pda (by simp [vtViewsTrail])
  have signed : cpiSignedBySeeds sS.mem sS.callerProgramId (AccountView.keyPtr pda) (buf + 1136 + 56) 1 = true := by
    have h := ConstructiveAuto.pda3_signedBySeeds_ok s sS sS vk pda TAG_PV_AUTH bump (buf + 1104) callerLen
      scS.caller (by omega) (by omega) vkHi vkNW (Nat.le_trans (by decide) mPda.1)
      (by have := mPda.2
          omega) (fun _ _ => rfl) (fun x hx => above x (by omega))
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t0)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t1)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t2)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t3)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t4)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t5)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t6)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t7)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t8)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t9) pdaEq offCurve
    simpa only [u64_add_assoc, UInt64.reduceAdd] using h
  have gnz : buf + 1136 + 56 ≠ 0 := fun e => by
    have h := congrArg UInt64.toNat e
    have h56 : (56 : UInt64).toNat = 56 := rfl
    rw [u64_add_toNat_noWrap (by omega), sb] at h
    simp only [UInt64.toNat_zero] at h
    omega
  have eL1 : (vtEntriesTrail dex vaultPfl pda destTok mint dexVault tokProg mkts).length = 7 + mkts.length := by
    simp [vtEntriesTrail, vtEntries, trailEntries]
    omega
  have eL2 : (vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts).length = 7 + mkts.length := by
    simp [vtViewsTrail]
    omega
  have fr' : ∀ x, ¬ inSpanNat (buf + 1136) 72 x → sS.mem x = sX.mem x := fr
  have metasS : MetasReady sS (buf + 40)
      (vtEntriesTrail dex vaultPfl pda destTok mint dexVault tokProg mkts) :=
    metasR.preserve (W := inSpanNat (buf + 1136) 72) fr' fun x
        (hx : inSpanNat (buf + 40) (16 * (vtEntriesTrail _ _ _ _ _ _ _ mkts).length) x) => by
      rw [eL1] at hx
      unfold inSpanNat at hx ⊢
      omega
  have infosS : InfosReady s sS (buf + 280)
      (vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts) :=
    infosR.preserve (W := inSpanNat (buf + 1136) 72) fr' fun x
        (hx : inSpanNat (buf + 280) (56 * (vtViewsTrail _ _ _ _ _ _ _ mkts).length) x) => by
      rw [eL2] at hx
      unfold inSpanNat at hx ⊢
      omega
  have hdrS := hdrR.preserve (W := inSpanNat (buf + 1136) 72) fr' fun x hx => by
    unfold inSpanNat at hx ⊢
    svm_frame_arith
  have hlen9 : ([IxOp.withdrawCollateral] ++ u64ToLeBytes amount).length = 9 := by simp [u64ToLeBytes]
  have bytesS := bytesR.preserve (W := inSpanNat (buf + 1136) 72) fr' fun x hx => by
    unfold inSpanNat at hx ⊢
    rw [hlen9] at hx
    svm_frame_arith
  have fit := vt_fits_trail bg dex vaultPfl pda destTok mint dexVault tokProg mkts hlen
  have wireS : CpiInvokeSpec s sS
      (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).call percProg
      ⟨buf + 1120, 9⟩
      (vtEntriesTrail dex vaultPfl pda destTok mint dexVault tokProg mkts)
      (vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts) :=
    CpiInvokeSpec.of_slices scS metasS infosS hdrS
  have entWin : ∀ e ∈ (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).entries,
      AccWindow e.1 := by
    intro e he
    simp only [vtLayoutTrail, vtEntriesTrail, vtEntries, trailEntries, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map] at he
    rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨m, hm, rfl⟩
    · exact AccWindow.of_inAccMem88 (mems _ (by simp [vtViewsTrail]))
    · exact AccWindow.of_inAccMem88 (mems _ (by simp [vtViewsTrail]))
    · exact AccWindow.of_inAccMem88 (mems _ (by simp [vtViewsTrail]))
    · exact AccWindow.of_inAccMem88 (mems _ (by simp [vtViewsTrail]))
    · exact AccWindow.of_inAccMem88 (mems _ (by simp [vtViewsTrail]))
    · exact AccWindow.of_inAccMem88 (mems _ (by simp [vtViewsTrail]))
    · exact AccWindow.of_inAccMem88 (mems _ (by simp [vtViewsTrail]))
    · exact AccWindow.of_inAccMem88 (mems _ (by simp [vtViewsTrail, hm]))
  have priv : ∀ e ∈ (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).entries,
      ∃ v ∈ (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).views,
      accKey s v = accKey s e.1 ∧
      (e.2.1 ≠ 0 → SplTokenSpecs.accCallerWritable s v = true) ∧
      (e.2.2 ≠ 0 → SplTokenSpecs.accCallerSigner s v = true ∨
        cpiSignedBySeeds sS.mem sS.callerProgramId v.keyPtr
          (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).groups
          (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).count = true) := by
    intro e he
    simp only [vtLayoutTrail, vtEntriesTrail, vtEntries, trailEntries, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map] at he
    rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨m, hm, rfl⟩
    · exact ⟨dex, by simp [vtLayoutTrail, vtViewsTrail], rfl, fun _ => wDex, fun h => absurd rfl h⟩
    · exact ⟨vaultPfl, by simp [vtLayoutTrail, vtViewsTrail], rfl, fun _ => wPfl, fun h => absurd rfl h⟩
    · exact ⟨pda, by simp [vtLayoutTrail, vtViewsTrail], rfl, fun h => absurd rfl h, fun _ => Or.inr signed⟩
    · exact ⟨destTok, by simp [vtLayoutTrail, vtViewsTrail], rfl, fun _ => wDest, fun h => absurd rfl h⟩
    · exact ⟨mint, by simp [vtLayoutTrail, vtViewsTrail], rfl, fun h => absurd rfl h, fun h => absurd rfl h⟩
    · exact ⟨dexVault, by simp [vtLayoutTrail, vtViewsTrail], rfl, fun _ => wDexV, fun h => absurd rfl h⟩
    · exact ⟨tokProg, by simp [vtLayoutTrail, vtViewsTrail], rfl, fun h => absurd rfl h, fun h => absurd rfl h⟩
    · exact ⟨m, by simp [vtLayoutTrail, vtViewsTrail, hm], rfl, fun h => absurd rfl h, fun h => absurd rfl h⟩
  obtain ⟨t, hSys, spec⟩ := CpiMarshalForward.of_slices_forward (err := id) (reserve := 1208) (program := percProg)
    (ix := ⟨buf + 1120, 9⟩) fit scS metasS infosS hdrS
    (by omega) bg.nz0 (fun _ => bg.off_ne_zero (k := 40) (by decide))
    (fun _ => bg.off_ne_zero (k := 280) (by decide))
    (by decide : (1 : UInt64) ≤ MAX_CPI_SIGNERS) (fun _ => gnz) entWin
    (fun a ha => AccWindow.of_inAccMem88 (mems a ha)) nodup priv
    (fun h => by
      rw [(cfgS.1.trans cfgX.1).trans noBase] at h
      cases h)
    (fun hPriv => by
      obtain ⟨prop, c1, c2, c3, c4, c5, -⟩ := C sS scS.txAlloc wireS (wireS.bytes_of_ready_len bytesS hlen9) hPriv
      exact ⟨prop, c1, c2, c3, c4, c5⟩)
    callerSlots
  obtain ⟨prop, -, c2, -, -, -, c6, c7, c6b, c7b, c8⟩ :=
    C sS scS.txAlloc wireS (wireS.bytes_of_ready_len bytesS hlen9) spec.ok.privileges
  have hprop : proposal (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).call sS = prop :=
    spec.handler_prop c2
  have windows : ∀ v ∈ vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts, AccWindow v := fun v hv =>
    AccWindow.of_inAccMem88 (mems v hv)
  have com : cpiModeOf sS
      ((vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv sS) = .committed := by
    unfold cpiModeOf
    have kb : memReadBytes sS.mem
        ((vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv sS).progKeyPtr 32 =
        pubkeyToBytes (accKey s percProg) := by
      rw [wireS.programPtr]
      refine (memReadBytes_32_eq_pubkeyToBytes ..).trans (congrArg pubkeyToBytes ?_)
      have a8 : percProg.keyPtr.toNat = percProg.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by
        have := mProg.2
        omega)
      exact readPubkey_eq_of_memEqRange (by
        have := mProg.2
        omega) fun x hx =>
        above x (by
          have := mProg.1
          have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          have h1 := hx.1
          omega)
    rw [cfgS.2.2.trans cfgX.2.2, kb, link]
    rfl
  have rdU : ∀ x, inAccMem x 8 → memReadU64 sS.mem x = s.readU64 x := fun x hx => by
    rw [memReadU64_eq_readU64 sS]
    have hx2 := hx.2
    refine readU64_eq_of_memEqRange (by omega) fun y hy => wireS.above y ?_
    unfold inSpan at hy
    have := hx.1
    omega
  have inAcc : ∀ (b : AccountView) (off : UInt64), b ∈ [destTok, dexVault] →
      off.toNat + 8 ≤ (s.readU64 (b + ABI.accDataLenOffset)).toNat → inAccMem (b.dataPtr + off) 8 :=
    fun b off hb fit => by
      have mb := mems b (by
        rcases List.mem_cons.mp hb with rfl | hb
        · simp [vtViewsTrail]
        · rw [List.mem_singleton.mp hb]
          simp [vtViewsTrail])
      have hsp := G.span b (by
        rcases List.mem_cons.mp hb with rfl | hb
        · simp [vtViewsTrail]
        · rw [List.mem_singleton.mp hb]
          simp [vtViewsTrail])
      have ge := inAccMem_dataPtr_ge mb
      have := u64_add_toNat_noWrap (a := b.dataPtr) (b := off) (by omega)
      exact ⟨by omega, by omega⟩
  have cv : ∀ (b : AccountView) (off : UInt64) (i : Nat) (w sg : UInt8),
      b ∈ [vaultPfl, destTok, dexVault] →
      ((expectedCpiMetasList
        (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).entries)[i]? =
        some (expectedCpiMeta b w sg)) → w ≠ 0 →
      off.toNat + 8 ≤ (s.readU64 (b + ABI.accDataLenOffset)).toNat →
      t.readU64 (b.dataPtr + off) = memReadU64 prop (b.dataPtr + off) := fun b off i w sg hb idx wnz fit => by
    have memV : b ∈ vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts := by
      rcases List.mem_cons.mp hb with rfl | hb
      · simp [vtViewsTrail]
      · rcases List.mem_cons.mp hb with rfl | hb
        · simp [vtViewsTrail]
        · rw [List.mem_singleton.mp hb]
          simp [vtViewsTrail]
    obtain ⟨q, found⟩ := resolve_mem (vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts)
      (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).call.infosPtr nodup (a := b) memV
    have lm : s.readU64 (b + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := G.lenMax b hb
    rw [← hprop]
    exact committed_view_u64 spec hi (windows b memV) windows idx found wnz com (G.span b memV) lm fit
  have hIdx1 : (expectedCpiMetasList
      (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).entries)[1]? =
      some (expectedCpiMeta vaultPfl 1 0) := by
    simp [vtLayoutTrail, vtEntriesTrail, vtEntries, expectedCpiMetasList]
  have hIdx3 : (expectedCpiMetasList
      (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).entries)[3]? =
      some (expectedCpiMeta destTok 1 0) := by
    simp [vtLayoutTrail, vtEntriesTrail, vtEntries, expectedCpiMetasList]
  have hIdx5 : (expectedCpiMetasList
      (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).entries)[5]? =
      some (expectedCpiMeta dexVault 1 0) := by
    simp [vtLayoutTrail, vtEntriesTrail, vtEntries, expectedCpiMetasList]
  have gF : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
      t.readU64 (AccountView.dataPtr vaultPfl + off) = memReadU64 prop (AccountView.dataPtr vaultPfl + off) :=
    fun off fit => cv vaultPfl off 1 1 0 (by simp) hIdx1 (by decide) (Nat.le_trans fit G.pFit)
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cpiVaultTransfer7
    have hmax : MAX_LEGS.toNat = 8 := rfl
    have hle : decide (UInt64.ofNat mkts.length ≤ MAX_LEGS) = true := by
      refine decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_)
      have hm1 : (UInt64.ofNat mkts.length).toNat = mkts.length :=
        UInt64.toNat_ofNat' |>.trans (Nat.mod_eq_of_lt (by omega))
      rw [hm1, hmax]
      exact hlen
    have hreq : ∀ (f : Unit → SolanaM Unit) (e : UInt64) (w : SvmState),
        (SolanaM.require (UInt64.ofNat mkts.length ≤ MAX_LEGS) e >>= f) w = f () w := fun f e w => by
      simp only [Bind.bind, SolanaM.bind, SolanaM.require, hle, ↓reduceIte]
      rfl
    have hb0 : loadU64 accs7 0 s = .ok dex s := by
      change SvmStep.ok (s.readU64 (accs7 + 0)) s = SvmStep.ok dex s
      rw [table.1]
    have hb1 : loadU64 accs7 8 s = .ok vaultPfl s := by
      change SvmStep.ok (s.readU64 (accs7 + 8)) s = SvmStep.ok vaultPfl s
      rw [table.2.1]
    have hb2 : loadU64 accs7 16 s = .ok pda s := by
      change SvmStep.ok (s.readU64 (accs7 + 16)) s = SvmStep.ok pda s
      rw [table.2.2.1]
    have hb3 : loadU64 accs7 24 s = .ok destTok s := by
      change SvmStep.ok (s.readU64 (accs7 + 24)) s = SvmStep.ok destTok s
      rw [table.2.2.2.1]
    have hb4 : loadU64 accs7 32 s = .ok mint s := by
      change SvmStep.ok (s.readU64 (accs7 + 32)) s = SvmStep.ok mint s
      rw [table.2.2.2.2.1]
    have hb5 : loadU64 accs7 40 s = .ok dexVault s := by
      change SvmStep.ok (s.readU64 (accs7 + 40)) s = SvmStep.ok dexVault s
      rw [table.2.2.2.2.2.1]
    have hb6 : loadU64 accs7 48 s = .ok tokProg s := by
      change SvmStep.ok (s.readU64 (accs7 + 48)) s = SvmStep.ok tokProg s
      rw [table.2.2.2.2.2.2]
    rw [hreq, bind_ok hb0, bind_ok hb1, bind_ok hb2, bind_ok hb3, bind_ok hb4, bind_ok hb5, bind_ok hb6]
    refine (bind_ok_iff ..).mpr ⟨buf, _, hAlloc, ?_⟩
    refine op_run hOp ?_
    refine metas7_run hM ?_
    refine infos7_run hI ?_
    have eLenM : (UInt64.ofNat (vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts).length) =
        7 + UInt64.ofNat mkts.length := by
      apply UInt64.toNat_inj.mp
      have h7 : (7 : UInt64).toNat = 7 := rfl
      have eVw : (vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts).length = 7 + mkts.length := by
        simp [vtViewsTrail]
        omega
      have hm1 : (UInt64.ofNat mkts.length).toNat = mkts.length :=
        UInt64.toNat_ofNat' |>.trans (Nat.mod_eq_of_lt (by omega))
      have hm2 : (UInt64.ofNat (7 + mkts.length)).toNat = 7 + mkts.length :=
        UInt64.toNat_ofNat' |>.trans (Nat.mod_eq_of_lt (by omega))
      have hw : (7 : UInt64).toNat + (UInt64.ofNat mkts.length).toNat < 2 ^ 64 := by
        rw [h7, hm1]
        omega
      rw [eVw, hm2, u64_add_toNat_noWrap hw, h7, hm1]
    have eCallInv : (7 + UInt64.ofNat mkts.length) =
        (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).call.infosLen := eLenM.symm
    have hSys' : (do
        let rc ← sysInvokeSignedC buf (buf + 280) (7 + UInt64.ofNat mkts.length) (buf + 1136 + 56) 1
        SolanaM.require (rc == 0) rc) sS = .ok () t := by
      change (do
          let rc ← sysInvokeSignedC buf (buf + 280)
            (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).call.infosLen
            (buf + 1136 + 56) 1
          SolanaM.require (rc == 0) rc) sS = .ok () t at hSys
      rw [← eCallInv] at hSys
      exact hSys
    have afterTrail : (do
        let nAccs := 7 + UInt64.ofNat mkts.length
        writeInstruction buf percProg.keyPtr (buf + 40) nAccs (buf + 1120) 9
        let rc ← if (1 : UInt8) != 0 then do
            let signersArr ← writePvPdaSeeds (buf + 1136) vk bump
            sysInvokeSignedC buf (buf + 280) nAccs signersArr 1
          else
            sysInvokeSignedC buf (buf + 280) nAccs 0 0
        SolanaM.require (rc == 0) rc) sT = .ok () t := by
      have h1nz : ((1 : UInt8) != 0) = true := rfl
      rw [bind_ok hX]
      simp only [h1nz, ↓reduceIte]
      rw [bind_ok hS]
      exact hSys'
    cases hmk : mkts with
    | nil =>
      have hn0 : ¬ (UInt64.ofNat ([] : List AccountView).length > 0) := by decide
      have hsT : sT = sI := by
        simp only [hmk, hn0, ↓reduceIte, pure] at hT
        cases hT
        rfl
      simp only [hmk, hsT] at afterTrail
      simp only [hn0, ↓reduceIte]
      exact afterTrail
    | cons m0 rest =>
      have hlenC : (m0 :: rest).length ≤ 8 := hmk ▸ hlen
      have hnPos : UInt64.ofNat (m0 :: rest).length > 0 := UInt64.lt_iff_toNat_lt.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        simp)
      simp only [hmk, hnPos, ↓reduceIte] at hT
      simp only [hmk] at afterTrail
      simp only [hnPos, ↓reduceIte]
      rw [bind_ok hT]
      exact afterTrail
  · unfold splBalance
    rw [cv destTok _ 3 1 0 (by simp) hIdx3 (by decide) G.dFit, c6, rdU _ (inAcc destTok _ (by simp) G.dFit)]
  · unfold splBalance
    rw [cv dexVault _ 5 1 0 (by simp) hIdx5 (by decide) G.vFit, c7, rdU _ (inAcc dexVault _ (by simp) G.vFit)]
  · unfold splBalance
    rw [← rdU _ (inAcc destTok _ (by simp) G.dFit)]
    exact c6b
  · unfold splBalance
    rw [← rdU _ (inAcc dexVault _ (by simp) G.vFit)]
    exact c7b
  · have r1 := gF PflOff.totalIm (by decide)
    have r2 := gF PflOff.capital (by decide)
    have r3 := gF PflOff.totalLockedMm (by decide)
    unfold GateWords at c8 ⊢
    simp only [r1, r2, r3]
    exact c8
  · intro x hx
    simp only [stackOrRegion, not_or, Nat.not_lt] at hx
    obtain ⟨xHi, nf⟩ := hx
    refine preserve_span spec.wire spec.frame hi xHi mems fun a ha => ⟨G.span a ha, ?_⟩
    by_cases h1 : a.toNat ≤ x.toNat
    · exact Or.inr (Nat.le_of_not_lt fun h2 => nf ⟨a, ha, h1, h2⟩)
    · exact Or.inl (by omega)
  · refine ⟨sS, scS.txAlloc, ?_, ?_⟩
    · simpa only [VLTrail, hbuf] using wireS.bytes_of_ready_len bytesS hlen9
    · simpa only [VLTrail, hbuf] using spec

/-! ### 5. Full `PercolatorVault.handleWithdrawVault`: Delayed Queue + `0 ≤ k ≤ 8` Open LP Legs -/

/-- Live pro-rata payout word before queue capping: `0` when `cap = 0`, else `floor (burn * cap / totalShares)`. -/
def livePayoutOf (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) : UInt64 :=
  if capOf a s == 0 then 0
  else UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat
    (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat)

theorem livePayoutOf_eq_payoutOf (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) :
    livePayoutOf a ix s = payoutOf a ix s := by
  unfold livePayoutOf payoutOf
  by_cases h0 : (capOf a s == 0) = true
  · simp only [h0, ↓reduceIte]
    have hc0 : capOf a s = 0 := beq_iff_eq.mp h0
    have e0 : (0 : UInt64).toNat = 0 := rfl
    simp only [hc0, e0, floorMulDiv, Nat.mul_zero, Nat.zero_div]
    rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]

/-- Queue-capped payout word: `live` when `withdrawDelaySlots == 0`, else
    `min (live, floor (burn * exitCapPayout / pendingWithdrawShares))`. -/
def expectedPayoutOf (a : Accs) (ix : LeanSVM.ByteSlice) (live : UInt64) (s : SvmState) : UInt64 :=
  if s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) == 0 then live
  else
    let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
      (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
      (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat)
    if live ≤ capLim then live else capLim

/-- Expected payout of `PercolatorVault.handleWithdrawVault` combining live pro-rata NAV and request-time cap. -/
def payoutOfFull (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) : UInt64 :=
  expectedPayoutOf a ix (livePayoutOf a ix s) s

theorem payoutOfFull_flat_eq (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState)
    (hdel : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) = 0) :
    payoutOfFull a ix s = payoutOf a ix s := by
  unfold payoutOfFull expectedPayoutOf
  simp only [hdel, beq_self_eq_true, ↓reduceIte, livePayoutOf_eq_payoutOf]

theorem payoutOfFull_delayed_eq (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState)
    (hdel : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0) :
    payoutOfFull a ix s =
      let live := payoutOf a ix s
      let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
        (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
        (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat)
      if live ≤ capLim then live else capLim := by
  have hne : (s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro h0
    rw [h0] at hdel
    exact absurd hdel (by decide)
  unfold payoutOfFull expectedPayoutOf
  simp only [hne, Bool.false_eq_true, ↓reduceIte, livePayoutOf_eq_payoutOf]

theorem payoutOfFull_delayed_full_drain (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState)
    (hdel : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (hpend : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (hfull : s.readU64 (ix.ptr + 1) = s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)) :
    payoutOfFull a ix s =
      let live := payoutOf a ix s
      let exitCap := s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)
      if live ≤ exitCap then live else exitCap := by
  rw [payoutOfFull_delayed_eq a ix s hdel, hfull]
  have hpPos : 0 < (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat :=
    UInt64.lt_iff_toNat_lt.mp hpend
  have hdiv : floorMulDiv (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat
      (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
      (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat =
      (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat := by
    unfold floorMulDiv
    exact Nat.mul_div_cancel_left _ hpPos
  have hcap : UInt64.ofNat (floorMulDiv
      (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat
      (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
      (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat) =
      s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) := by
    apply UInt64.toNat_inj.mp
    rw [hdiv, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
  rw [hcap]

/-- Queued-withdrawal maturity hypotheses when `withdrawDelaySlots > 0` (vacuously satisfied when `delay = 0`). -/
structure QueueHyp (a : Accs) (ix : LeanSVM.ByteSlice) (curSlot : UInt64) (s : SvmState) : Prop where
  pendPos : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0 →
    s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0
  burnLe : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0 →
    s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
  matured : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0 →
    s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ curSlot

theorem QueueHyp.stk {a : Accs} {ix : LeanSVM.ByteSlice} {cs : UInt64} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun _ => False)) (h : QueueHyp a ix cs s) : QueueHyp a ix cs t := by
  have rd : ∀ {p : Ptr}, inAccMem p 8 → t.readU64 p = s.readU64 p :=
    fun m => CpiBufAuto.readU64_outside_writes f m (fun _ _ hx => hx)
  have e1 := rd (inAccMem_sub lay.mV (off := PvOff.withdrawDelaySlots) (w := 8) (by decide))
  have e2 := rd (inAccMem_sub lay.mR (off := PvRecOff.pendingWithdrawShares) (w := 8) (by decide))
  have e3 := rd (inAccMem_sub lay.mI (off := 1) (w := 8) (by decide))
  have e4 := rd (inAccMem_sub lay.mR (off := PvRecOff.withdrawUnlockSlot) (w := 8) (by decide))
  refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
  all_goals simp only [e1, e2, e3, e4] at *
  · exact h.pendPos hd
  · exact h.burnLe hd
  · exact h.matured hd

theorem QueueHyp.heap {a : Accs} {ix : LeanSVM.ByteSlice} {cs : UInt64} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun x => inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x))
    (h : QueueHyp a ix cs s) : QueueHyp a ix cs t := by
  obtain ⟨mI, mV, mR, mHr, mHo, mP, -, -, d1, dRP, dOP, dVR, dVO, dVP, dIV, -⟩ := lay
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := vnums
  have oUnl : PvRecOff.withdrawUnlockSlot.toNat = 96 := by decide
  have rd : ∀ {p : Ptr}, inAccMem p 8 →
      CpiBufAuto.Avoids p 8 (fun x => inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
      t.readU64 p = s.readU64 p := fun m av => CpiBufAuto.readU64_outside_writes f m av
  have eD : (AccountView.dataPtr a.receipt).toNat = a.receipt.toNat + 88 := by
    have ad := mHr.add_toNat (off := ABI.accDataOffset) (by decide)
    exact ad
  have e1 := rd (inAccMem_sub mV (off := PvOff.withdrawDelaySlots) (w := 8) (by decide)) (by avo)
  have e2 := rd (inAccMem_sub mR (off := PvRecOff.pendingWithdrawShares) (w := 8) (by decide)) (by avo)
  have e3 := rd (inAccMem_sub mI (off := 1) (w := 8) (by decide)) (by avo)
  have e4 := rd (inAccMem_sub mR (off := PvRecOff.withdrawUnlockSlot) (w := 8) (by decide)) (fun x hx hw => by
    have aR := mR.add_toNat (off := PvRecOff.withdrawUnlockSlot) (by decide)
    have aV := mV.add_toNat (off := PvOff.totalPendingShares) (by decide)
    have e8 : (8 : UInt64).toNat = 8 := rfl
    have e240 : (240 : UInt64).toNat = 240 := rfl
    have e88 : ABI.accDataOffset.toNat = 88 := rfl
    unfold spansDisjoint at dVR
    unfold inSpan at hx hw
    omega)
  refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
  all_goals simp only [e1, e2, e3, e4] at *
  · exact h.pendPos hd
  · exact h.burnLe hd
  · exact h.matured hd

private theorem pvq_pos_full {rData delay burnSh livePayout curSlot : UInt64} {s : SvmState}
    (hd : delay > 0)
    (hp : s.readU64 (rData + PvRecOff.pendingWithdrawShares) > 0)
    (hb : burnSh ≤ s.readU64 (rData + PvRecOff.pendingWithdrawShares))
    (hm : s.readU64 (rData + PvRecOff.withdrawUnlockSlot) ≤ curSlot)
    (room : StackRoom s 8) :
    ∃ t capLim, pvQueuedPayout rData delay burnSh livePayout curSlot s =
        .ok (if livePayout ≤ capLim then livePayout else capLim) t ∧
      capLim = UInt64.ofNat (floorMulDiv burnSh.toNat (s.readU64 (rData + PvRecOff.exitCapPayout)).toNat
        (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat) ∧
      LocalStackRun 8 s t := by
  let pend := s.readU64 (rData + PvRecOff.pendingWithdrawShares)
  let exitCap := s.readU64 (rData + PvRecOff.exitCapPayout)
  have hpNz : pend ≠ 0 := by
    intro h0
    have hp' : pend > 0 := hp
    rw [h0] at hp'
    exact absurd hp' (by decide)
  have hleNat : burnSh.toNat ≤ pend.toNat := UInt64.le_iff_toNat_le.mp hb
  have bnd : floorMulDiv burnSh.toNat exitCap.toNat pend.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ hleNat) exitCap.toNat_lt
  obtain ⟨capLim, t, hmul, hval, ls⟩ := mulDiv64_local (a := burnSh) (b := exitCap) (d := pend)
    hpNz bnd room
  have hcapEq : capLim = UInt64.ofNat (floorMulDiv burnSh.toNat exitCap.toNat pend.toNat) :=
    UInt64.toNat_inj.mp (by rw [hval, UInt64.toNat_ofNat', Nat.mod_eq_of_lt bnd])
  unfold pvQueuedPayout pvExitCapLimit
  simp only [hd, ↓reduceIte]
  have l1 : loadU64 rData PvRecOff.pendingWithdrawShares s = .ok pend s := rfl
  have l2 : loadU64 rData PvRecOff.withdrawUnlockSlot s = .ok (s.readU64 (rData + PvRecOff.withdrawUnlockSlot)) s := rfl
  have r1 : SolanaM.require (pend > 0) VErr.withdrawNotRequested s = .ok () s :=
    require_succeeds _ _ s (by simpa using hp)
  have r2 : SolanaM.require (burnSh <= pend) VErr.withdrawExceedsRequest s = .ok () s :=
    require_succeeds _ _ s (by simpa using hb)
  have r3 : SolanaM.require (curSlot >= s.readU64 (rData + PvRecOff.withdrawUnlockSlot))
      VErr.withdrawTimerActive s = .ok () s := by
    apply require_succeeds
    exact decide_eq_true (UInt64.le_iff_toNat_le.mpr (UInt64.le_iff_toNat_le.mp hm))
  have l3 : loadU64 rData PvRecOff.exitCapPayout s = .ok exitCap s := rfl
  refine ⟨t, capLim, ?_, hcapEq, ls⟩
  rw [bind_ok l1, bind_ok l2, bind_ok r1, bind_ok r2, bind_ok r3, bind_ok l3, bind_ok hmul]
  rfl

private theorem pvQueuedPayout_full {a : Accs} {ix : LeanSVM.ByteSlice} {live curSlot : UInt64}
    {s0 w : SvmState} (lay : Lay a ix) (hF : MemStackOr s0 w (fun _ => False))
    (qh : QueueHyp a ix curSlot s0) (room : StackRoom w 8) :
    ∃ t, pvQueuedPayout (AccountView.dataPtr a.receipt)
        (w.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots))
        (s0.readU64 (ix.ptr + 1)) live curSlot w =
        .ok (expectedPayoutOf a ix live s0) t ∧
      LocalStackRun 8 w t := by
  have rd : ∀ {p : Ptr}, inAccMem p 8 → w.readU64 p = s0.readU64 p :=
    fun m => CpiBufAuto.readU64_outside_writes hF m (fun _ _ hx => hx)
  have eDel := rd (inAccMem_sub lay.mV (off := PvOff.withdrawDelaySlots) (w := 8) (by decide))
  have ePend := rd (inAccMem_sub lay.mR (off := PvRecOff.pendingWithdrawShares) (w := 8) (by decide))
  have eUnl := rd (inAccMem_sub lay.mR (off := PvRecOff.withdrawUnlockSlot) (w := 8) (by decide))
  have eCap := rd (inAccMem_sub lay.mR (off := PvRecOff.exitCapPayout) (w := 8) (by decide))
  unfold expectedPayoutOf
  rw [eDel]
  by_cases hd0 : (s0.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) == 0) = true
  · have hdz : s0.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) = 0 := beq_iff_eq.mp hd0
    simp only [hd0, ↓reduceIte]
    simp only [hdz, pvq_zero]
    exact ⟨w, rfl, LocalStackRun.refl w 8⟩
  · have hne : s0.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) ≠ 0 :=
      fun e => by simp [e] at hd0
    have hdPos : s0.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0 := by
      refine UInt64.lt_iff_toNat_lt.mpr ?_
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have hneN : (s0.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots)).toNat ≠ 0 := by
        intro hz
        apply hne
        exact UInt64.toNat_inj.mp hz
      omega
    have hpW : w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0 := by
      rw [ePend]
      exact qh.pendPos hdPos
    have hbW : s0.readU64 (ix.ptr + 1) ≤
        w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) := by
      rw [ePend]
      exact qh.burnLe hdPos
    have hmW : w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ curSlot := by
      rw [eUnl]
      exact qh.matured hdPos
    obtain ⟨t, capLim, hrun, hlim, ls⟩ := pvq_pos_full hdPos hpW hbW hmW room
    rw [eCap, ePend] at hlim
    simp only [hd0, Bool.false_eq_true, ↓reduceIte]
    rw [← hlim]
    exact ⟨t, hrun, ls⟩

/-- Full receipt + queue post-state for `pvApplyWithdrawReceipt` and `handleWithdrawVault`: extends
    `RecFactsV` with queue-clearing (when emptied or drained) and exact partial-queue updates. -/
def RecQueueFacts (a : Accs) (burn curSh : UInt64) (w u : SvmState) : Prop :=
  RecFactsV a burn curSh w u ∧
  (curSh - burn = 0 →
    u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
    u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
    u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
    u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) ∧
  (curSh - burn ≠ 0 →
    let oldPend := w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
    let oldCap := w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)
    (oldPend > 0 → burn ≥ oldPend →
      u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
      u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
      u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
      u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) ∧
    (oldPend > 0 → burn < oldPend →
      u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = oldPend - burn ∧
      u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) =
        oldCap - UInt64.ofNat (floorMulDiv burn.toNat oldCap.toNat oldPend.toNat)))

theorem RecQueueFacts.frame {a : Accs} {burn curSh : UInt64} {s u v : SvmState} {F : Ptr → Prop}
    (rqf : RecQueueFacts a burn curSh s u) (f : MemStackOr u v F)
    (mR : inAccMem (AccountView.dataPtr a.receipt) 152) (mHr : inAccMem a.receipt 88) (mHo : inAccMem a.owner 88)
    (avR : CpiBufAuto.Avoids a.receipt 240 F) (avO : CpiBufAuto.Avoids a.owner 88 F) :
    RecQueueFacts a burn curSh s v := by
  have rf := RecFactsV.frame rqf.1 f mR mHr mHo avR avO
  have rd : ∀ {off : Ptr}, off.toNat + 8 ≤ 152 →
      v.readU64 (AccountView.dataPtr a.receipt + off) = u.readU64 (AccountView.dataPtr a.receipt + off) :=
    fun {off} ho => CpiBufAuto.readU64_outside_writes f (inAccMem_sub mR (off := off) (w := 8) ho)
      (av_data mHr mR avR ho)
  have eP := rd (off := PvRecOff.pendingWithdrawShares) (by decide)
  have eRq := rd (off := PvRecOff.withdrawRequestSlot) (by decide)
  have eUn := rd (off := PvRecOff.withdrawUnlockSlot) (by decide)
  have eEc := rd (off := PvRecOff.exitCapPayout) (by decide)
  refine ⟨rf, fun hz => ?_, fun hnz => ?_⟩
  · obtain ⟨q1, q2, q3, q4⟩ := rqf.2.1 hz
    exact ⟨eP.trans q1, eRq.trans q2, eUn.trans q3, eEc.trans q4⟩
  · obtain ⟨hDr, hPart⟩ := rqf.2.2 hnz
    refine ⟨fun hp hge => ?_, fun hp hlt => ?_⟩
    · obtain ⟨q1, q2, q3, q4⟩ := hDr hp hge
      exact ⟨eP.trans q1, eRq.trans q2, eUn.trans q3, eEc.trans q4⟩
    · obtain ⟨q1, q2⟩ := hPart hp hlt
      exact ⟨eP.trans q1, eEc.trans q2⟩

private theorem readU64_zero_of_span {s : SvmState} {p : Ptr}
    (hp : p.toNat + 8 < 2 ^ 64)
    (hz : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → s.mem x = 0) :
    s.readU64 p = 0 := by
  have hk : ∀ k : UInt64, k.toNat < 8 → s.mem (p + k) = 0 := fun k hk => by
    have ha := u64_add_toNat_noWrap (a := p) (b := k) (by omega)
    exact hz (p + k) (by omega) (by omega)
  have h0 : s.mem p = 0 := hz p (Nat.le_refl _) (by omega)
  have h1 := hk 1 (by decide)
  have h2 := hk 2 (by decide)
  have h3 := hk 3 (by decide)
  have h4 := hk 4 (by decide)
  have h5 := hk 5 (by decide)
  have h6 := hk 6 (by decide)
  have h7 := hk 7 (by decide)
  have e41 : p + 4 + 1 = p + 5 := by
    rw [u64_add_assoc]
    rfl
  have e42 : p + 4 + 2 = p + 6 := by
    rw [u64_add_assoc]
    rfl
  have e43 : p + 4 + 3 = p + 7 := by
    rw [u64_add_assoc]
    rfl
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, h1, h2, h3, h4, e41, h5, e42, h6, e43, h7]
  decide

private theorem apply_full_queue (receipt owner : AccountView) (burn : UInt64) (w : SvmState)
    (mR : inAccMem (AccountView.dataPtr receipt) PvRecOff.size.toNat)
    (mHr : inAccMem receipt 88) (mHo : inAccMem owner 88)
    (d1 : spansDisjoint receipt 240 owner 88)
    (fit : (w.readU64 (owner + ABI.accLamportsOffset)).toNat +
      (w.readU64 (receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64) :
    ∃ u, pvApplyWithdrawReceipt receipt owner 0 burn w = .ok () u ∧
      MemStackOr w u (fun x => inSpan receipt 240 x ∨ inSpan owner 88 x) ∧
      u.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) = MAGIC_CLOSED ∧
      u.readU64 (owner + ABI.accLamportsOffset) =
        w.readU64 (owner + ABI.accLamportsOffset) + w.readU64 (receipt + ABI.accLamportsOffset) ∧
      u.readU64 (receipt + ABI.accLamportsOffset) = 0 ∧
      u.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
      u.readU64 (AccountView.dataPtr receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
      u.readU64 (AccountView.dataPtr receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
      u.readU64 (AccountView.dataPtr receipt + PvRecOff.exitCapPayout) = 0 := by
  obtain ⟨u, hu, fu, k1, k2, k3⟩ := apply_full receipt owner burn w mR mHr mHo d1 fit
  have eS : PvRecOff.size.toNat = 152 := rfl
  have e152 : (PvRecOff.size >>> 3).toNat * 8 = 152 := by decide
  have hz : (AccountView.dataPtr receipt).toNat + (PvRecOff.size >>> 3).toNat * 8 < 2 ^ 64 := by
    have := mR.2
    omega
  obtain ⟨t1, ht1⟩ := zw_ok (AccountView.dataPtr receipt) (PvRecOff.size >>> 3).toNat 0 (PvRecOff.size >>> 3) w rfl
  have zSpec := zeroWords_exact (AccountView.dataPtr receipt) 0 (PvRecOff.size >>> 3) w t1 (by simpa using hz) ht1
  have imMag := inAccMem_sub mR (off := PvRecOff.magic) (w := 4) (by decide)
  have hMagRun : storeU32 (AccountView.dataPtr receipt) PvRecOff.magic MAGIC_CLOSED t1 =
      .ok () (t1.writeU32 (AccountView.dataPtr receipt + PvRecOff.magic) MAGIC_CLOSED) :=
    (fwd_storeU32 (AccountView.dataPtr receipt) PvRecOff.magic MAGIC_CLOSED t1 imMag.noWrap).run
  let t2 := t1.writeU32 (AccountView.dataPtr receipt + PvRecOff.magic) MAGIC_CLOSED
  have hl := CpiBufAuto.inAccMem_hdr_lamports mHr
  have ho := CpiBufAuto.inAccMem_hdr_lamports mHo
  have f12 : MemStackOr t1 t2 (fun x => inSpan (AccountView.dataPtr receipt + PvRecOff.magic) 4 x) :=
    CpiBufAuto.memStackOr_writeU32 _ imMag.noWrap
  have avL : CpiBufAuto.Avoids (receipt + ABI.accLamportsOffset) 8
      (fun x => inSpan (AccountView.dataPtr receipt) PvRecOff.size x) := by
    intro x hx hw
    have h1 := mHr.1
    have h2 := mHr.2
    simp only [inSpan, AccountView.dataPtr, UInt64.toNat_add, ABI.accLamportsOffset, ABI.accDataOffset,
      PvRecOff.size, UInt64.reduceToNat] at hx hw
    omega
  have avO : CpiBufAuto.Avoids (owner + ABI.accLamportsOffset) 8
      (fun x => inSpan (AccountView.dataPtr receipt) PvRecOff.size x) := by
    intro x hx hw
    have h1 := mHr.1
    have h2 := mHr.2
    have h3 := mHo.1
    have h4 := mHo.2
    unfold spansDisjoint at d1
    have e240 : (240 : UInt64).toNat = 240 := rfl
    simp only [inSpan, AccountView.dataPtr, UInt64.toNat_add, ABI.accLamportsOffset, ABI.accDataOffset,
      PvRecOff.size, UInt64.reduceToNat] at hx hw
    omega
  have fZw : MemStackOr w t1 (fun x => inSpan (AccountView.dataPtr receipt) PvRecOff.size x) := by
    intro x hx
    simp only [stackOrRegion, not_or, Nat.not_lt] at hx
    have hx' : x.toNat < (AccountView.dataPtr receipt).toNat ∨
        (AccountView.dataPtr receipt).toNat + 152 ≤ x.toNat := by
      have hm := mR.add_toNat (off := PvRecOff.size) (by omega)
      unfold inSpan at hx
      omega
    exact zSpec.2.2 x (by
      have h0 : (0 : UInt64).toNat = 0 := rfl
      rw [h0, e152]
      omega)
  have eMagZero : AccountView.dataPtr receipt + PvRecOff.magic = AccountView.dataPtr receipt := by
    have : PvRecOff.magic = 0 := rfl
    rw [this, u64_add_0]
  have eRd : (AccountView.dataPtr receipt).toNat = receipt.toNat + 88 :=
    mHr.add_toNat (off := ABI.accDataOffset) (by decide)
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have e152n : PvRecOff.size.toNat = 152 := rfl
  have fW2 : MemStackOr w t2 (fun x => inSpan (AccountView.dataPtr receipt) PvRecOff.size x) :=
    (fZw.trans f12).weaken fun x hx => hx.elim id fun h4 => by
      have h1 := mR.1
      have h2 := mR.2
      rw [eMagZero] at h4
      unfold inSpan at h4 ⊢
      omega
  have hL1 : t2.readU64 (receipt + ABI.accLamportsOffset) = w.readU64 (receipt + ABI.accLamportsOffset) :=
    CpiBufAuto.readU64_outside_writes fW2 hl avL
  have hL2 : t2.readU64 (owner + ABI.accLamportsOffset) = w.readU64 (owner + ABI.accLamportsOffset) :=
    CpiBufAuto.readU64_outside_writes fW2 ho avO
  have hFit2 : (t2.readU64 (owner + ABI.accLamportsOffset)).toNat +
      (t2.readU64 (receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64 := by
    rw [hL1, hL2]
    exact fit
  let t3 := t2.writeU64 (owner + ABI.accLamportsOffset)
    (t2.readU64 (owner + ABI.accLamportsOffset) + t2.readU64 (receipt + ABI.accLamportsOffset))
  let t4 := t3.writeU64 (receipt + ABI.accLamportsOffset) 0
  have hAddRun : checkedAdd64 (t2.readU64 (owner + ABI.accLamportsOffset))
      (t2.readU64 (receipt + ABI.accLamportsOffset)) t2 =
      .ok (t2.readU64 (owner + ABI.accLamportsOffset) + t2.readU64 (receipt + ABI.accLamportsOffset)) t2 :=
    checkedAdd64_succeeds _ _ t2 hFit2
  have hu2 : pvApplyWithdrawReceipt receipt owner 0 burn w = .ok () t4 := by
    unfold pvApplyWithdrawReceipt
    simp only [beq_self_eq_true, ↓reduceIte]
    have hrl : AccountView.lamports receipt t2 = .ok (t2.readU64 (receipt + ABI.accLamportsOffset)) t2 := rfl
    have hol : AccountView.lamports owner t2 = .ok (t2.readU64 (owner + ABI.accLamportsOffset)) t2 := rfl
    have hsl1 : AccountView.setLamports owner
        (t2.readU64 (owner + ABI.accLamportsOffset) + t2.readU64 (receipt + ABI.accLamportsOffset)) t2 =
        .ok () t3 := (fwd_rawStoreU64 (owner + ABI.accLamportsOffset) _ t2 ho.noWrap).run
    have hsl2 : AccountView.setLamports receipt 0 t3 = .ok () t4 :=
      (fwd_rawStoreU64 (receipt + ABI.accLamportsOffset) 0 t3 hl.noWrap).run
    rw [bind_ok ht1, bind_ok hMagRun, bind_ok hrl, bind_ok hol, bind_ok hAddRun, bind_ok hsl1]
    exact hsl2
  have eqU : u = t4 := (SvmStep.ok.inj (hu.symm.trans hu2)).2
  have rdZero : ∀ off : UInt64, 88 ≤ off.toNat → off.toNat + 8 ≤ 128 →
      u.readU64 (AccountView.dataPtr receipt + off) = 0 := fun off hlo hhi => by
    rw [eqU]
    have mOff := inAccMem_sub mR (off := off) (w := 8) (by omega)
    have aOff := mR.add_toNat (off := off) (by omega)
    have fTail : MemStackOr t1 t4 (fun x => inSpan (AccountView.dataPtr receipt + PvRecOff.magic) 4 x ∨
        inSpan (owner + ABI.accLamportsOffset) 8 x ∨ inSpan (receipt + ABI.accLamportsOffset) 8 x) := by
      have f23 : MemStackOr t2 t3 (fun x => inSpan (owner + ABI.accLamportsOffset) 8 x) :=
        CpiBufAuto.memStackOr_writeU64 _ ho.noWrap
      have f34 : MemStackOr t3 t4 (fun x => inSpan (receipt + ABI.accLamportsOffset) 8 x) :=
        CpiBufAuto.memStackOr_writeU64 _ hl.noWrap
      exact (f12.trans (f23.trans f34)).weaken fun x hx => by
        rcases hx with h1 | (h2 | h3)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
    have avOff : CpiBufAuto.Avoids (AccountView.dataPtr receipt + off) 8
        (fun x => inSpan (AccountView.dataPtr receipt + PvRecOff.magic) 4 x ∨
          inSpan (owner + ABI.accLamportsOffset) 8 x ∨ inSpan (receipt + ABI.accLamportsOffset) 8 x) := by
      intro x hx hw
      have h1 := mHr.1
      have h2 := mHr.2
      have h3 := mHo.1
      have h4 := mHo.2
      unfold spansDisjoint at d1
      have e240 : (240 : UInt64).toNat = 240 := rfl
      have e88 : ABI.accDataOffset.toNat = 88 := rfl
      rw [eMagZero] at hw
      simp only [inSpan, UInt64.toNat_add, ABI.accLamportsOffset, UInt64.reduceToNat] at hx hw
      omega
    rw [CpiBufAuto.readU64_outside_writes fTail mOff avOff]
    refine readU64_zero_of_span (by omega) fun x hx1 hx2 => ?_
    exact zSpec.2.1 x (by
      have h0 : (0 : UInt64).toNat = 0 := rfl
      omega) (by
      have h0 : (0 : UInt64).toNat = 0 := rfl
      rw [h0, e152]
      omega)
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := rec_offs
  exact ⟨u, hu, fu, k1, k2, k3, rdZero PvRecOff.pendingWithdrawShares (by omega) (by omega),
    rdZero PvRecOff.withdrawRequestSlot (by omega) (by omega),
    rdZero PvRecOff.withdrawUnlockSlot (by omega) (by omega),
    rdZero PvRecOff.exitCapPayout (by omega) (by omega)⟩

private theorem st64q_val {w t : SvmState} {r : Ptr} (mR : inAccMem r 152)
    (hF : MemStackOr w t (fun x => inSpan (r + 88) 40 x)) (off v : UInt64) (h1 : 88 ≤ off.toNat)
    (h2 : off.toNat + 8 ≤ 128) :
    ∃ u, storeU64 r off v t = .ok () u ∧ MemStackOr w u (fun x => inSpan (r + 88) 40 x) ∧
      u.readU64 (r + off) = v ∧
      ∀ {o2 : Ptr}, o2.toNat + 8 ≤ 152 → (o2.toNat + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ o2.toNat) →
        u.readU64 (r + o2) = t.readU64 (r + o2) := by
  have hm := inAccMem_sub mR (off := off) (w := 8) (by omega)
  refine ⟨_, (fwd_storeU64 r off v t hm.noWrap).run, fr64 hF _ hm.noWrap (sub8q mR h1 h2),
    SvmState.readU64_writeU64_same _ _ _, fun {o2} ho2 hd => ?_⟩
  have hm2 := inAccMem_sub mR (off := o2) (w := 8) ho2
  have a1 := mR.add_toNat (off := off) (by omega)
  have a2 := mR.add_toNat (off := o2) (by omega)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  refine CpiBufAuto.readU64_outside_writes (CpiBufAuto.memStackOr_writeU64 v hm.noWrap) hm2 fun x hx hw => ?_
  unfold inSpan at hx hw
  omega

private theorem if_t {α : Type} {a b : α} {c : Prop} [Decidable c] (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem if_f {α : Type} {a b : α} {c : Prop} [Decidable c] (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem commit_ex_full (rData : Ptr) (burn : UInt64) (w : SvmState) (mR : inAccMem rData 152)
    (room : StackRoom w 8) :
    ∃ u, pvCommitExitQueue rData burn w = .ok () u ∧ MemStackOr w u (fun x => inSpan (rData + 88) 40 x) ∧
      (w.readU64 (rData + PvRecOff.pendingWithdrawShares) > 0 →
        burn ≥ w.readU64 (rData + PvRecOff.pendingWithdrawShares) →
        u.readU64 (rData + PvRecOff.pendingWithdrawShares) = 0 ∧
        u.readU64 (rData + PvRecOff.withdrawRequestSlot) = 0 ∧
        u.readU64 (rData + PvRecOff.withdrawUnlockSlot) = 0 ∧
        u.readU64 (rData + PvRecOff.exitCapPayout) = 0) ∧
      (w.readU64 (rData + PvRecOff.pendingWithdrawShares) > 0 →
        burn < w.readU64 (rData + PvRecOff.pendingWithdrawShares) →
        u.readU64 (rData + PvRecOff.pendingWithdrawShares) =
          w.readU64 (rData + PvRecOff.pendingWithdrawShares) - burn ∧
        u.readU64 (rData + PvRecOff.exitCapPayout) =
          w.readU64 (rData + PvRecOff.exitCapPayout) - UInt64.ofNat (floorMulDiv burn.toNat
            (w.readU64 (rData + PvRecOff.exitCapPayout)).toNat
            (w.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat)) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := rec_offs
  unfold pvCommitExitQueue
  have lPend : loadU64 rData PvRecOff.pendingWithdrawShares w =
      .ok (w.readU64 (rData + PvRecOff.pendingWithdrawShares)) w := rfl
  rw [bind_ok lPend]
  by_cases h0 : (w.readU64 (rData + PvRecOff.pendingWithdrawShares)) > 0
  · rw [if_t h0]
    by_cases h1 : burn ≥ w.readU64 (rData + PvRecOff.pendingWithdrawShares)
    · rw [if_t h1]
      have z := MemStackOr.refl w (fun x => inSpan (rData + 88) 40 x)
      obtain ⟨t1, s1, f1, rd1, pr1⟩ := st64q_val mR z PvRecOff.pendingWithdrawShares 0 (by omega) (by omega)
      obtain ⟨t2, s2, f2, rd2, pr2⟩ := st64q_val mR f1 PvRecOff.withdrawRequestSlot 0 (by omega) (by omega)
      obtain ⟨t3, s3, f3, rd3, pr3⟩ := st64q_val mR f2 PvRecOff.withdrawUnlockSlot 0 (by omega) (by omega)
      obtain ⟨t4, s4, f4, rd4, pr4⟩ := st64q_val mR f3 PvRecOff.exitCapPayout 0 (by omega) (by omega)
      refine ⟨t4, ?_, f4, fun _ _ => ?_, fun _ hlt => absurd h1 (fun h => by
        have := UInt64.le_iff_toNat_le.mp h
        have := UInt64.lt_iff_toNat_lt.mp hlt
        omega)⟩
      · rw [bind_ok s1, bind_ok s2, bind_ok s3]
        exact s4
      · have e1 : t4.readU64 (rData + PvRecOff.pendingWithdrawShares) = 0 := by
          rw [pr4 (by omega) (by omega), pr3 (by omega) (by omega), pr2 (by omega) (by omega)]
          exact rd1
        have e2 : t4.readU64 (rData + PvRecOff.withdrawRequestSlot) = 0 := by
          rw [pr4 (by omega) (by omega), pr3 (by omega) (by omega)]
          exact rd2
        have e3 : t4.readU64 (rData + PvRecOff.withdrawUnlockSlot) = 0 := by
          rw [pr4 (by omega) (by omega)]
          exact rd3
        exact ⟨e1, e2, e3, rd4⟩
    · rw [if_f h1]
      have hlt : burn < w.readU64 (rData + PvRecOff.pendingWithdrawShares) := UInt64.not_le.mp h1
      have nz : w.readU64 (rData + PvRecOff.pendingWithdrawShares) ≠ 0 := fun e => by
        rw [e] at h0
        exact absurd h0 (by decide)
      have le : burn.toNat ≤ (w.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat :=
        Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
      have bnd : floorMulDiv burn.toNat (w.readU64 (rData + PvRecOff.exitCapPayout)).toNat
          (w.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ le) (UInt64.toNat_lt _)
      obtain ⟨r, t1, hr, vr, ls1⟩ := mulDiv64_local (a := burn)
        (b := w.readU64 (rData + PvRecOff.exitCapPayout))
        (d := w.readU64 (rData + PvRecOff.pendingWithdrawShares)) nz bnd room
      have er : r = UInt64.ofNat (floorMulDiv burn.toNat (w.readU64 (rData + PvRecOff.exitCapPayout)).toNat
          (w.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat) :=
        UInt64.toNat_inj.mp (by rw [vr, UInt64.toNat_ofNat', Nat.mod_eq_of_lt bnd])
      have f0 : MemStackOr w t1 (fun x => inSpan (rData + 88) 40 x) :=
        ls1.frame.weaken fun _ hx => hx.elim
      obtain ⟨t2, s2, f2, rd2, pr2⟩ := st64q_val mR f0 PvRecOff.pendingWithdrawShares
        (w.readU64 (rData + PvRecOff.pendingWithdrawShares) - burn) (by omega) (by omega)
      obtain ⟨t3, s3, f3, rd3, pr3⟩ := st64q_val mR f2 PvRecOff.exitCapPayout
        (w.readU64 (rData + PvRecOff.exitCapPayout) - r) (by omega) (by omega)
      refine ⟨t3, ?_, f3, fun _ hge => absurd hge h1, fun _ _ => ?_⟩
      · have lCap : loadU64 rData PvRecOff.exitCapPayout w = .ok (w.readU64 (rData + PvRecOff.exitCapPayout)) w := rfl
        rw [bind_ok lCap, bind_ok hr, bind_ok s2]
        exact s3
      · rw [pr3 (by omega) (by omega), rd2, rd3, er]
        exact ⟨rfl, rfl⟩
  · rw [if_f h0]
    exact ⟨w, rfl, MemStackOr.refl _ _, fun h _ => absurd h h0, fun h _ => absurd h h0⟩

private theorem apply_partial_queue (receipt owner : AccountView) (rem burn : UInt64) (w : SvmState)
    (hr : rem ≠ 0) (mR : inAccMem (AccountView.dataPtr receipt) 152) (room : StackRoom w 8) :
    ∃ u, pvApplyWithdrawReceipt receipt owner rem burn w = .ok () u ∧
      MemStackOr w u (fun x => inSpan (AccountView.dataPtr receipt) 152 x) ∧
      u.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) = rem ∧
      (w.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) > 0 →
        burn ≥ w.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) →
        u.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        u.readU64 (AccountView.dataPtr receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        u.readU64 (AccountView.dataPtr receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        u.readU64 (AccountView.dataPtr receipt + PvRecOff.exitCapPayout) = 0) ∧
      (w.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) > 0 →
        burn < w.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) →
        u.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) =
          w.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) - burn ∧
        u.readU64 (AccountView.dataPtr receipt + PvRecOff.exitCapPayout) =
          w.readU64 (AccountView.dataPtr receipt + PvRecOff.exitCapPayout) - UInt64.ofNat (floorMulDiv burn.toNat
            (w.readU64 (AccountView.dataPtr receipt + PvRecOff.exitCapPayout)).toNat
            (w.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat)) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := rec_offs
  unfold pvApplyWithdrawReceipt
  have hb : (rem == 0) = false := beq_eq_false_iff_ne.mpr hr
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  have z := MemStackOr.refl w (fun x => inSpan (AccountView.dataPtr receipt) 152 x)
  have hm1 := inAccMem_sub mR (off := PvRecOff.shares) (w := 8) (by omega)
  have hm2 := inAccMem_sub mR (off := PvRecOff.minShares) (w := 8) (by omega)
  have hmP := inAccMem_sub mR (off := PvRecOff.pendingWithdrawShares) (w := 8) (by omega)
  have hmE := inAccMem_sub mR (off := PvRecOff.exitCapPayout) (w := 8) (by omega)
  have c1 := fwd_storeU64 (AccountView.dataPtr receipt) PvRecOff.shares rem w hm1.noWrap
  let t1 := w.writeU64 (AccountView.dataPtr receipt + PvRecOff.shares) rem
  have f1 : MemStackOr w t1 (fun x => inSpan (AccountView.dataPtr receipt) 152 x) :=
    fr64 z _ hm1.noWrap (sub8 mR (by omega))
  have eSh1 : t1.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) = rem := SvmState.readU64_writeU64_same _ _ _
  have ePend1 : t1.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) =
      w.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) :=
    CpiBufAuto.readU64_outside_writes (CpiBufAuto.memStackOr_writeU64 _ hm1.noWrap) hmP
      fun x hx hw => by
        have a1 := mR.add_toNat (off := PvRecOff.shares) (by omega)
        have a2 := mR.add_toNat (off := PvRecOff.pendingWithdrawShares) (by omega)
        have e8 : (8 : UInt64).toNat = 8 := rfl
        unfold inSpan at hx hw
        omega
  have eCap1 : t1.readU64 (AccountView.dataPtr receipt + PvRecOff.exitCapPayout) =
      w.readU64 (AccountView.dataPtr receipt + PvRecOff.exitCapPayout) :=
    CpiBufAuto.readU64_outside_writes (CpiBufAuto.memStackOr_writeU64 _ hm1.noWrap) hmE
      fun x hx hw => by
        have a1 := mR.add_toNat (off := PvRecOff.shares) (by omega)
        have a2 := mR.add_toNat (off := PvRecOff.exitCapPayout) (by omega)
        have e8 : (8 : UInt64).toNat = 8 := rfl
        unfold inSpan at hx hw
        omega
  let newMin := if w.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares) ≤ rem then
    w.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares) else rem
  have c2 := fwd_storeU64 (AccountView.dataPtr receipt) PvRecOff.minShares newMin t1 hm2.noWrap
  let t2 := t1.writeU64 (AccountView.dataPtr receipt + PvRecOff.minShares) newMin
  have f2 : MemStackOr w t2 (fun x => inSpan (AccountView.dataPtr receipt) 152 x) :=
    fr64 f1 _ hm2.noWrap (sub8 mR (by omega))
  have avMin : ∀ {off : Ptr}, off.toNat + 8 ≤ 152 →
      (off.toNat + 8 ≤ PvRecOff.minShares.toNat ∨ PvRecOff.minShares.toNat + 8 ≤ off.toNat) →
      CpiBufAuto.Avoids (AccountView.dataPtr receipt + off) 8
        (fun x => inSpan (AccountView.dataPtr receipt + PvRecOff.minShares) 8 x) := fun {off} ho hd x hx hw => by
    have a1 := mR.add_toNat (off := off) (by omega)
    have a2 := mR.add_toNat (off := PvRecOff.minShares) (by omega)
    have e8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan at hx hw
    omega
  have eSh2 : t2.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) = rem := by
    rw [CpiBufAuto.readU64_outside_writes (CpiBufAuto.memStackOr_writeU64 _ hm2.noWrap) hm1
      (avMin (by omega) (by omega))]
    exact eSh1
  have ePend2 : t2.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) =
      w.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) := by
    rw [CpiBufAuto.readU64_outside_writes (CpiBufAuto.memStackOr_writeU64 _ hm2.noWrap) hmP
      (avMin (by omega) (by omega))]
    exact ePend1
  have eCap2 : t2.readU64 (AccountView.dataPtr receipt + PvRecOff.exitCapPayout) =
      w.readU64 (AccountView.dataPtr receipt + PvRecOff.exitCapPayout) := by
    rw [CpiBufAuto.readU64_outside_writes (CpiBufAuto.memStackOr_writeU64 _ hm2.noWrap) hmE
      (avMin (by omega) (by omega))]
    exact eCap1
  obtain ⟨u, hu, fu, hDr, hPart⟩ := commit_ex_full (AccountView.dataPtr receipt) burn t2 mR room
  have e88 : ∀ x, inSpan (AccountView.dataPtr receipt + 88) 40 x →
      inSpan (AccountView.dataPtr receipt) 152 x := fun x hx => by
    have b := mR.add_toNat (off := 88) (by decide)
    have e40 : (40 : UInt64).toNat = 40 := rfl
    have e88 : (88 : UInt64).toNat = 88 := rfl
    have e152 : (152 : UInt64).toNat = 152 := rfl
    unfold inSpan at hx ⊢
    omega
  refine ⟨u, ?_, (f2.trans fu).weaken fun x h => h.elim id (e88 x), ?_, ?_, ?_⟩
  · have lMin : loadU64 (AccountView.dataPtr receipt) PvRecOff.minShares w =
        .ok (w.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares)) w := rfl
    rw [bind_ok lMin, bind_ok c1.run, bind_ok c2.run]
    exact hu
  · rw [CpiBufAuto.readU64_outside_writes fu hm1
      (shares_avoid mR (off := 88) (len := 40) (by decide) (by decide))]
    exact eSh2
  · rw [ePend2] at hDr
    exact hDr
  · rw [ePend2, eCap2] at hPart
    exact hPart

/-- Read-level hypotheses of the generalized share-burn stage (`delay == 0` or matured `delay > 0`). -/
structure B1HypFull (a : Accs) (ix : LeanSVM.ByteSlice) (w : SvmState) : Prop where
  hb : (decide (w.readU64 (ix.ptr + 1) > 0) &&
      decide (w.readU64 (ix.ptr + 1) ≤ w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares)) &&
      decide (w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) ≤
        w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) &&
      decide (w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) - w.readU64 (ix.ptr + 1) ≥
        DEAD_PV_SHARES)) = true
  fitL : w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) - w.readU64 (ix.ptr + 1) = 0 →
      (w.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (w.readU64 (a.receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64
  fit : (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital)).toNat +
      (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64

theorem B1HypFull.stk {a : Accs} {ix : LeanSVM.ByteSlice} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun _ => False)) (h : B1HypFull a ix s) : B1HypFull a ix t := by
  obtain ⟨mI, mV, mR, mHr, mHo, mP, -⟩ := lay
  obtain ⟨hb, fitL, fit⟩ := h
  have rd : ∀ {p : Ptr}, inAccMem p 8 → t.readU64 p = s.readU64 p :=
    fun m => CpiBufAuto.readU64_outside_writes f m fun _ _ h => h
  have e1 := rd (inAccMem_sub mI (off := 1) (w := 8) (by decide))
  have e2 := rd (inAccMem_sub mR (off := PvRecOff.shares) (w := 8) (by decide))
  have e3 := rd (inAccMem_sub mV (off := PvOff.totalShares) (w := 8) (by decide))
  have e5 := rd (CpiBufAuto.inAccMem_hdr_lamports mHo)
  have e6 := rd (CpiBufAuto.inAccMem_hdr_lamports mHr)
  have e7 := rd (inAccMem_sub mP (off := PflOff.capital) (w := 8) (by decide))
  have e8 := rd (inAccMem_sub mP (off := PflOff.totalLockedMm) (w := 8) (by decide))
  refine ⟨?_, ?_, ?_⟩
  all_goals simp only [e1, e2, e3, e5, e6, e7, e8]
  · exact hb
  · exact fitL
  · exact fit

theorem B1HypFull.heap {a : Accs} {ix : LeanSVM.ByteSlice} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun x => inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x))
    (h : B1HypFull a ix s) : B1HypFull a ix t := by
  obtain ⟨mI, mV, mR, mHr, mHo, mP, -, -, d1, dRP, dOP, dVR, dVO, dVP, dIV, -⟩ := lay
  obtain ⟨hb, fitL, fit⟩ := h
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := vnums
  have rd : ∀ {p : Ptr}, inAccMem p 8 →
      CpiBufAuto.Avoids p 8 (fun x => inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
      t.readU64 p = s.readU64 p := fun m av => CpiBufAuto.readU64_outside_writes f m av
  have e1 := rd (inAccMem_sub mI (off := 1) (w := 8) (by decide)) (by avo)
  have e2 := rd (inAccMem_sub mR (off := PvRecOff.shares) (w := 8) (by decide)) (by avo)
  have e3 := rd (inAccMem_sub mV (off := PvOff.totalShares) (w := 8) (by decide)) (by avo)
  have e5 := rd (CpiBufAuto.inAccMem_hdr_lamports mHo) (by avo)
  have e6 := rd (CpiBufAuto.inAccMem_hdr_lamports mHr) (by avo)
  have e7 := rd (inAccMem_sub mP (off := PflOff.capital) (w := 8) (by decide)) (by avo)
  have e8 := rd (inAccMem_sub mP (off := PflOff.totalLockedMm) (w := 8) (by decide)) (by avo)
  refine ⟨?_, ?_, ?_⟩
  all_goals simp only [e1, e2, e3, e5, e6, e7, e8]
  · exact hb
  · exact fitL
  · exact fit

/-- Pre-CPI summary for generalized `handleWithdrawVault`: includes `RecQueueFacts`. -/
structure PreCpiFull (a : Accs) (burn curSh tot : UInt64) (W : Ptr → Prop) (k : Nat) (w u : SvmState) : Prop where
  frame : MemStackOr w u W
  plain : Plain w u
  step : StackStep w u k
  tot : u.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) = tot - burn
  rqf : RecQueueFacts a burn curSh w u

private theorem b2_full (a : Accs) (burn curSh payout mk nm : UInt64) (w : SvmState) {P : SvmState → Prop}
    (mR : inAccMem (AccountView.dataPtr a.receipt) 152)
    (mHr : inAccMem a.receipt 88) (mHo : inAccMem a.owner 88)
    (d1 : spansDisjoint a.receipt 240 a.owner 88) (room : StackRoom w 8)
    (fitL : curSh - burn = 0 → (w.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
      (w.readU64 (a.receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (T : ∀ u, MemStackOr w u (Wb2 a) → RecQueueFacts a burn curSh w u → Plain w u → StackStep w u 8 →
      ∃ v, hwCpi a payout mk nm u = .ok () v ∧ P v) :
    ∃ v, hwB2 a burn curSh payout mk nm w = .ok () v ∧ P v := by
  unfold hwB2
  by_cases hr : curSh - burn = 0
  · rw [hr]
    obtain ⟨u, hu, fu, k1, k2, k3, q1, q2, q3, q4⟩ :=
      apply_full_queue a.receipt a.owner burn w mR mHr mHo d1 (fitL hr)
    obtain ⟨pl, st⟩ := app_pl a.receipt a.owner 0 burn w () u room.1 hu
    have rqf : RecQueueFacts a burn curSh w u :=
      ⟨⟨fun h => absurd hr h, fun _ => ⟨k1, k2, k3⟩⟩, fun _ => ⟨q1, q2, q3, q4⟩, fun h => absurd hr h⟩
    obtain ⟨v, hv, pv⟩ := T u fu rqf pl st
    exact ⟨v, (bind_ok_iff ..).mpr ⟨(), u, hu, hv⟩, pv⟩
  · obtain ⟨u, hu, fu, ksh, hDr, hPart⟩ := apply_partial_queue a.receipt a.owner (curSh - burn) burn w hr mR room
    have fu' : MemStackOr w u (Wb2 a) := fu.weaken fun x hx => Or.inl (by
      have a1 := CpiBufAuto.inAccMem.add_toNat mHr (off := ABI.accDataOffset) (by decide)
      have e240 : (240 : UInt64).toNat = 240 := rfl
      have e88 : ABI.accDataOffset.toNat = 88 := rfl
      have e152 : (152 : UInt64).toNat = 152 := rfl
      have ed : (AccountView.dataPtr a.receipt) = a.receipt + ABI.accDataOffset := rfl
      unfold inSpan at hx ⊢
      rw [ed] at hx
      omega)
    obtain ⟨pl, st⟩ := app_pl a.receipt a.owner (curSh - burn) burn w () u room.1 hu
    have rqf : RecQueueFacts a burn curSh w u :=
      ⟨⟨fun _ => ksh, fun h => absurd h hr⟩, fun h => absurd h hr, fun _ => ⟨hDr, hPart⟩⟩
    obtain ⟨v, hv, pv⟩ := T u fu' rqf pl st
    exact ⟨v, (bind_ok_iff ..).mpr ⟨(), u, hu, hv⟩, pv⟩

private theorem b1b_full {a : Accs} {ix : LeanSVM.ByteSlice} (curSlot burnSh curSh totSh live mk nm : UInt64)
    (s0 w : SvmState) {kF : Nat} {P : SvmState → Prop}
    (hF : MemStackOr s0 w (fun _ => False)) (pF : Plain s0 w) (sF : StackStep s0 w kF)
    (room : StackRoom w 108) (lay : Lay a ix)
    (hBurn : burnSh = s0.readU64 (ix.ptr + 1)) (qh : QueueHyp a ix curSlot s0)
    (fitL : curSh - burnSh = 0 → (s0.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
      (s0.readU64 (a.receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (T : ∀ u, PreCpiFull a burnSh curSh totSh (Wb1 a) (kF + 16) s0 u →
      ∃ v, hwCpi a (expectedPayoutOf a ix live s0) mk nm u = .ok () v ∧ P v) :
    ∃ v, hwB1b a curSlot burnSh curSh totSh live mk nm w = .ok () v ∧ P v := by
  unfold hwB1b
  have mV := lay.mV
  have mR := lay.mR
  have mHr := lay.mHr
  have mHo := lay.mHo
  have d1 := lay.d1
  have dVR := lay.dVR
  have dVO := lay.dVO
  obtain ⟨t0, hq0, lsq⟩ := pvQueuedPayout_full lay hF qh (room.mono (by omega))
  rw [← hBurn] at hq0
  have frQ : MemStackOr s0 t0 (fun _ => False) := hF.trans_same lsq.frame
  have plQ : Plain s0 t0 := pF.trans lsq.plain
  have stQ : StackStep s0 t0 (kF + 8) := sF.trans lsq.step
  have hrm0 : StackRoom t0 100 := lsq.step.room_after (room.mono (by omega))
  obtain ⟨t1, h1, f1, s1⟩ := accrue_ex (AccountView.dataPtr a.receipt) curSlot t0 mR
  have pl1 := (acc_pl _ _ t0 () t1 (Nat.zero_le _) h1).1
  have on1 : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat := by decide
  have mt := inAccMem_sub mV (off := PvOff.totalShares) (w := 8) on1
  have c := fwd_storeU64 (AccountView.dataPtr a.vault) PvOff.totalShares (totSh - burnSh) t1 mt.noWrap
  let t2 := t1.writeU64 (AccountView.dataPtr a.vault + PvOff.totalShares) (totSh - burnSh)
  have fr12 : MemStackOr t0 t2 (fun x => inSpan (AccountView.dataPtr a.receipt) 152 x ∨
      inSpan (AccountView.dataPtr a.vault + PvOff.totalShares) 8 x) :=
    (f1.trans (CpiBufAuto.memStackOr_writeU64 _ mt.noWrap)).weaken fun x hx => hx.elim Or.inl Or.inr
  have fr2 : MemStackOr s0 t2 (fun x => inSpan (AccountView.dataPtr a.receipt) 152 x ∨
      inSpan (AccountView.dataPtr a.vault + PvOff.totalShares) 8 x) :=
    (frQ.trans fr12).weaken fun x hx => hx.elim False.elim id
  have sp2 : t2.stackSp = t0.stackSp := s1
  have tot2 : t2.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) = totSh - burnSh :=
    SvmState.readU64_writeU64_same _ _ _
  have pl2 : Plain t0 t2 := pl1.trans ⟨_, _, rfl⟩
  have mlO := CpiBufAuto.inAccMem_hdr_lamports mHo
  have mlR := CpiBufAuto.inAccMem_hdr_lamports mHr
  have e1 := CpiBufAuto.readU64_outside_writes fr2 mlO (by avoid_tac)
  have e2 := CpiBufAuto.readU64_outside_writes fr2 mlR (by avoid_tac)
  have mRPend := inAccMem_sub mR (off := PvRecOff.pendingWithdrawShares) (w := 8) (by decide)
  have mREx := inAccMem_sub mR (off := PvRecOff.exitCapPayout) (w := 8) (by decide)
  have hQ0 : ∀ {off : Ptr}, 88 ≤ off.toNat → off.toNat + 8 ≤ 128 →
      t2.readU64 (AccountView.dataPtr a.receipt + off) = s0.readU64 (AccountView.dataPtr a.receipt + off) := by
    intro off hlo hhi
    have mO := inAccMem_sub mR (off := off) (w := 8) (by omega)
    have hV2 : t2.readU64 (AccountView.dataPtr a.receipt + off) =
        t1.readU64 (AccountView.dataPtr a.receipt + off) := by
      refine CpiBufAuto.readU64_outside_writes (CpiBufAuto.memStackOr_writeU64 _ mt.noWrap) mO fun x hx hw => ?_
      have hmO := mR.add_toNat (off := off) (by omega)
      have hmV := mV.add_toNat (off := PvOff.totalShares) (by decide)
      have hr1 := mR.1
      have hr2 := mR.2
      have hv1 := mV.1
      have hv2 := mV.2
      have hHr1 := mHr.1
      have hHr2 := mHr.2
      have e8 : (8 : UInt64).toNat = 8 := rfl
      have e240 : (240 : UInt64).toNat = 240 := rfl
      unfold spansDisjoint at dVR
      have eV : PvOff.size.toNat = 304 := rfl
      have eR : PvRecOff.size.toNat = 152 := rfl
      have eT : PvOff.totalShares.toNat = 152 := rfl
      have eD : (AccountView.dataPtr a.receipt).toNat = a.receipt.toNat + 88 :=
        mHr.add_toNat (off := ABI.accDataOffset) (by decide)
      have e88 : ABI.accDataOffset.toNat = 88 := rfl
      unfold inSpan at hx hw
      omega
    have hNotIn : t1.readU64 (AccountView.dataPtr a.receipt + off) =
        t0.readU64 (AccountView.dataPtr a.receipt + off) := by
      have l1 : loadU64 (AccountView.dataPtr a.receipt) PvRecOff.shares t0 =
          .ok (t0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares)) t0 := rfl
      have l2 : loadU64 (AccountView.dataPtr a.receipt) PvRecOff.pendingWithdrawShares t0 =
          .ok (t0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)) t0 := rfl
      have l3 : loadU64 (AccountView.dataPtr a.receipt) PvRecOff.lastAccrualSlot t0 =
          .ok (t0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.lastAccrualSlot)) t0 := rfl
      have l4 : loadU64 (AccountView.dataPtr a.receipt) PvRecOff.cumShareSlots t0 =
          .ok (t0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.cumShareSlots)) t0 := rfl
      unfold accruePvReceipt at h1
      rw [bind_ok l1, bind_ok l2, bind_ok l3, bind_ok l4] at h1
      obtain ⟨_, tMid, hS1, hS2⟩ := (bind_ok_iff ..).mp h1
      have hCum := inAccMem_sub mR (off := PvRecOff.cumShareSlots) (w := 8) (by decide)
      have hLas := inAccMem_sub mR (off := PvRecOff.lastAccrualSlot) (w := 8) (by decide)
      have fCum : MemStackOr t0 tMid
          (fun x => inSpan (AccountView.dataPtr a.receipt + PvRecOff.cumShareSlots) 8 x) := by
        cases hS1
        exact CpiBufAuto.memStackOr_writeU64 _ hCum.noWrap
      have fLas : MemStackOr tMid t1
          (fun x => inSpan (AccountView.dataPtr a.receipt + PvRecOff.lastAccrualSlot) 8 x) := by
        cases hS2
        exact CpiBufAuto.memStackOr_writeU64 _ hLas.noWrap
      have fBoth : MemStackOr t0 t1
          (fun x => inSpan (AccountView.dataPtr a.receipt + PvRecOff.cumShareSlots) 8 x ∨
            inSpan (AccountView.dataPtr a.receipt + PvRecOff.lastAccrualSlot) 8 x) := fCum.trans fLas
      refine CpiBufAuto.readU64_outside_writes fBoth mO fun x hx hw => ?_
      have hmO := mR.add_toNat (off := off) (by omega)
      have hmC := mR.add_toNat (off := PvRecOff.cumShareSlots) (by decide)
      have hmL := mR.add_toNat (off := PvRecOff.lastAccrualSlot) (by decide)
      have hr1 := mR.1
      have hr2 := mR.2
      have e152 : (152 : UInt64).toNat = 152 := rfl
      have e8 : (8 : UInt64).toNat = 8 := rfl
      have eC : PvRecOff.cumShareSlots.toNat = 136 := by decide
      have eL : PvRecOff.lastAccrualSlot.toNat = 144 := by decide
      unfold inSpan at hx hw
      omega
    exact hV2.trans (hNotIn.trans ((lsq.readU64 mO).trans
      (CpiBufAuto.readU64_outside_writes hF mO (fun _ _ h => h))))
  have eQP := hQ0 (off := PvRecOff.pendingWithdrawShares) (by decide) (by decide)
  have eQE := hQ0 (off := PvRecOff.exitCapPayout) (by decide) (by decide)
  have room' : StackRoom t2 8 := by
    unfold StackRoom at hrm0 ⊢
    rw [sp2]
    have hrm1 := hrm0.1
    have hrm2 := hrm0.2
    omega
  obtain ⟨v, hv, pv⟩ := b2_full a burnSh curSh (expectedPayoutOf a ix live s0) mk nm t2 mR mHr mHo d1 room'
    (fun h => by
      rw [e1, e2]
      exact fitL h)
    fun u fu rqf pl st => by
      have s2 : StackStep t0 t2 0 := StackStep.of_eq sp2
      have frFin : MemStackOr s0 u (Wb1 a) := by
        refine (fr2.trans fu).weaken fun x hx => ?_
        rcases hx with (h | h) | h
        · exact Or.inl (Or.inl (dsub mHr x h))
        · exact Or.inr h
        · exact Or.inl h
      have totFin : u.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) = totSh - burnSh := by
        rw [CpiBufAuto.readU64_outside_writes fu mt (by avoid_tac)]
        exact tot2
      have rqfFin : RecQueueFacts a burnSh curSh s0 u := by
        refine ⟨?_, rqf.2.1, fun hnz => ?_⟩
        · have rf := rqf.1
          unfold RecFactsV at rf ⊢
          rw [e1, e2] at rf
          exact rf
        · obtain ⟨hDr, hPart⟩ := rqf.2.2 hnz
          dsimp only at hDr hPart ⊢
          rw [eQP] at hDr
          rw [eQP, eQE] at hPart
          exact ⟨hDr, hPart⟩
      exact T u ⟨frFin, plQ.trans (pl2.trans pl), (stQ.trans s2).trans st, totFin, rqfFin⟩
  refine ⟨v, ?_, pv⟩
  have lDel : loadU64 (AccountView.dataPtr a.vault) PvOff.withdrawDelaySlots w =
      .ok (w.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots)) w := rfl
  rw [bind_ok lDel, bind_ok hq0, bind_ok h1, bind_ok c.run]
  exact hv

private theorem b1_full {a : Accs} (ix : LeanSVM.ByteSlice) (curSlot cap mk nm : UInt64)
    (s0 w : SvmState) {kF : Nat} {P : SvmState → Prop}
    (hF : MemStackOr s0 w (fun _ => False)) (pF : Plain s0 w) (sF : StackStep s0 w kF)
    (room : StackRoom w 116) (lay : Lay a ix) (h : B1HypFull a ix w) (qh : QueueHyp a ix curSlot s0)
    (hI0 : w.readU64 (ix.ptr + 1) = s0.readU64 (ix.ptr + 1))
    (hS0 : w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) =
      s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
    (hT0 : w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) =
      s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares))
    (hL0 : (s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) - s0.readU64 (ix.ptr + 1) = 0 →
      (w.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (w.readU64 (a.receipt + ABI.accLamportsOffset)).toNat =
      (s0.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (s0.readU64 (a.receipt + ABI.accLamportsOffset)).toNat) ∧
      (w.readU64 (a.owner + ABI.accLamportsOffset) = s0.readU64 (a.owner + ABI.accLamportsOffset)) ∧
      (w.readU64 (a.receipt + ABI.accLamportsOffset) = s0.readU64 (a.receipt + ABI.accLamportsOffset)))
    (T : ∀ live u, live.toNat = floorMulDiv (s0.readU64 (ix.ptr + 1)).toNat cap.toNat
        (s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat →
      PreCpiFull a (s0.readU64 (ix.ptr + 1)) (s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
        (s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) (Wb1 a) (kF + 24) s0 u →
      ∃ v, hwCpi a (expectedPayoutOf a ix live s0) mk nm u = .ok () v ∧ P v) :
    ∃ v, hwB1 a ix curSlot cap mk nm w = .ok () v ∧ P v := by
  obtain ⟨hb, fitL, -⟩ := h
  unfold hwB1
  refine seq_ld rfl (seq_ld rfl (seq_ld rfl (seq_req hb ?_)))
  have hb' := hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hb'
  have hz0 : (0 : UInt64) < w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) :=
    UInt64.lt_of_lt_of_le h1 (UInt64.le_trans h2 h3)
  by_cases hc : (cap == 0) = true
  · have hc0 : cap = 0 := beq_iff_eq.mp hc
    simp only [hc, ↓reduceIte]
    refine seq_pure ?_
    have fitL0 : s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) - s0.readU64 (ix.ptr + 1) = 0 →
        (s0.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
          (s0.readU64 (a.receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64 := fun hz => by
      rw [← hL0.2.1, ← hL0.2.2]
      refine fitL ?_
      rw [hI0, hS0]
      exact hz
    rw [hI0, hS0, hT0]
    refine b1b_full curSlot (s0.readU64 (ix.ptr + 1)) (s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
      (s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) 0 mk nm s0 w hF pF sF
      (room.mono (by omega)) lay rfl qh fitL0 fun u pc => ?_
    refine T 0 u ?_ ⟨pc.frame, pc.plain, pc.step.mono (by omega), pc.tot, pc.rqf⟩
    subst hc0
    have e0 : (0 : UInt64).toNat = 0 := rfl
    simp only [floorMulDiv, e0, Nat.mul_zero, Nat.zero_div]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have nz : w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) ≠ 0 := fun e => by
      rw [e] at hz0
      exact absurd hz0 (by decide)
    have le : (w.readU64 (ix.ptr + 1)).toNat ≤ (w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat :=
      UInt64.le_iff_toNat_le.mp (UInt64.le_trans h2 h3)
    refine seq_mulP nz (Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ le) (UInt64.toNat_lt _))
      (room.mono (by omega)) fun r t fr pl hr => ?_
    have rm : StackRoom t 108 := fr.1.room_after (room.mono (by omega))
    have hFt : MemStackOr s0 t (fun _ => False) := hF.trans_same fr.2
    have pFt : Plain s0 t := pF.trans pl
    have sFt : StackStep s0 t (kF + 8) := sF.trans fr.1
    have fitLt : s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) - s0.readU64 (ix.ptr + 1) = 0 →
        (s0.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
          (s0.readU64 (a.receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64 := fun hz => by
      rw [← hL0.2.1, ← hL0.2.2]
      refine fitL ?_
      rw [hI0, hS0]
      exact hz
    rw [hI0, hS0, hT0]
    refine b1b_full curSlot (s0.readU64 (ix.ptr + 1)) (s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
      (s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) r mk nm s0 t hFt pFt sFt
      rm lay rfl qh fitLt fun u pc => ?_
    refine T r u ?_ ⟨pc.frame, pc.plain, pc.step, pc.tot, pc.rqf⟩
    rw [hr, hI0, hT0]

/-- Generalized account header validation facts for `PercolatorVault.handleWithdrawVault` with
    `n` accounts (flat: `n = 11 + k`, open: `n = 12 + 2 * k` with `1 ≤ k ≤ 8`). -/
structure HdrN (n : UInt64) (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s : SvmState) : Prop where
  hp : Input.parseIxOnly input s = .ok (n, a.vault, ix, progId) s
  c1 : AccountView.nextCursor a.vault s = .ok a.receipt s
  c2 : AccountView.nextCursor a.receipt s = .ok a.owner s
  c3 : AccountView.nextCursor a.owner s = .ok a.destTok s
  c4 : AccountView.nextCursor a.destTok s = .ok a.dex s
  c5 : AccountView.nextCursor a.dex s = .ok a.vaultPfl s
  c6 : AccountView.nextCursor a.vaultPfl s = .ok a.vaultAuthPda s
  c7 : AccountView.nextCursor a.vaultAuthPda s = .ok a.mint s
  c8 : AccountView.nextCursor a.mint s = .ok a.dexVault s
  c9 : AccountView.nextCursor a.dexVault s = .ok a.tokProg s
  c10 : AccountView.nextCursor a.tokProg s = .ok a.percProg s
  g0 : (decide (n ≥ 11) && decide (ix.len ≥ 9)) = true
  g1 : (s.readU8 a.vault == ABI.nonDupMarker) = true
  g2 : (s.readU8 a.receipt == ABI.nonDupMarker) = true
  g3 : (s.readU8 a.owner == ABI.nonDupMarker) = true
  g4 : (s.readU8 a.destTok == ABI.nonDupMarker) = true
  g5 : (s.readU8 a.dex == ABI.nonDupMarker) = true
  g6 : (s.readU8 a.vaultPfl == ABI.nonDupMarker) = true
  g7 : (s.readU8 a.vaultAuthPda == ABI.nonDupMarker) = true
  g8 : (s.readU8 a.mint == ABI.nonDupMarker) = true
  g9 : (s.readU8 a.dexVault == ABI.nonDupMarker) = true
  g10 : (s.readU8 a.tokProg == ABI.nonDupMarker) = true
  g11 : (s.readU8 a.percProg == ABI.nonDupMarker) = true
  g12 : (s.readU8 (a.owner + ABI.accIsSignerOffset) != 0) = true
  g13 : (s.readU8 (a.vault + ABI.accIsWritableOffset) != 0) = true
  g14 : (s.readU8 (a.receipt + ABI.accIsWritableOffset) != 0) = true
  g15 : (s.readU8 (a.owner + ABI.accIsWritableOffset) != 0) = true
  g16 : (!decide (readPubkey s a.receipt.keyPtr = readPubkey s a.owner.keyPtr)) = true
  g17 : decide (readPubkey s a.vault.ownerPtr = readPubkey s progId) = true
  g18 : (s.readU64 (a.vault + ABI.accDataLenOffset) == PvOff.size) = true
  g19 : (s.readU32 (a.vault.dataPtr + PvOff.magic) == MAGIC_PVAULT) = true
  g20 : decide (readPubkey s a.percProg.keyPtr = readPubkey s (a.vault.dataPtr + PvOff.percProg)) = true
  g21 : decide (readPubkey s a.dex.keyPtr = readPubkey s (a.vault.dataPtr + PvOff.dex)) = true
  g22 : (s.readU64 (a.tokProg.keyPtr + 0) == SPL_TOK_W0 && s.readU64 (a.tokProg.keyPtr + 8) == SPL_TOK_W1 &&
    s.readU64 (a.tokProg.keyPtr + 16) == SPL_TOK_W2 && s.readU64 (a.tokProg.keyPtr + 24) == SPL_TOK_W3) = true
  g23 : decide (readPubkey s a.receipt.ownerPtr = readPubkey s progId) = true
  g24 : (s.readU64 (a.receipt + ABI.accDataLenOffset) == PvRecOff.size) = true
  g25 : (s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC) = true
  g26 : decide (readPubkey s (a.receipt.dataPtr + PvRecOff.vault) = readPubkey s a.vault.keyPtr) = true
  g27 : decide (readPubkey s (a.receipt.dataPtr + PvRecOff.owner) = readPubkey s a.owner.keyPtr) = true

/-- Convert flat `TypedVaultWithdrawExists.Hdr` into `HdrN 11`. -/
theorem HdrN.ofHdr {input : Ptr} {a : Accs} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState} :
    Hdr input a ix progId s → HdrN 11 input a ix progId s := fun h =>
  ⟨h.hp, h.c1, h.c2, h.c3, h.c4, h.c5, h.c6, h.c7, h.c8, h.c9, h.c10, h.g0, h.g1, h.g2, h.g3, h.g4, h.g5,
   h.g6, h.g7, h.g8, h.g9, h.g10, h.g11, h.g12, h.g13, h.g14, h.g15, h.g16, h.g17, h.g18, h.g19, h.g20, h.g21,
   h.g22, h.g23, h.g24, h.g25, h.g26, h.g27⟩

/-- Extended layout hypotheses covering the 11 base accounts plus `0 ≤ k ≤ 8` trailing market accounts. -/
structure LayTrail (a : Accs) (ix : LeanSVM.ByteSlice) (mkts : List AccountView) : Prop where
  toLay : Lay a ix
  mM : ∀ m ∈ mkts, inAccMem m 88
  mMD : ∀ m ∈ mkts, inAccMem (AccountView.dataPtr m) MktOff.size.toNat
  dVM : ∀ m ∈ mkts, spansDisjoint (AccountView.dataPtr a.vault) PvOff.size m 88
  dVMD : ∀ m ∈ mkts, spansDisjoint (AccountView.dataPtr a.vault) PvOff.size (AccountView.dataPtr m) MktOff.size

/-- Execution contract for the additional withdrawal account geometry and live spot check.
    The check may allocate stack memory but preserves account bytes. Callers supply this
    contract for the immutable matcher and feeds serialized after the market accounts. -/
structure WithdrawSafety (a : Accs) (mkts : List AccountView) (n : UInt64) (s : SvmState) : Prop where
  count : ∀ w, MemStackOr s w (fun x => inSpan (AccountView.dataPtr a.vault +
    PvOff.totalPendingShares) 8 x) →
    pvDepositMktCount (AccountView.dataPtr a.vault) a.vaultPfl (n - 1) w =
      .ok (UInt64.ofNat mkts.length) w
  shape : (n > 11) = (UInt64.ofNat mkts.length > 0)
  bounds : n >= 11 + UInt64.ofNat mkts.length
  cpiCount : ∀ w, MemStackOr s w (fun x => inSpan (AccountView.dataPtr a.vault +
    PvOff.totalPendingShares) 8 x) →
    (if w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) == 0 then n - 11
      else UInt64.ofNat mkts.length) = UInt64.ofNat mkts.length
  aligned : ∀ w ctx, MemStackOr s w (fun x => inSpan (AccountView.dataPtr a.vault +
    PvOff.totalPendingShares) 8 x) → Plain s w →
    w.readU64 ctx = trailStartOf mkts → w.readU64 (ctx + 8) = AccountView.keyPtr a.percProg →
    w.readU64 (ctx + 16) = UInt64.ofNat mkts.length → StackRoom w 372 →
    w.stackSp.toNat % 8 = 0 →
    ∃ t, pvCheckDepositSpotAligned (AccountView.dataPtr a.vault) a.vaultPfl a.percProg ctx true w = .ok () t ∧
      LocalStackRun 256 w t

theorem WithdrawSafety.frame {a : Accs} {mkts : List AccountView} {n : UInt64} {s t : SvmState}
    (h : WithdrawSafety a mkts n s)
    (f : MemStackOr s t (fun x => inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x))
    (pf : Plain s t) :
    WithdrawSafety a mkts n t :=
  ⟨fun w fw => h.count w (f.trans_same fw), h.shape, h.bounds,
    fun w fw => h.cpiCount w (f.trans_same fw), fun w ctx fw pw => h.aligned w ctx (f.trans_same fw) (pf.trans pw)⟩

private theorem hwN2Body_ok {nAccounts : UInt64} (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (curSlot : UInt64) (s0 w : SvmState) {kF : Nat} {P : SvmState → Prop}
    (hF : MemStackOr s0 w (fun _ => False)) (pF : Plain s0 w) (sF : StackStep s0 w kF)
    (room : StackRoom w 596) (align : w.stackSp.toNat % 8 = 0) (layT : LayTrail a ix mkts)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts curSlot 0 w)
    (h : B1HypFull a ix w) (qh : QueueHyp a ix curSlot s0)
    (safe : WithdrawSafety a mkts nAccounts w)
    (countEq : (if w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) == 0 then nAccounts - 11
      else UInt64.ofNat mkts.length) = UInt64.ofNat mkts.length)
    (hI0 : w.readU64 (ix.ptr + 1) = s0.readU64 (ix.ptr + 1))
    (hS0 : w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) =
      s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
    (hT0 : w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) =
      s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares))
    (hL0 : (s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) - s0.readU64 (ix.ptr + 1) = 0 →
      (w.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (w.readU64 (a.receipt + ABI.accLamportsOffset)).toNat =
      (s0.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (s0.readU64 (a.receipt + ABI.accLamportsOffset)).toNat) ∧
      (w.readU64 (a.owner + ABI.accLamportsOffset) = s0.readU64 (a.owner + ABI.accLamportsOffset)) ∧
      (w.readU64 (a.receipt + ABI.accLamportsOffset) = s0.readU64 (a.receipt + ABI.accLamportsOffset)))
    (hCap0 : capOf a w = capOf a s0)
    (T : ∀ live u, live.toNat = floorMulDiv (s0.readU64 (ix.ptr + 1)).toNat (capOf a s0).toNat
        (s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat →
      PreCpiFull a (s0.readU64 (ix.ptr + 1)) (s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
        (s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) (Wb1 a) (kF + 496) s0 u →
      ∃ v, hwCpi a (expectedPayoutOf a ix live s0) (trailStartOf mkts) (UInt64.ofNat mkts.length) u = .ok () v ∧ P v) :
    ∃ v, (do
      let mCtx ← stackAlloc 24
      storeU64 mCtx 0 (trailStartOf mkts)
      storeU64 mCtx 8 (AccountView.keyPtr a.percProg)
      storeU64 mCtx 16 (UInt64.ofNat mkts.length)
      let loadedCount ← loadU64 mCtx 16
      SolanaM.require (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) == 0 ||
        loadedCount <= MAX_LEGS) Err.invalidInstructionData
      let nMkts := if w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) == 0
        then nAccounts - 11 else loadedCount
      SolanaM.require (nAccounts >= 11 + nMkts) Err.notEnoughAccountKeys
      let (cap, _) ← loadFreshPvNav (AccountView.dataPtr a.vault) a.vaultPfl a.percProg mCtx curSlot
      pvCheckDepositSpotAligned (AccountView.dataPtr a.vault) a.vaultPfl a.percProg mCtx true
      hwB1 a ix curSlot cap (trailStartOf mkts) nMkts) w = .ok () v ∧ P v := by
  have lay := layT.toLay
  have hh := UInt64.toNat_lt STACK_MEM_HI
  have r1 := room.1
  have r2 := room.2
  have e24 : (24 : UInt64).toNat = 24 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have e0 : (0 : UInt64).toNat = 0 := rfl
  let mCtx := w.stackSp - 24
  have hmCtx : mCtx.toNat = w.stackSp.toNat - 24 := u64_sub_toNat_noWrap (a := w.stackSp) (b := 24) (by omega)
  have ad : ∀ o : UInt64, o.toNat + 8 ≤ 24 → (mCtx + o).toNat + 8 ≤ STACK_MEM_HI.toNat := fun o ho => by
    rw [UInt64.toNat_add, hmCtx, Nat.mod_eq_of_lt (by omega)]
    omega
  refine seq (Q := fun p t => p = mCtx ∧ t = { w with stackSp := mCtx }) ⟨_, _, rfl, rfl, rfl⟩ fun p t qp => ?_
  obtain ⟨rfl, rfl⟩ := qp
  have hnw0 : (mCtx + 0).toNat = mCtx.toNat := by rw [u64_add_0]
  have hnw1 : (mCtx + 8).toNat = mCtx.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hnw2 : (mCtx + 16).toNat = mCtx.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have hd10 : spansDisjoint (mCtx + 8) 8 (mCtx + 0) 8 := by
    unfold spansDisjoint
    omega
  have hd20 : spansDisjoint (mCtx + 16) 8 (mCtx + 0) 8 := by
    unfold spansDisjoint
    omega
  have hd21 : spansDisjoint (mCtx + 16) 8 (mCtx + 8) 8 := by
    unfold spansDisjoint
    omega
  refine seq_u (Q := fun t1 => MemStackOr w t1 (fun _ => False) ∧ t1.stackSp = mCtx ∧ Plain w t1 ∧
    t1.readU64 (mCtx + 0) = trailStartOf mkts ∧
    ∀ x : Ptr, w.stackSp.toNat ≤ x.toNat → t1.mem x = w.mem x) ?_ fun t1 q1 => ?_
  · obtain ⟨t1, r1s, f1, s1s, p1, rd1, -, ab1⟩ :=
      stk_store_read { w with stackSp := mCtx } mCtx 0 (trailStartOf mkts) (ad 0 (by omega))
    refine ⟨t1, r1s, f1, s1s, Plain.trans ⟨_, _, rfl⟩ p1, rd1, fun x hx => ab1 x ?_⟩
    unfold inSpan
    omega
  refine seq_u (Q := fun t2 => MemStackOr w t2 (fun _ => False) ∧ t2.stackSp = mCtx ∧ Plain w t2 ∧
    t2.readU64 (mCtx + 0) = trailStartOf mkts ∧ t2.readU64 (mCtx + 8) = AccountView.keyPtr a.percProg ∧
    ∀ x : Ptr, w.stackSp.toNat ≤ x.toNat → t2.mem x = w.mem x) ?_ fun t2 q2 => ?_
  · obtain ⟨t2, r2s, f2, s2s, p2, rd2, pr2, ab2⟩ :=
      stk_store_read t1 mCtx 8 (AccountView.keyPtr a.percProg) (ad 8 (by omega))
    refine ⟨t2, r2s, q1.1.trans_same f2, s2s.trans q1.2.1, q1.2.2.1.trans p2, ?_, rd2, fun x hx => ?_⟩
    · exact (pr2 (mCtx + 0) hd10 (by omega)).trans q1.2.2.2.1
    · exact (ab2 x (fun hin => by
        unfold inSpan at hin
        omega)).trans (q1.2.2.2.2 x hx)
  refine seq_u (Q := fun t3 => MemStackOr w t3 (fun _ => False) ∧ t3.stackSp = mCtx ∧ Plain w t3 ∧
    t3.readU64 (mCtx + 0) = trailStartOf mkts ∧ t3.readU64 (mCtx + 8) = AccountView.keyPtr a.percProg ∧
    t3.readU64 (mCtx + 16) = UInt64.ofNat mkts.length ∧
    ∀ x : Ptr, w.stackSp.toNat ≤ x.toNat → t3.mem x = w.mem x) ?_ fun t3 q3 => ?_
  · obtain ⟨t3, r3s, f3, s3s, p3, rd3, pr3, ab3⟩ :=
      stk_store_read t2 mCtx 16 (UInt64.ofNat mkts.length) (ad 16 (by omega))
    refine ⟨t3, r3s, q2.1.trans_same f3, s3s.trans q2.2.1, q2.2.2.1.trans p3, ?_, ?_, rd3, fun x hx => ?_⟩
    · exact (pr3 (mCtx + 0) hd20 (by omega)).trans q2.2.2.2.1
    · exact (pr3 (mCtx + 8) hd21 (by omega)).trans q2.2.2.2.2.1
    · exact (ab3 x (fun hin => by
        unfold inSpan at hin
        omega)).trans (q2.2.2.2.2.2 x hx)
  have ls3 : LocalStackRun 24 w t3 := by
    have eq3 : t3.stackSp.toNat = w.stackSp.toNat - 24 := by
      rw [q3.2.1, hmCtx]
    exact ⟨q3.1, q3.2.2.1, ⟨by omega, by omega⟩, q3.2.2.2.2.2.2, fun ha => by omega⟩
  have fh3 := fh.local_frame ls3 lay.mV lay.mP lay.mHp lay.mHg lay.mHg layT.mM layT.mMD
  have rm3 : StackRoom t3 192 := by
    unfold StackRoom
    rw [q3.2.1, hmCtx]
    exact ⟨by omega, by omega⟩
  refine seq_ld (show loadU64 mCtx 16 t3 = .ok (UInt64.ofNat mkts.length) t3 from by
    simp only [loadU64, rawLoadU64, q3.2.2.2.2.2.1]) ?_
  have countBound : decide (UInt64.ofNat mkts.length <= MAX_LEGS) = true := by
    apply decide_eq_true
    have hl := fh.mktsLen
    change UInt64.ofNat mkts.length <= 8
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hl
  refine seq_req (by simp only [countBound, Bool.or_true]) ?_
  rw [countEq]
  refine seq_req (decide_eq_true safe.bounds) ?_
  obtain ⟨t4, hnav, ls4⟩ := loadFreshPvNav_ok lay.mV lay.mP lay.mHp lay.mHg layT.mM layT.mMD
    (by omega) (by
      rw [q3.2.1]
      exact Nat.le_refl _) rm3 q3.2.2.2.1 q3.2.2.2.2.1 q3.2.2.2.2.2.1 fh3
  have afterNav := ls3.trans ls4
  have spotRoom : StackRoom t4 372 := afterNav.step.room_after (room.mono (by omega))
  obtain ⟨t5, hspot, ls5⟩ := safe.aligned t4 mCtx
    (afterNav.frame.weaken fun _ h => False.elim h) afterNav.plain
    ((ls4.readU64_above (by
      rw [q3.2.1]
      exact Nat.le_refl _) (by omega)).trans (by simpa only [u64_add_0] using q3.2.2.2.1))
    ((ls4.readU64_above (by
      rw [q3.2.1, hnw1]
      omega) (by omega)).trans q3.2.2.2.2.1)
    ((ls4.readU64_above (by
      rw [q3.2.1, hnw2]
      omega) (by omega)).trans q3.2.2.2.2.2.1) spotRoom (afterNav.aligned align)
  have ls34 := afterNav.trans ls5
  have fr4 : MemStackOr s0 t5 (fun _ => False) := hF.trans_same ls34.frame
  have pl4 : Plain s0 t5 := pF.trans ls34.plain
  have st5 : StackStep s0 t5 (kF + 472) := by
    refine (sF.trans ls34.step).mono ?_
    omega
  have rm4 : StackRoom t5 116 := ls34.step.room_after (room.mono (by omega))
  have gI4 : t5.readU64 (ix.ptr + 1) = s0.readU64 (ix.ptr + 1) :=
    (ls34.readU64 (inAccMem_sub lay.mI (off := 1) (w := 8) (by decide))).trans hI0
  have gS4 : t5.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) =
      s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) :=
    (ls34.readU64 (inAccMem_sub lay.mR (off := PvRecOff.shares) (w := 8) (by decide))).trans hS0
  have gT4 : t5.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) =
      s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) :=
    (ls34.readU64 (inAccMem_sub lay.mV (off := PvOff.totalShares) (w := 8) (by decide))).trans hT0
  have gLo4 : t5.readU64 (a.owner + ABI.accLamportsOffset) = s0.readU64 (a.owner + ABI.accLamportsOffset) :=
    (ls34.readU64 (CpiBufAuto.inAccMem_hdr_lamports lay.mHo)).trans hL0.2.1
  have gLr4 : t5.readU64 (a.receipt + ABI.accLamportsOffset) = s0.readU64 (a.receipt + ABI.accLamportsOffset) :=
    (ls34.readU64 (CpiBufAuto.inAccMem_hdr_lamports lay.mHr)).trans hL0.2.2
  have gL4 : (s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) - s0.readU64 (ix.ptr + 1) = 0 →
      (t5.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (t5.readU64 (a.receipt + ABI.accLamportsOffset)).toNat =
      (s0.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (s0.readU64 (a.receipt + ABI.accLamportsOffset)).toNat) ∧
      (t5.readU64 (a.owner + ABI.accLamportsOffset) = s0.readU64 (a.owner + ABI.accLamportsOffset)) ∧
      (t5.readU64 (a.receipt + ABI.accLamportsOffset) = s0.readU64 (a.receipt + ABI.accLamportsOffset)) :=
    ⟨fun _ => by rw [gLo4, gLr4], gLo4, gLr4⟩
  have eCap3 : t3.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital) +
      t3.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm) = capOf a w := by
    unfold capOf
    rw [ls3.readU64 (inAccMem_sub lay.mP (off := PflOff.capital) (w := 8) (by decide)),
      ls3.readU64 (inAccMem_sub lay.mP (off := PflOff.totalLockedMm) (w := 8) (by decide))]
  refine seq (Q := fun res t => res.1 = capOf a w ∧ t = t4) ⟨_, t4, hnav, eCap3, rfl⟩ fun (cap, _) t q4 => ?_
  dsimp only at q4
  rw [q4.1, q4.2, hCap0]
  refine seq_u ⟨t5, hspot, rfl⟩ fun t ht => ?_
  subst t
  refine b1_full ix curSlot (capOf a s0) (trailStartOf mkts) (UInt64.ofNat mkts.length) s0 t5
    fr4 pl4 st5 rm4 lay (h.stk lay ls34.frame) qh gI4 gS4 gT4 gL4 fun live u hlive pc => ?_
  exact T live u hlive ⟨pc.frame, pc.plain, pc.step.mono (by omega), pc.tot, pc.rqf⟩

private theorem n2_full {nAccounts : UInt64} (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (curSlot : UInt64) (s0 w : SvmState) {kF : Nat} {P : SvmState → Prop}
    (hF : MemStackOr s0 w (fun _ => False)) (pF : Plain s0 w) (sF : StackStep s0 w kF)
    (room : StackRoom w 596) (align : w.stackSp.toNat % 8 = 0) (layT : LayTrail a ix mkts)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts curSlot 0 w)
    (h : B1HypFull a ix w) (qh : QueueHyp a ix curSlot s0)
    (safe : WithdrawSafety a mkts nAccounts w)
    (hI0 : w.readU64 (ix.ptr + 1) = s0.readU64 (ix.ptr + 1))
    (hS0 : w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) =
      s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
    (hT0 : w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) =
      s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares))
    (hL0 : (s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) - s0.readU64 (ix.ptr + 1) = 0 →
      (w.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (w.readU64 (a.receipt + ABI.accLamportsOffset)).toNat =
      (s0.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (s0.readU64 (a.receipt + ABI.accLamportsOffset)).toNat) ∧
      (w.readU64 (a.owner + ABI.accLamportsOffset) = s0.readU64 (a.owner + ABI.accLamportsOffset)) ∧
      (w.readU64 (a.receipt + ABI.accLamportsOffset) = s0.readU64 (a.receipt + ABI.accLamportsOffset)))
    (hCap0 : capOf a w = capOf a s0)
    (T : ∀ live u, live.toNat = floorMulDiv (s0.readU64 (ix.ptr + 1)).toNat (capOf a s0).toNat
        (s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat →
      PreCpiFull a (s0.readU64 (ix.ptr + 1)) (s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
        (s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) (Wb1 a) (kF + 496) s0 u →
      ∃ v, hwCpi a (expectedPayoutOf a ix live s0) (trailStartOf mkts) (UInt64.ofNat mkts.length) u = .ok () v ∧ P v) :
    ∃ v, hwN2 a nAccounts ix curSlot
      (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm)) w = .ok () v ∧ P v := by
  have hmkt : (if UInt64.ofNat mkts.length > 0 then AccountView.nextCursor a.percProg
      else pure 0) w = .ok (trailStartOf mkts) w := mktStart_eval fh.mktsLen fh.mktsAt
  have body := hwN2Body_ok a mkts ix curSlot s0 w hF pF sF room align layT fh h qh
    safe (safe.cpiCount w (MemStackOr.refl _ _)) hI0 hS0 hT0 hL0 hCap0 T
  unfold hwN2
  refine seq_ld (safe.count w (MemStackOr.refl _ _)) ?_
  simp only [safe.shape]
  by_cases hk : UInt64.ofNat mkts.length > 0
  all_goals simp only [hk, ↓reduceIte] at hmkt ⊢
  all_goals exact seq_ld hmkt body

private theorem avo_trail_lt {p sz vData : Ptr} (mp : inAccMem p sz.toNat) (mv : inAccMem vData PvOff.size.toNat)
    (d : spansDisjoint vData PvOff.size p sz) :
    CpiBufAuto.Avoids p sz (fun x => inSpan (vData + PvOff.totalPendingShares) 8 x) := by
  intro x hx hw
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := vnums
  have mvP := mv.add_toNat (off := PvOff.totalPendingShares) (by omega)
  have mp1 := mp.1
  have mp2 := mp.2
  have mv1 := mv.1
  have mv2 := mv.2
  have e8 : (8 : UInt64).toNat = 8 := rfl
  unfold spansDisjoint at d
  unfold inSpan at hx hw
  omega

private theorem RecQueueFacts.pre_eq {a : Accs} {burn curSh : UInt64} {s t u : SvmState}
    (h : RecQueueFacts a burn curSh t u)
    (ho : t.readU64 (a.owner + ABI.accLamportsOffset) = s.readU64 (a.owner + ABI.accLamportsOffset))
    (hr : t.readU64 (a.receipt + ABI.accLamportsOffset) = s.readU64 (a.receipt + ABI.accLamportsOffset))
    (hp : t.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) =
      s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (hc : t.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) =
      s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)) :
    RecQueueFacts a burn curSh s u := by
  unfold RecQueueFacts RecFactsV at h ⊢
  rw [ho, hr, hp, hc] at h
  exact h

private theorem FreshHypN.pending_frame {a : Accs} {ix : LeanSVM.ByteSlice}
    {mkts : List AccountView} {curSlot : UInt64} {s t : SvmState}
    (layT : LayTrail a ix mkts)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts curSlot 0 s)
    (f : MemStackOr s t (fun x => inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x)) :
    FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts curSlot 0 t := by
  obtain ⟨mI, mV, mR, mHr, mHo, mP, mHp, mHg, d1, dRP, dOP, dVR, dVO, dVP, dIV, dVHp, dVHg⟩ := layT.toLay
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := vnums
  refine fh.mem_frame f mV mP mHp mHg mHg layT.mM layT.mMD ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx hw
    have mVp := mV.add_toNat (off := PvOff.vaultPortfolio) (by decide)
    have mPnd := mV.add_toNat (off := PvOff.totalPendingShares) (by decide)
    have hv1 := mV.1
    have hv2 := mV.2
    have e72 : PvOff.vaultPortfolio.toNat = 72 := rfl
    have e296 : PvOff.totalPendingShares.toNat = 296 := rfl
    have e32 : (32 : UInt64).toNat = 32 := rfl
    have e8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan at hx hw
    omega
  · exact avo_trail_lt mP mV dVP
  · exact avo_trail_lt mHp mV dVHp
  · exact avo_trail_lt mHg mV dVHg
  · exact avo_trail_lt mHg mV dVHg
  · exact fun m hm => avo_trail_lt (layT.mM m hm) mV (layT.dVM m hm)
  · exact fun m hm => avo_trail_lt (layT.mMD m hm) mV (layT.dVMD m hm)

private theorem nav_full {nAccounts : UInt64} (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (curSlot : UInt64) (s0 w : SvmState) {kF : Nat} {P : SvmState → Prop}
    (hF : MemStackOr s0 w (fun _ => False)) (pF : Plain s0 w) (sF : StackStep s0 w kF)
    (room : StackRoom w 596) (align : w.stackSp.toNat % 8 = 0) (layT : LayTrail a ix mkts)
    (nh : NavHyp a ix curSlot w) (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts curSlot 0 w)
    (h : B1HypFull a ix w) (qh : QueueHyp a ix curSlot s0)
    (safe : WithdrawSafety a mkts nAccounts w)
    (hI0 : w.readU64 (ix.ptr + 1) = s0.readU64 (ix.ptr + 1))
    (hS0 : w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) =
      s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
    (hT0 : w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) =
      s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares))
    (hPend0 : w.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
      s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares))
    (hRPend0 : w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) =
      s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (hL0 : (s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) - s0.readU64 (ix.ptr + 1) = 0 →
      (w.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (w.readU64 (a.receipt + ABI.accLamportsOffset)).toNat =
      (s0.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (s0.readU64 (a.receipt + ABI.accLamportsOffset)).toNat) ∧
      (w.readU64 (a.owner + ABI.accLamportsOffset) = s0.readU64 (a.owner + ABI.accLamportsOffset)) ∧
      (w.readU64 (a.receipt + ABI.accLamportsOffset) = s0.readU64 (a.receipt + ABI.accLamportsOffset)))
    (hCap0 : capOf a w = capOf a s0)
    (T : ∀ live u, live.toNat = floorMulDiv (s0.readU64 (ix.ptr + 1)).toNat (capOf a s0).toNat
        (s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat →
      PreCpiFull a (s0.readU64 (ix.ptr + 1)) (s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
        (s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) (Wall a) (kF + 496) s0 u →
      u.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
        s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
          (if s0.readU64 (ix.ptr + 1) ≥ s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            then s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            else s0.readU64 (ix.ptr + 1)) →
      ∃ v, hwCpi a (expectedPayoutOf a ix live s0) (trailStartOf mkts) (UInt64.ofNat mkts.length) u = .ok () v ∧ P v) :
    ∃ v, hwNav a nAccounts ix curSlot w = .ok () v ∧ P v := by
  have lay := layT.toLay
  unfold hwNav
  refine seq_ld rfl (seq_ld rfl (seq_add nh.fitU (seq_req nh.lock (seq_ld rfl (seq_ld rfl
    (seq_req nh.pre (seq_ld rfl (seq_ld rfl ?_))))))))
  refine seq_ld rfl (seq_sub nh.pend ?_)
  have mt := inAccMem_sub lay.mV (off := PvOff.totalPendingShares) (w := 8) (by decide)
  refine seq_u (Q := fun t => MemStackOr w t (fun x => inSpan (AccountView.dataPtr a.vault +
    PvOff.totalPendingShares) 8 x) ∧ t.stackSp = w.stackSp ∧
    t.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
      w.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
        (if w.readU64 (ix.ptr + 1) ≥ w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
          then w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
          else w.readU64 (ix.ptr + 1)) ∧ Plain w t)
    ⟨_, (fwd_storeU64 (AccountView.dataPtr a.vault) PvOff.totalPendingShares _ w mt.noWrap).run,
      CpiBufAuto.memStackOr_writeU64 _ mt.noWrap, rfl, SvmState.readU64_writeU64_same _ _ _, ⟨_, _, rfl⟩⟩
    fun t1 q => ?_
  have room' : StackRoom t1 596 := by
    unfold StackRoom at room ⊢
    rw [q.2.1]
    exact room
  obtain ⟨mI, mV, mR, mHr, mHo, mP, mHp, mHg, d1, dRP, dOP, dVR, dVO, dVP, dIV, dVHp, dVHg⟩ := lay
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := vnums
  have rdh : ∀ {p : Ptr}, inAccMem p 8 →
      CpiBufAuto.Avoids p 8 (fun x => inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
      t1.readU64 p = w.readU64 p := fun m av => CpiBufAuto.readU64_outside_writes q.1 m av
  have eI := rdh (inAccMem_sub mI (off := 1) (w := 8) (by decide)) (by avo)
  have eS := rdh (inAccMem_sub mR (off := PvRecOff.shares) (w := 8) (by decide)) (by avo)
  have eT := rdh (inAccMem_sub mV (off := PvOff.totalShares) (w := 8) (by decide)) (by avo)
  have eLo := rdh (CpiBufAuto.inAccMem_hdr_lamports mHo) (by avo)
  have eLr := rdh (CpiBufAuto.inAccMem_hdr_lamports mHr) (by avo)
  have eCap1 : capOf a t1 = capOf a s0 := by
    unfold capOf
    rw [rdh (inAccMem_sub mP (off := PflOff.capital) (w := 8) (by decide)) (by avo),
      rdh (inAccMem_sub mP (off := PflOff.totalLockedMm) (w := 8) (by decide)) (by avo)]
    exact hCap0
  have fh1 := fh.pending_frame layT q.1
  have h1 := h.heap layT.toLay q.1
  have f1 : MemStackOr s0 t1 (fun x => inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) :=
    (hF.trans q.1).weaken fun x hx => hx.elim False.elim id
  have p1 : Plain s0 t1 := pF.trans q.2.2.2
  have s1 : StackStep s0 t1 kF := sF.trans (StackStep.of_eq q.2.1)
  have qh1 : QueueHyp a ix curSlot t1 := QueueHyp.heap layT.toLay q.1 (QueueHyp.stk layT.toLay hF qh)
  have eEx0 : w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) =
      s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) :=
    CpiBufAuto.readU64_outside_writes hF (inAccMem_sub mR (off := PvRecOff.exitCapPayout) (w := 8) (by decide))
      (fun _ _ h => h)
  have avRecPend : ∀ {off : Ptr}, off.toNat + 8 ≤ 152 →
      CpiBufAuto.Avoids (AccountView.dataPtr a.receipt + off) 8
        (fun x => inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) := fun {off} ho x hx hw => by
    have aR := mR.add_toNat (off := off) (by omega)
    have aV := mV.add_toNat (off := PvOff.totalPendingShares) (by decide)
    have aD : (AccountView.dataPtr a.receipt).toNat = a.receipt.toNat + ABI.accDataOffset.toNat :=
      mHr.add_toNat (off := ABI.accDataOffset) (by decide)
    have hr1 := mHr.1
    have hr2 := mHr.2
    have hv1 := mV.1
    have hv2 := mV.2
    have e8 : (8 : UInt64).toNat = 8 := rfl
    have e240 : (240 : UInt64).toNat = 240 := rfl
    have e88 : ABI.accDataOffset.toNat = 88 := rfl
    unfold spansDisjoint at dVR
    unfold inSpan at hx hw
    omega
  have avPendWb1 : CpiBufAuto.Avoids (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 (Wb1 a) := by
    intro x hx hw
    have aV := mV.add_toNat (off := PvOff.totalPendingShares) (by decide)
    have aT := mV.add_toNat (off := PvOff.totalShares) (by decide)
    have hv1 := mV.1
    have hv2 := mV.2
    have hr1 := mHr.1
    have hr2 := mHr.2
    have ho1 := mHo.1
    have ho2 := mHo.2
    have e8 : (8 : UInt64).toNat = 8 := rfl
    have e240 : (240 : UInt64).toNat = 240 := rfl
    have e88 : (88 : UInt64).toNat = 88 := rfl
    unfold Wb1 Wb2 at hw
    unfold spansDisjoint at dVR dVO
    unfold inSpan at hx hw
    rcases hw with (hw | hw) | hw
    all_goals omega
  have e104 : PflOff.totalIm.toNat = 104 := rfl
  have eIm := rdh (inAccMem_sub mP (off := PflOff.totalIm) (w := 8) (by decide)) (by avo)
  rw [← eIm]
  have align1 : t1.stackSp.toNat % 8 = 0 := by
    rw [q.2.1]
    exact align
  refine n2_full a mkts ix curSlot t1 t1 (MemStackOr.refl _ _) (Plain.refl _) (StackStep.refl _ 0)
    room' align1 layT fh1 h1 qh1 (safe.frame q.1 q.2.2.2) rfl rfl rfl
    ⟨fun _ => rfl, rfl, rfl⟩ rfl fun live u hlive pc => ?_
  clear safe
  have e1I := eI.trans hI0
  have e1S := eS.trans hS0
  have e1T := eT.trans hT0
  have e1Cap : capOf a t1 = capOf a s0 := eCap1
  have hP0 : expectedPayoutOf a ix live t1 = expectedPayoutOf a ix live s0 := by
    have eDel1 : t1.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) =
        s0.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) :=
      (rdh (inAccMem_sub mV (off := PvOff.withdrawDelaySlots) (w := 8) (by decide)) (by avo)).trans
        (CpiBufAuto.readU64_outside_writes hF (inAccMem_sub mV (off := PvOff.withdrawDelaySlots) (w := 8) (by decide))
          (fun _ _ h => h))
    have ePd1 : t1.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) =
        s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) :=
      (rdh (inAccMem_sub mR (off := PvRecOff.pendingWithdrawShares) (w := 8) (by decide))
      (avRecPend (by decide))).trans hRPend0
    have eEx1 : t1.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) =
        s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) :=
      (rdh (inAccMem_sub mR (off := PvRecOff.exitCapPayout) (w := 8) (by decide)) (avRecPend (by decide))).trans eEx0
    unfold expectedPayoutOf
    rw [eDel1, e1I, ePd1, eEx1]
  have frFin : MemStackOr s0 u (Wall a) := by
    refine (f1.trans pc.frame).weaken fun x hx => ?_
    rcases hx with h | h
    · exact Or.inr h
    · exact Or.inl h
  have totFin : u.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) =
      s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) - s0.readU64 (ix.ptr + 1) := by
    rw [pc.tot, e1T, e1I]
  have rqfFin : RecQueueFacts a (s0.readU64 (ix.ptr + 1))
      (s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares)) s0 u := by
    have rqf := pc.rqf
    have e2Pend := rdh (inAccMem_sub mR (off := PvRecOff.pendingWithdrawShares) (w := 8) (by decide))
      (avRecPend (by decide))
    have e2Ex := rdh (inAccMem_sub mR (off := PvRecOff.exitCapPayout) (w := 8) (by decide)) (avRecPend (by decide))
    rw [e1I, e1S] at rqf
    exact rqf.pre_eq (eLo.trans hL0.2.1) (eLr.trans hL0.2.2)
      (e2Pend.trans hRPend0) (e2Ex.trans eEx0)
  have hPendFin : u.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
      s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
        (if s0.readU64 (ix.ptr + 1) ≥ s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
          then s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
          else s0.readU64 (ix.ptr + 1)) := by
    have mt' := inAccMem_sub mV (off := PvOff.totalPendingShares) (w := 8) (by decide)
    rw [CpiBufAuto.readU64_outside_writes pc.frame mt' avPendWb1, q.2.2.1, hPend0, hI0, hRPend0]
  have hlive' : live.toNat = floorMulDiv (s0.readU64 (ix.ptr + 1)).toNat (capOf a s0).toNat
      (s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat := by
    rw [hlive, e1I, e1T, e1Cap]
  have hT := T live u hlive' ⟨frFin, p1.trans pc.plain, (s1.trans pc.step).mono (by omega), totFin, rqfFin⟩
    hPendFin
  rw [hP0]
  exact hT

/-- CPS forward execution of generalized `PercolatorVault.handleWithdrawVault` with `0 ≤ k ≤ 8` markets.
    `WithdrawSafety` supplies the account geometry and framed execution of the live spot check.
    Open withdrawals serialize `12 + 2 * k` accounts, including matcher context and feeds, while
    the Core CPI receives only the `k` markets. Exits may be immediate or use a matured queue. -/
theorem handleWithdrawVault_full_cps {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState) {P : SvmState → Prop}
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 856) (align : s.stackSp.toNat % 8 = 0) (layT : LayTrail a ix mkts)
    (nh : NavHyp a ix s.slot s) (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s)
    (T : ∀ live u, live.toNat = floorMulDiv (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat
        (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat →
      PreCpiFull a (s.readU64 (ix.ptr + 1)) (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
        (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) (Wall a) 536 s u →
      u.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
        s.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
          (if s.readU64 (ix.ptr + 1) ≥ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            then s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            else s.readU64 (ix.ptr + 1)) →
      ∃ v, hwCpi a (expectedPayoutOf a ix live s) (trailStartOf mkts) (UInt64.ofNat mkts.length) u = .ok () v ∧ P v) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧ P v := by
  have lay := layT.toLay
  rw [handle_split]
  obtain ⟨hp, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
    g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27⟩ := hdr
  have e40 : ((40 : UInt64) + 7 &&& 18446744073709551608) = 40 := by decide
  have hh := UInt64.toNat_lt STACK_MEM_HI
  have e40n : (40 : UInt64).toNat = 40 := rfl
  have e0n : (0 : UInt64).toNat = 0 := rfl
  have r1 := room.1
  have r2 := room.2
  have s40 : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega)
  have q1 : StackRoom s ((40 : UInt64) + 7 &&& 18446744073709551608).toNat := by
    rw [e40]
    exact room.mono (by decide)
  have q2 : s.stackSp - ((40 : UInt64) + 7 &&& 18446744073709551608) ≠ 0 := by
    rw [e40]
    intro h0
    have := congrArg UInt64.toNat h0
    rw [s40] at this
    omega
  have q3 : (s.stackSp - ((40 : UInt64) + 7 &&& 18446744073709551608)).toNat % 8 = 0 := by
    rw [e40, s40]
    omega
  have q4 : (s.stackSp - ((40 : UInt64) + 7 &&& 18446744073709551608)).toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [e40, s40]
    omega
  have tokFwd : checkSplTokenProg a.tokProg s = .ok () s := by
    have g := g22
    simp only [Bool.and_eq_true, beq_iff_eq] at g
    have hSpl : accKey s a.tokProg = splTokenProgId := by
      unfold accKey readPubkey AccountView.keyPtr
      simp only [AccountView.keyPtr, UInt64.add_zero] at g
      rw [g.1.1.1, g.1.1.2, g.1.2, g.2]
      decide
    exact (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff a.tokProg PErr.invalidTokenProg s s).mpr
      ⟨rfl, Or.inl hSpl⟩
  unfold hwPre
  show ∃ u, _ ∧ _
  repeat
    svm_fwd_step using [fwd_of_eq hp, fwd_of_eq c1, fwd_of_eq c2, fwd_of_eq c3, fwd_of_eq c4, fwd_of_eq c5,
      fwd_of_eq c6, fwd_of_eq c7, fwd_of_eq c8, fwd_of_eq c9, fwd_of_eq c10, fwd_of_eq tokFwd]
  rename_i fmA rc w cert pAll pRc pSp pSlot pEp pEpoch pLs pTs fm1 fm
  have hF : MemStackOr s w (fun _ => False) := fm.weaken fun x hx => by simp at hx
  have hsp : w.stackSp = s.stackSp - 40 := by
    rw [pSp, e40]
  have hcs : w.readU64 (s.stackSp - ((40 : UInt64) + 7 &&& 18446744073709551608) + 0) = s.slot := by
    rw [UInt64.add_zero, pSlot]
  rw [hcs]
  have rw' : StackRoom w 596 := by
    unfold StackRoom at room ⊢
    rw [hsp, s40]
    omega
  have rd : ∀ {p : Ptr}, inAccMem p 8 → w.readU64 p = s.readU64 p :=
    fun m => CpiBufAuto.readU64_outside_writes hF m fun x _ h => h
  have gI := rd (inAccMem_sub lay.mI (off := 1) (w := 8) (by decide))
  have gS := rd (inAccMem_sub lay.mR (off := PvRecOff.shares) (w := 8) (by decide))
  have gT := rd (inAccMem_sub lay.mV (off := PvOff.totalShares) (w := 8) (by decide))
  have gP := rd (inAccMem_sub lay.mV (off := PvOff.totalPendingShares) (w := 8) (by decide))
  have gRP := rd (inAccMem_sub lay.mR (off := PvRecOff.pendingWithdrawShares) (w := 8) (by decide))
  have gLo := rd (CpiBufAuto.inAccMem_hdr_lamports lay.mHo)
  have gLr := rd (CpiBufAuto.inAccMem_hdr_lamports lay.mHr)
  have hcap := capOf_stk lay hF
  have pS : Plain s w := Plain.trans ⟨_, _, rfl⟩ (PlainM.sysClock _ _ rc w (Nat.zero_le _) cert.run).1
  have sw : StackStep s w 40 := by
    unfold StackStep
    rw [hsp, s40]
    omega
  have av0 : ∀ {p : Ptr} {w0 : UInt64}, CpiBufAuto.Avoids p w0 (fun _ => False) := fun _ _ h => h
  have fhW := fh.mem_frame hF lay.mV lay.mP lay.mHp lay.mHg lay.mHg layT.mM layT.mMD
    av0 av0 av0 av0 av0 (fun _ _ => av0) (fun _ _ => av0)
  have gL0 : (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) - s.readU64 (ix.ptr + 1) = 0 →
      (w.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (w.readU64 (a.receipt + ABI.accLamportsOffset)).toNat =
      (s.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (s.readU64 (a.receipt + ABI.accLamportsOffset)).toNat) ∧
      (w.readU64 (a.owner + ABI.accLamportsOffset) = s.readU64 (a.owner + ABI.accLamportsOffset)) ∧
      (w.readU64 (a.receipt + ABI.accLamportsOffset) = s.readU64 (a.receipt + ABI.accLamportsOffset)) :=
    ⟨fun _ => by rw [gLo, gLr], gLo, gLr⟩
  have alignW : w.stackSp.toNat % 8 = 0 := by
    rw [hsp, s40]
    omega
  refine nav_full a mkts ix s.slot s w hF pS sw rw' alignW layT (nh.stk lay hF) fhW (h.stk lay hF) qh
    (safe.frame (hF.weaken fun _ h => False.elim h) pS)
    gI gS gT gP gRP gL0 hcap T

/-- All CPI accounts for `handleWithdrawVault`: the 7 base CPI accounts plus `0 ≤ k ≤ 8` trailing markets. -/
abbrev WViews (a : Accs) (mkts : List AccountView) : List AccountView :=
  vtViewsTrail a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts

/-- All account headers read by the CPI payment premises (`WViews` plus `vault` and `percProg`). -/
abbrev WHdrs (a : Accs) (mkts : List AccountView) : List AccountView :=
  WViews a mkts ++ [a.vault, a.percProg]

/-- Memory-dependent premises of the generalized Core `WithdrawCollateral` CPI payment (`7 + k` accounts). -/
structure CpiMemHTrail (a : Accs) (mkts : List AccountView) (bump : UInt8) (s : SvmState) : Prop where
  nodup : ((WViews a mkts).map (accKey s)).Nodup
  wDex : SplTokenSpecs.accCallerWritable s a.dex = true
  wPfl : SplTokenSpecs.accCallerWritable s a.vaultPfl = true
  wDest : SplTokenSpecs.accCallerWritable s a.destTok = true
  wDexV : SplTokenSpecs.accCallerWritable s a.dexVault = true
  hnd : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker
  hc : TrailCursors (trailStartOf mkts) mkts s
  pdaEq : pdaDerive (pda3SeedsBytes TAG_PV_AUTH (readPubkey s (AccountView.keyPtr a.vault)) bump)
    s.callerProgramId = pubkeyToBytes (accKey s a.vaultAuthPda)
  offCurve : ConcreteIsOffCurvePda (accKey s a.vaultAuthPda)
  link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s a.percProg)) = true
  geom : VtGeomTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts

theorem CpiMemHTrail.frame {a : Accs} {mkts : List AccountView} {bump : UInt8}
    {s P : SvmState} {W : Ptr → Prop} (h : CpiMemHTrail a mkts bump s)
    (f : MemStackOr s P W) (pl : Plain s P) (mem : ∀ x ∈ WHdrs a mkts, inAccMem x 88)
    (av : ∀ x ∈ WHdrs a mkts, CpiBufAuto.Avoids x 88 W) : CpiMemHTrail a mkts bump P := by
  obtain ⟨m, sp, rfl⟩ := pl
  have key : ∀ x ∈ WHdrs a mkts, accKey _ x = accKey s x := fun x hx =>
    CpiBufAuto.readPubkey_outside_writes f (CpiBufAuto.inAccMem_hdr_key (mem x hx))
      (avoid_sub (mem x hx) (av x hx) (by decide))
  have dl : ∀ x ∈ WViews a mkts, _ = s.readU64 (x + ABI.accDataLenOffset) := fun x hx =>
    CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_dataLen (mem x (List.mem_append_left _ hx)))
      (avoid_sub (mem x (List.mem_append_left _ hx)) (av x (List.mem_append_left _ hx)) (by decide))
  have vm : a.vault ∈ WHdrs a mkts := by simp [WHdrs]
  have pm : a.percProg ∈ WHdrs a mkts := by simp [WHdrs]
  have inW : ∀ x ∈ [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg],
      x ∈ WViews a mkts := fun x hx => List.mem_append_left _ hx
  have wr : ∀ x ∈ [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg],
      SplTokenSpecs.accCallerWritable s x = true → SplTokenSpecs.accCallerWritable _ x = true := fun x hx w =>
    writ_frame f rfl (mem x (List.mem_append_left _ (inW x hx)))
      (av x (List.mem_append_left _ (inW x hx))) w
  refine ⟨?_, wr _ (by simp) h.wDex, wr _ (by simp) h.wPfl, wr _ (by simp) h.wDest,
    wr _ (by simp) h.wDexV, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (WViews a mkts).map (accKey _) = (WViews a mkts).map (accKey s) :=
      List.map_congr_left fun x hx => key x (List.mem_append_left _ hx)
    rw [e]
    exact h.nodup
  · have mx : x ∈ WHdrs a mkts := List.mem_append_left _ (List.mem_append_right _ hx)
    rw [CpiBufAuto.readU8_outside_writes f (inAccMem_byte0 (by omega) (mem x mx)) (avoid_byte0_88 (av x mx))]
    exact h.hnd x hx
  · exact TrailCursors.mem_frame f mkts
      (fun x hx => mem x (List.mem_append_left _ (List.mem_append_right _ hx)))
      (fun x hx => av x (List.mem_append_left _ (List.mem_append_right _ hx))) h.hc
  · have k1 := key a.vaultAuthPda (List.mem_append_left _ (inW _ (by simp)))
    have k2 : readPubkey _ (AccountView.keyPtr a.vault) = readPubkey s (AccountView.keyPtr a.vault) := key a.vault vm
    rw [k1, k2]
    exact h.pdaEq
  · rw [key a.vaultAuthPda (List.mem_append_left _ (inW _ (by simp)))]
    exact h.offCurve
  · rw [key a.percProg pm]
    exact h.link
  · obtain ⟨g1, g2, g3, g4, g5⟩ := h.geom
    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
    · rw [dl x hx]
      exact g1 x hx
    · have hx' : x ∈ WViews a mkts := by
        have hx2 := hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx2
        rcases hx2 with rfl | rfl | rfl
        · exact inW _ (by simp)
        · exact inW _ (by simp)
        · exact inW _ (by simp)
      rw [dl x hx']
      exact g2 x hx
    · rw [dl a.vaultPfl (inW _ (by simp))]
      exact g3
    · rw [dl a.destTok (inW _ (by simp))]
      exact g4
    · rw [dl a.dexVault (inW _ (by simp))]
      exact g5

/-- Explicit `5 × totalIm ≤ postEquity` (`capital + totalLockedMm`) condition for the post-CPI exit gate. -/
def FiveImGateWords (rd : Ptr → UInt64) (f : Ptr) : Prop :=
  5 * (rd (f + PflOff.totalIm)).toNat ≤
    (rd (f + PflOff.capital)).toNat + (rd (f + PflOff.totalLockedMm)).toNat ∧
  (rd (f + PflOff.capital)).toNat + (rd (f + PflOff.totalLockedMm)).toNat < 2 ^ 64

theorem FiveImGateWords.iff_gateWords {rd : Ptr → UInt64} {f : Ptr} :
    FiveImGateWords rd f ↔ GateWords rd f := by
  constructor
  · intro h
    refine ⟨Or.inr ?_, h.2⟩
    have hadd : (rd (f + PflOff.capital) + rd (f + PflOff.totalLockedMm)).toNat =
        (rd (f + PflOff.capital)).toNat + (rd (f + PflOff.totalLockedMm)).toNat :=
      u64_add_toNat_noWrap h.2
    refine exit_gate_of_five_mul ?_
    rw [hadd]
    exact h.1
  · intro h
    refine ⟨?_, h.2⟩
    have hadd : (rd (f + PflOff.capital) + rd (f + PflOff.totalLockedMm)).toNat =
        (rd (f + PflOff.capital)).toNat + (rd (f + PflOff.totalLockedMm)).toNat :=
      u64_add_toNat_noWrap h.2
    have e5 : (5 : UInt64).toNat = 5 := rfl
    rcases h.1 with hz | hle
    · rw [hz]
      simp
    · have hleNat := UInt64.le_iff_toNat_le.mp hle
      rw [UInt64.toNat_div, e5, hadd] at hleNat
      have := (Nat.le_div_iff_mul_le (by omega)).mp hleNat
      omega

theorem FiveImGateWords.toGateWords {rd : Ptr → UInt64} {f : Ptr} (h : FiveImGateWords rd f) :
    GateWords rd f :=
  FiveImGateWords.iff_gateWords.mp h

/-- Generalized payment premises for `7 + k` (`0 ≤ k ≤ 8`) CPI accounts at caller state `s`. -/
structure PayHypsTrail (a : Accs) (mkts : List AccountView) (s : SvmState) : Prop where
  hlen : mkts.length ≤ 8
  mem : ∀ x ∈ WHdrs a mkts, inAccMem x 88
  slots : ∀ x ∈ WViews a mkts, CallerAccount s x
  mems : CpiMemHTrail a mkts (s.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) s
  callerLen : s.callerProgramId.length = 32
  noBase : s.cpiBaselineMem = none
  avW : ∀ x ∈ WHdrs a mkts, CpiBufAuto.Avoids x 88 (Wall a)
  avF : ∀ x, CpiFoot s (WViews a mkts) x → ¬ inSpan a.receipt 240 x ∧ ¬ inSpan a.owner 88 x ∧
    ¬ inSpan (AccountView.dataPtr a.vault) PvOff.size x

/-- Generalized Core payment contract, stable under prefix-permitted memory (`Wall a`) and stack (`592`-byte)
    changes. -/
def PayContractTrail (a : Accs) (mkts : List AccountView) (pay : UInt64) (s : SvmState) : Prop :=
  ∀ P, MemStackOr s P (Wall a) → Plain s P → StackStep s P 592 →
    CoreVaultWithdrawTrailPaymentContract P a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg mkts pay

/-- Core payment contract with explicit `FiveImGateWords` (`5 × totalIm ≤ capital + totalLockedMm`). -/
def CoreVaultWithdrawTrailPaymentContract5x (s : SvmState)
    (percProg dex vaultPfl pda destTok mint dexVault tokProg : AccountView)
    (mkts : List AccountView) (amount : UInt64) : Prop :=
  ∀ u, u.txDataAllocated = s.txDataAllocated →
    CpiInvokeSpec s u (VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call percProg
      ⟨s.stackSp - 1208 + 1120, 9⟩
      (VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).entries
      (VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).views →
    memReadBytes u.mem ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u).dataPtr 9 =
      [IxOp.withdrawCollateral] ++ u64ToLeBytes amount →
    cpiPrivilegesValid u.mem ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u) = true →
    ∃ prop, cpiDataLensValid u.mem prop
        ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u)
        ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u).infos = true ∧
      s.cpiHandler u.mem ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u) = (0, prop) ∧
      (cpiModeOf u ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u) == .committed →
        cpiCommittedWritebackOk u.mem prop
          ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u) = true) ∧
      s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease u.mem prop
        ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u)
        ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u).infos ∧
      s.txDataAllocated + cpiTotalDataIncrease u.mem prop
        ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u)
        ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u).infos ≤ MAX_TX_DATA_ALLOC ∧
      memReadU64 prop (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) =
        memReadU64 u.mem (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) + amount ∧
      memReadU64 prop (AccountView.dataPtr dexVault + SPL_TOKEN_AMOUNT_OFF) =
        memReadU64 u.mem (AccountView.dataPtr dexVault + SPL_TOKEN_AMOUNT_OFF) - amount ∧
      (memReadU64 u.mem (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF)).toNat + amount.toNat < 2 ^ 64 ∧
      amount.toNat ≤ (memReadU64 u.mem (AccountView.dataPtr dexVault + SPL_TOKEN_AMOUNT_OFF)).toNat ∧
      FiveImGateWords (memReadU64 prop) (AccountView.dataPtr vaultPfl)

theorem CoreVaultWithdrawTrailPaymentContract5x.toContract {s : SvmState}
    {percProg dex vaultPfl pda destTok mint dexVault tokProg : AccountView}
    {mkts : List AccountView} {amount : UInt64}
    (h : CoreVaultWithdrawTrailPaymentContract5x s percProg dex vaultPfl pda destTok mint dexVault
      tokProg mkts amount) :
    CoreVaultWithdrawTrailPaymentContract s percProg dex vaultPfl pda destTok mint dexVault
      tokProg mkts amount := by
  intro u hu hinv hbytes hpriv
  obtain ⟨prop, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := h u hu hinv hbytes hpriv
  exact ⟨prop, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10.toGateWords⟩

/-- Caller-stable Core payment contract using explicit `5 × totalIm ≤ postEquity` postcondition. -/
def PayContractTrail5x (a : Accs) (mkts : List AccountView) (pay : UInt64) (s : SvmState) : Prop :=
  ∀ P, MemStackOr s P (Wall a) → Plain s P → StackStep s P 592 →
    CoreVaultWithdrawTrailPaymentContract5x P a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg mkts pay

theorem PayContractTrail5x.toPayContractTrail {a : Accs} {mkts : List AccountView} {pay : UInt64} {s : SvmState}
    (h : PayContractTrail5x a mkts pay s) : PayContractTrail a mkts pay s :=
  fun P f pl st => (h P f pl st).toContract

private theorem hwCpi_trail_eq (a : Accs) (pay : UInt64) (mkts : List AccountView) (u : SvmState)
    (hp : pay > 0) :
    hwCpi a pay (trailStartOf mkts) (UInt64.ofNat mkts.length) u =
      (cpiVaultTransfer7 a.percProg (u.stackSp - 56) IxOp.withdrawCollateral pay
        (AccountView.keyPtr a.vault) ((stk7 a u).readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) 1
        (trailStartOf mkts) (UInt64.ofNat mkts.length) >>= fun _ => hwGate a pay) (stk7 a u) := by
  unfold hwCpi
  simp only [hp, ↓reduceIte]
  rfl

theorem hwCpi_trail_run (a : Accs) (mkts : List AccountView) (pay : UInt64) (u : SvmState)
    (hp : pay > 0) (hlen : mkts.length ≤ 8) (room : StackRoom u 1300)
    (mem : ∀ x ∈ WHdrs a mkts, inAccMem x 88) (mV : inAccMem (AccountView.dataPtr a.vault) PvOff.size.toNat)
    (callerSlots : ∀ x ∈ WViews a mkts, CallerAccount u x)
    (H : CpiMemHTrail a mkts (u.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) u)
    (callerLen : u.callerProgramId.length = 32) (noBase : u.cpiBaselineMem = none)
    (C : ∀ P, MemStackOr u P (fun _ => False) → Plain u P → P.stackSp = u.stackSp - 56 →
      CoreVaultWithdrawTrailPaymentContract P a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts pay) :
    ∃ v, hwCpi a pay (trailStartOf mkts) (UInt64.ofNat mkts.length) u = .ok () v ∧
      splBalance v a.destTok = splBalance u a.destTok + pay ∧
      splBalance v a.dexVault = splBalance u a.dexVault - pay ∧
      (splBalance u a.destTok).toNat + pay.toNat < 2 ^ 64 ∧
      pay.toNat ≤ (splBalance u a.dexVault).toNat ∧
      GateWords v.readU64 (AccountView.dataPtr a.vaultPfl) ∧
      FiveImGateWords v.readU64 (AccountView.dataPtr a.vaultPfl) ∧
      MemStackOr u v (CpiFoot u (WViews a mkts)) ∧
      ∃ P t, MemStackOr u P (fun _ => False) ∧ Plain u P ∧ P.stackSp = u.stackSp - 56 ∧
        t.txDataAllocated = P.txDataAllocated ∧
        memReadBytes t.mem ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
          a.dexVault a.tokProg mkts).call.inv t).dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes pay ∧
        CpiForwardSpec P t v (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
          a.dexVault a.tokProg mkts).call a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
          (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
          (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).views 1208 := by
  have r56 : StackRoom u 56 := room.mono (by omega)
  have fr := stk7_frame a u r56
  have hm : ∀ x ∈ WHdrs a mkts, CpiBufAuto.Avoids x 88 (fun _ => False) := fun _ _ _ _ h => h
  have bumpEq : (stk7 a u).readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump) =
      u.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump) :=
    CpiBufAuto.readU8_outside_writes fr (inAccMem_sub mV (off := PvOff.pdaBump) (w := 1) (by decide))
      (fun _ _ h => h)
  have HP : CpiMemHTrail a mkts ((stk7 a u).readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) (stk7 a u) := by
    rw [bumpEq]
    exact H.frame fr (stk7_plain a u) mem hm
  have e56 : (56 : UInt64).toNat = 56 := rfl
  have hs : (u.stackSp - 56).toNat = u.stackSp.toNat - 56 := u64_sub_toNat_noWrap (a := u.stackSp) (b := 56) (by
    have h1 := room.1
    omega)
  have vkm := CpiBufAuto.inAccMem_hdr_key (mem a.vault (by simp [WHdrs]))
  have prm : inAccMem a.percProg 88 := mem a.percProg (by simp [WHdrs])
  have inW : ∀ x ∈ [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg],
      x ∈ WViews a mkts := fun x hx => List.mem_append_left _ hx
  have slotsS : ∀ x ∈ WViews a mkts, CallerAccount (stk7 a u) x := fun x hx => by
    have hsx := callerSlots x hx
    obtain ⟨m, sp, hsp⟩ := stk7_plain a u
    unfold CallerAccount at hsx ⊢
    rw [hsp]
    exact hsx
  obtain ⟨sPost, hrun, b1, b2, b1nw, b2nw, gw, fp, trace⟩ :=
    cpiVaultTransfer7_trail_committed_exists (s := stk7 a u) (accs7 := u.stackSp - 56)
      (vk := AccountView.keyPtr a.vault) (amount := pay) (mkts := mkts)
      (stk7_table a u r56) hlen ⟨by
        show 1208 ≤ (u.stackSp - 56).toNat
        have h1 := room.1
        omega, by
        show (u.stackSp - 56).toNat ≤ STACK_MEM_HI.toNat
        have h2 := room.2
        omega⟩ (by
        show (1208 : UInt64) < u.stackSp - 56
        refine UInt64.lt_iff_toNat_lt.mpr ?_
        have e : (1208 : UInt64).toNat = 1208 := rfl
        have h1 := room.1
        omega)
      (fun x hx => mem x (List.mem_append_left _ hx)) prm slotsS HP.nodup HP.wDex HP.wPfl HP.wDest HP.wDexV
      HP.hnd HP.hc vkm.1 (by
        have h2 := vkm.2
        omega) callerLen HP.pdaEq HP.offCurve noBase HP.link HP.geom
      (C _ fr (stk7_plain a u) rfl)
  have dl : ∀ x ∈ WViews a mkts,
      (stk7 a u).readU64 (x + ABI.accDataLenOffset) = u.readU64 (x + ABI.accDataLenOffset) := fun x hx =>
    CpiBufAuto.readU64_outside_writes fr (CpiBufAuto.inAccMem_hdr_dataLen (mem x (List.mem_append_left _ hx)))
      fun _ _ h => h
  have sd : splBalance (stk7 a u) a.destTok = splBalance u a.destTok :=
    CpiBufAuto.readU64_outside_writes fr (bal_mem (mem _ (List.mem_append_left _ (inW _ (by simp))))
      (H.geom.span a.destTok (inW _ (by simp))) H.geom.dFit) fun _ _ h => h
  have sv : splBalance (stk7 a u) a.dexVault = splBalance u a.dexVault :=
    CpiBufAuto.readU64_outside_writes fr (bal_mem (mem _ (List.mem_append_left _ (inW _ (by simp))))
      (H.geom.span a.dexVault (inW _ (by simp))) H.geom.vFit) fun _ _ h => h
  refine ⟨sPost, ?_, by rw [b1, sd], by rw [b2, sv], sd ▸ b1nw, sv ▸ b2nw, gw,
    FiveImGateWords.iff_gateWords.mpr gw, ?_, ?_⟩
  · rw [hwCpi_trail_eq a pay mkts u hp]
    exact (bind_ok_iff ..).mpr ⟨(), sPost, hrun, hwGate_pos a pay sPost gw⟩
  · refine (fr.trans fp).weaken fun x hx => ?_
    rcases hx with h | ⟨y, hy, h1, h2⟩
    · exact h.elim
    · refine ⟨y, hy, h1, ?_⟩
      rw [← dl y hy]
      exact h2

  · obtain ⟨t, allocated, bytes, spec⟩ := trace
    exact ⟨stk7 a u, t, fr, stk7_plain a u, rfl, allocated, bytes, spec⟩

/-- Post-state of generalized `PercolatorVault.handleWithdrawVault` covering queued receipt updates,
    `totalPendingShares` decrement, non-wrapping token transfers, and positive-payout `5 × IM` exit gate. -/
def WithdrawPostFull (a : Accs) (ix : LeanSVM.ByteSlice) (s v : SvmState) (F : Ptr → Prop) : Prop :=
  MemStackOr s v F ∧
  v.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) =
    s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
  v.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
    s.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
      (if s.readU64 (ix.ptr + 1) ≥ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
        then s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
        else s.readU64 (ix.ptr + 1)) ∧
  RecQueueFacts a (s.readU64 (ix.ptr + 1)) (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares)) s v ∧
  splBalance v a.destTok = splBalance s a.destTok + payoutOfFull a ix s ∧
  splBalance v a.dexVault = splBalance s a.dexVault - payoutOfFull a ix s ∧
  (splBalance v a.destTok).toNat = (splBalance s a.destTok).toNat + (payoutOfFull a ix s).toNat ∧
  (splBalance v a.dexVault).toNat + (payoutOfFull a ix s).toNat = (splBalance s a.dexVault).toNat ∧
  (0 < (payoutOfFull a ix s).toNat →
    GateWords v.readU64 (AccountView.dataPtr a.vaultPfl) ∧
    FiveImGateWords v.readU64 (AccountView.dataPtr a.vaultPfl))

theorem payoutOf_toNat_full (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) (h : B1HypFull a ix s) :
    (payoutOf a ix s).toNat = floorMulDiv (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat
      (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat := by
  have hb' := h.hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hb'
  have le : (s.readU64 (ix.ptr + 1)).toNat ≤ (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat :=
    UInt64.le_iff_toNat_le.mp (UInt64.le_trans h2 h3)
  have bd := Nat.lt_of_le_of_lt (floorMulDiv_le_right (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat _ le)
    (UInt64.toNat_lt (capOf a s))
  unfold payoutOf
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bd]

theorem payoutOfFull_le_live (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) :
    (payoutOfFull a ix s).toNat ≤ (payoutOf a ix s).toNat := by
  unfold payoutOfFull expectedPayoutOf
  rw [livePayoutOf_eq_payoutOf]
  split
  · exact Nat.le_refl _
  · dsimp only
    split
    · exact Nat.le_refl _
    · rename_i _ hnot
      exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hnot))

theorem avBump_wall {a : Accs} {ix : LeanSVM.ByteSlice} (lay : Lay a ix) :
    CpiBufAuto.Avoids (AccountView.dataPtr a.vault + PvOff.pdaBump) 1 (Wall a) := by
  obtain ⟨-, mV, mR, mHr, mHo, -, -, -, -, -, -, dVR, dVO, -⟩ := lay
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := vnums
  have o4 : PvOff.pdaBump.toNat = 4 := by decide
  have o5 : PvOff.pdaBump.toNat + 1 ≤ PvOff.size.toNat := by decide
  intro x hx hw
  have aB := mV.add_toNat (off := PvOff.pdaBump) (by omega)
  have aT := mV.add_toNat (off := PvOff.totalShares) (by omega)
  have aP := mV.add_toNat (off := PvOff.totalPendingShares) (by omega)
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e88 : (88 : UInt64).toNat = 88 := rfl
  have e240 : (240 : UInt64).toNat = 240 := rfl
  unfold inSpan at hx
  unfold Wall Wb1 Wb2 at hw
  rcases hw with ((h | h) | h) | h
  · unfold spansDisjoint at dVR
    unfold inSpan at h
    omega
  · unfold spansDisjoint at dVO
    unfold inSpan at h
    omega
  · unfold inSpan at h
    omega
  · unfold inSpan at h
    omega

/-- Generalized positive-payout withdrawal theorem (`0 ≤ k ≤ 8` markets, immediate or matured queue). -/
theorem handleWithdrawVault_full_pos_exists {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s) (hpos : 0 < (payoutOfFull a ix s).toNat)
    (BH : BalHyps a) (PH : PayHypsTrail a mkts s) (C : PayContractTrail a mkts (payoutOfFull a ix s) s) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x) := by
  have pt := payoutOf_toNat_full a ix s h
  have lay := layT.toLay
  refine handleWithdrawVault_full_cps input a mkts ix progId s safe hdr (room.mono (by omega)) align layT nh fh h qh
    (P := fun v => WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x))
    fun live u hlive pc hp => ?_
  have hrl : live = payoutOf a ix s := UInt64.toNat_inj.mp (hlive.trans pt.symm)
  subst hrl
  have hep : expectedPayoutOf a ix (payoutOf a ix s) s = payoutOfFull a ix s := by
    unfold payoutOfFull
    rw [livePayoutOf_eq_payoutOf]
  rw [hep]
  have rpos : payoutOfFull a ix s > 0 := by
    refine UInt64.lt_iff_toNat_lt.mpr ?_
    have e0 : (0 : UInt64).toNat = 0 := rfl
    omega
  obtain ⟨m0, sp0, e0⟩ := pc.plain
  have c1 : u.callerProgramId = s.callerProgramId := by rw [e0]
  have c2 : u.callerSlotPrivileges = s.callerSlotPrivileges := by rw [e0]
  have c3 : u.cpiBaselineMem = s.cpiBaselineMem := by rw [e0]
  have roomU : StackRoom u 1300 := pc.step.room_after (room.mono (by omega))
  have slotsU : ∀ x ∈ WViews a mkts, CallerAccount u x := fun x hx => by
    have := PH.slots x hx
    unfold CallerAccount at this ⊢
    rw [c2]
    exact this
  have bumpEq : u.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump) =
      s.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump) :=
    CpiBufAuto.readU8_outside_writes pc.frame (inAccMem_sub lay.mV (off := PvOff.pdaBump) (w := 1) (by decide))
      (avBump_wall lay)
  have HU : CpiMemHTrail a mkts (u.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) u := by
    rw [bumpEq]
    exact PH.mems.frame pc.frame pc.plain PH.mem PH.avW
  have sub56 : ∀ P : SvmState, P.stackSp = u.stackSp - 56 → StackStep u P 56 := fun P sp => by
    have e56 : (56 : UInt64).toNat = 56 := rfl
    have hs : (u.stackSp - 56).toNat = u.stackSp.toNat - 56 :=
      u64_sub_toNat_noWrap (a := u.stackSp) (b := 56) (by
        have h1 := roomU.1
        omega)
    unfold StackStep
    rw [sp, hs]
    have h1 := roomU.1
    omega
  have avFu : ∀ x, CpiFoot u (WViews a mkts) x → ¬ inSpan a.receipt 240 x ∧ ¬ inSpan a.owner 88 x ∧
      ¬ inSpan (AccountView.dataPtr a.vault) PvOff.size x := fun x hx =>
    PH.avF x (foot_frame pc.frame (fun y hy => PH.mem y (List.mem_append_left _ hy))
      (fun y hy => PH.avW y (List.mem_append_left _ hy)) hx)
  have avR : CpiBufAuto.Avoids a.receipt 240 (CpiFoot u (WViews a mkts)) := fun x hx hw => (avFu x hw).1 hx
  have avO : CpiBufAuto.Avoids a.owner 88 (CpiFoot u (WViews a mkts)) := fun x hx hw => (avFu x hw).2.1 hx
  have avV : CpiBufAuto.Avoids (AccountView.dataPtr a.vault) PvOff.size (CpiFoot u (WViews a mkts)) :=
    fun x hx hw => (avFu x hw).2.2 hx
  obtain ⟨v, hv, b1, b2, b1nw, b2nw, gw, f5, ft, _⟩ := hwCpi_trail_run a mkts (payoutOfFull a ix s) u rpos PH.hlen
    roomU PH.mem lay.mV slotsU HU (by
      rw [c1]
      exact PH.callerLen) (by
      rw [c3]
      exact PH.noBase) (fun P f pl sp => by
      have f1 : MemStackOr s P (Wall a) := (pc.frame.trans f).weaken fun x hx => hx.elim id False.elim
      have st : StackStep s P 592 := (pc.step.trans (sub56 P sp)).mono (by omega)
      exact C P f1 (pc.plain.trans pl) st)
  have bd : splBalance u a.destTok = splBalance s a.destTok :=
    CpiBufAuto.readU64_outside_writes pc.frame BH.mDest BH.avDest
  have bv : splBalance u a.dexVault = splBalance s a.dexVault :=
    CpiBufAuto.readU64_outside_writes pc.frame BH.mDexV BH.avDexV
  have h1nw : (splBalance s a.destTok).toNat + (payoutOfFull a ix s).toNat < 2 ^ 64 := by
    rw [← bd]
    exact b1nw
  have h2nw : (payoutOfFull a ix s).toNat ≤ (splBalance s a.dexVault).toNat := by
    rw [← bv]
    exact b2nw
  have wV : ∀ {off len : UInt64}, off.toNat + len.toNat ≤ PvOff.size.toNat →
      CpiBufAuto.Avoids (AccountView.dataPtr a.vault + off) len (CpiFoot u (WViews a mkts)) := fun {off len} ho => by
    have a2 := lay.mV.add_toNat (off := off) (by omega)
    exact av_sub avV (by omega) (by omega)
  refine ⟨v, hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨gw, f5⟩⟩
  · refine (pc.frame.trans ft).weaken fun x hx => hx.elim Or.inl fun hf => Or.inr ?_
    exact foot_frame pc.frame (fun y hy => PH.mem y (List.mem_append_left _ hy))
      (fun y hy => PH.avW y (List.mem_append_left _ hy)) hf
  · rw [CpiBufAuto.readU64_outside_writes ft (CpiBufAuto.inAccMem_sub lay.mV (off := PvOff.totalShares) (w := 8)
      (by decide)) (wV (by decide))]
    exact pc.tot
  · rw [CpiBufAuto.readU64_outside_writes ft (CpiBufAuto.inAccMem_sub lay.mV (off := PvOff.totalPendingShares)
      (w := 8) (by decide)) (wV (by decide))]
    exact hp
  · exact pc.rqf.frame ft lay.mR lay.mHr lay.mHo avR avO
  · rw [b1, bd]
  · rw [b2, bv]
  · rw [b1, bd, UInt64.toNat_add, Nat.mod_eq_of_lt h1nw]
  · rw [b2, bv, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h2nw), Nat.sub_add_cancel h2nw]

/-- Unified constructive theorem for `PercolatorVault.handleWithdrawVault` across both zero and positive
    payouts, `0 ≤ k ≤ 8` trailing market accounts, and immediate (`delay = 0`) or matured queued (`delay > 0`)
    withdrawals. -/
theorem handleWithdrawVault_full_exists {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (C : 0 < (payoutOfFull a ix s).toNat → PayContractTrail a mkts (payoutOfFull a ix s) s) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x) := by
  by_cases hz : (payoutOfFull a ix s).toNat = 0
  · have pt := payoutOf_toNat_full a ix s h
    have lay := layT.toLay
    refine handleWithdrawVault_full_cps input a mkts ix progId s safe hdr (room.mono (by omega)) align layT nh fh h qh
      (P := fun v => WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x))
      fun live u hlive pc hp => ?_
    have hrl : live = payoutOf a ix s := UInt64.toNat_inj.mp (hlive.trans pt.symm)
    subst hrl
    have hep : expectedPayoutOf a ix (payoutOf a ix s) s = payoutOfFull a ix s := by
      unfold payoutOfFull
      rw [livePayoutOf_eq_payoutOf]
    have p0 : payoutOfFull a ix s = 0 := UInt64.toNat_inj.mp hz
    rw [hep, p0]
    have bd : splBalance u a.destTok = splBalance s a.destTok :=
      CpiBufAuto.readU64_outside_writes pc.frame BH.mDest BH.avDest
    have bv : splBalance u a.dexVault = splBalance s a.dexVault :=
      CpiBufAuto.readU64_outside_writes pc.frame BH.mDexV BH.avDexV
    refine ⟨u, cpi_zero a (trailStartOf mkts) (UInt64.ofNat mkts.length) u (fit_wall a ix lay s u pc.frame h.fit),
      pc.frame.weaken fun x hx => Or.inl hx, pc.tot, hp, pc.rqf, ?_, ?_, ?_, ?_, fun hlt => absurd hlt (by omega)⟩
    · rw [bd, p0, UInt64.add_zero]
    · rw [bv, p0, UInt64.sub_zero]
    · rw [bd, hz, Nat.add_zero]
    · rw [bv, hz, Nat.add_zero]
  · have hpos : 0 < (payoutOfFull a ix s).toNat := Nat.pos_of_ne_zero hz
    exact handleWithdrawVault_full_pos_exists input a mkts ix progId s safe hdr room align layT nh fh h qh hpos BH
      (PH hpos) (C hpos)

/-- Path 1 (Step 2): constructive matured-queue `PercolatorVault.handleWithdrawVault` when `withdrawDelaySlots > 0`
    and `s.slot ≥ receipt.withdrawUnlockSlot`: pays `min (live, floor (burn * exitCapPayout / pending))`,
    decrements `vault.totalShares` & `vault.totalPendingShares` & `receipt.pendingWithdrawShares`, and clears the
    exit queue when `burn = pendingWithdrawShares`. -/
theorem handleWithdrawVault_delayed_exists {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hDelay : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (hPendPos : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (hBurnLe : s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (hMatured : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (C : 0 < (payoutOfFull a ix s).toNat → PayContractTrail a mkts (payoutOfFull a ix s) s) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x) ∧
      payoutOfFull a ix s =
        (let live := payoutOf a ix s
         let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat)
         if live ≤ capLim then live else capLim) ∧
      (s.readU64 (ix.ptr + 1) = s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) →
        payoutOfFull a ix s =
          (let live := payoutOf a ix s
           let exitCap := s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)
           if live ≤ exitCap then live else exitCap) ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) := by
  have qh : QueueHyp a ix s.slot s := ⟨fun _ => hPendPos, fun _ => hBurnLe, fun _ => hMatured⟩
  obtain ⟨v, hv, wp⟩ := handleWithdrawVault_full_exists input a mkts ix progId s safe hdr room align layT
    nh fh h qh BH PH C
  refine ⟨v, hv, wp, payoutOfFull_delayed_eq a ix s hDelay, fun hfull => ?_⟩
  refine ⟨payoutOfFull_delayed_full_drain a ix s hDelay hPendPos hfull, ?_⟩
  by_cases hz : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) - s.readU64 (ix.ptr + 1) = 0
  · exact wp.2.2.2.1.2.1 hz
  · exact (wp.2.2.2.1.2.2 hz).1 hPendPos (hfull ▸ UInt64.le_refl _)

private theorem readU64_eq_of_readU8_span {s s' : SvmState} {p1 p2 : Ptr} {sz off : UInt64}
    (m1 : inAccMem p1 sz.toNat) (_m2 : inAccMem p2 sz.toNat) (ho : off.toNat + 8 ≤ sz.toNat)
    (hByte : ∀ o : UInt64, o.toNat < sz.toNat → s'.readU8 (p2 + o) = s.readU8 (p1 + o)) :
    s'.readU64 (p2 + off) = s.readU64 (p1 + off) := by
  have hm1a := m1.1
  have hm1b := m1.2
  have hlo : 0 < ACC_MEM_LO.toNat := by decide
  have hsz : sz.toNat < 2 ^ 64 := by omega
  have hb : ∀ k : UInt64, k.toNat < 8 → s'.mem (p2 + off + k) = s.mem (p1 + off + k) := fun k hk => by
    have e8 : (8 : UInt64).toNat = 8 := rfl
    have hok : (off + k).toNat = off.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    have he := hByte (off + k) (by
      rw [hok]
      omega)
    unfold SvmState.readU8 at he
    rwa [u64_add_assoc, u64_add_assoc]
  have h0 := hb 0 (by decide)
  have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide)
  have h3 := hb 3 (by decide)
  have h4 := hb 4 (by decide)
  have h5 := hb 5 (by decide)
  have h6 := hb 6 (by decide)
  have h7 := hb 7 (by decide)
  simp only [u64_add_0] at h0
  have e41 : ∀ p : Ptr, p + 4 + 1 = p + 5 := fun p => by
    rw [u64_add_assoc]
    rfl
  have e42 : ∀ p : Ptr, p + 4 + 2 = p + 6 := fun p => by
    rw [u64_add_assoc]
    rfl
  have e43 : ∀ p : Ptr, p + 4 + 3 = p + 7 := fun p => by
    rw [u64_add_assoc]
    rfl
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, h1, h2, h3, h4, e41 (p2 + off), e41 (p1 + off), h5, e42 (p2 + off), e42 (p1 + off),
    h6, e43 (p2 + off), e43 (p1 + off), h7]

/-- Cross-transaction Agave account continuity between post-`RequestWithdrawVault` state `s1` (on `r`)
    and pre-`WithdrawVault` state `s1'` (on freshly serialized transaction accounts `a`): preserves both
    account keys and every data byte of `vault` (`304 B`) and `receipt` (`152 B`). -/
structure CrossTxAccountSync (r : ReqAccs) (a : Accs) (s1 s1' : SvmState) : Prop where
  vaultKey : readPubkey s1' (AccountView.keyPtr a.vault) = readPubkey s1 (AccountView.keyPtr r.vault)
  receiptKey : readPubkey s1' (AccountView.keyPtr a.receipt) = readPubkey s1 (AccountView.keyPtr r.receipt)
  vaultBytes : ∀ off : UInt64, off.toNat < PvOff.size.toNat →
    s1'.readU8 (AccountView.dataPtr a.vault + off) = s1.readU8 (AccountView.dataPtr r.vault + off)
  receiptBytes : ∀ off : UInt64, off.toNat < PvRecOff.size.toNat →
    s1'.readU8 (AccountView.dataPtr a.receipt + off) = s1.readU8 (AccountView.dataPtr r.receipt + off)

theorem CrossTxAccountSync.vaultU64 {r : ReqAccs} {a : Accs} {s1 s1' : SvmState}
    (sync : CrossTxAccountSync r a s1 s1')
    (m1 : inAccMem (AccountView.dataPtr r.vault) PvOff.size.toNat)
    (m2 : inAccMem (AccountView.dataPtr a.vault) PvOff.size.toNat)
    (off : UInt64) (ho : off.toNat + 8 ≤ PvOff.size.toNat) :
    s1'.readU64 (AccountView.dataPtr a.vault + off) = s1.readU64 (AccountView.dataPtr r.vault + off) :=
  readU64_eq_of_readU8_span m1 m2 ho sync.vaultBytes

theorem CrossTxAccountSync.receiptU64 {r : ReqAccs} {a : Accs} {s1 s1' : SvmState}
    (sync : CrossTxAccountSync r a s1 s1')
    (m1 : inAccMem (AccountView.dataPtr r.receipt) PvRecOff.size.toNat)
    (m2 : inAccMem (AccountView.dataPtr a.receipt) PvRecOff.size.toNat)
    (off : UInt64) (ho : off.toNat + 8 ≤ PvRecOff.size.toNat) :
    s1'.readU64 (AccountView.dataPtr a.receipt + off) = s1.readU64 (AccountView.dataPtr r.receipt + off) :=
  readU64_eq_of_readU8_span m1 m2 ho sync.receiptBytes

private theorem reqPost_vaultU64_lo {r : ReqAccs} {ix : LeanSVM.ByteSlice} {mkts : List AccountView}
    {s0 s1 : SvmState} (rp : ReqPost r ix s0 s1) (layR : ReqLay r ix mkts)
    (off : UInt64) (ho : off.toNat + 8 ≤ 296) :
    s1.readU64 (AccountView.dataPtr r.vault + off) = s0.readU64 (AccountView.dataPtr r.vault + off) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := vnums
  refine CpiBufAuto.readU64_outside_writes rp.1 (inAccMem_sub layR.mV (off := off) (w := 8) (by omega))
    fun x hx hw => ?_
  have aOff := layR.mV.add_toNat (off := off) (by omega)
  have aV := layR.mV.add_toNat (off := PvOff.totalPendingShares) (by omega)
  have aR := layR.mR.add_toNat (off := 88) (by decide)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e64 : (64 : UInt64).toNat = 64 := rfl
  have e88 : (88 : UInt64).toNat = 88 := rfl
  have e152 : PvRecOff.size.toNat = 152 := by decide
  have dVR := layR.dVR
  unfold spansDisjoint at dVR
  unfold inSpan at hx
  unfold ReqWall at hw
  rcases hw with hw | hw
  · unfold inSpan at hw
    omega
  · unfold inSpan at hw
    omega

private theorem reqPost_receiptU64_lo {r : ReqAccs} {ix : LeanSVM.ByteSlice} {mkts : List AccountView}
    {s0 s1 : SvmState} (rp : ReqPost r ix s0 s1) (layR : ReqLay r ix mkts)
    (off : UInt64) (ho : off.toNat + 8 ≤ 88) :
    s1.readU64 (AccountView.dataPtr r.receipt + off) = s0.readU64 (AccountView.dataPtr r.receipt + off) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := vnums
  have e152 : PvRecOff.size.toNat = 152 := by decide
  refine CpiBufAuto.readU64_outside_writes rp.1 (inAccMem_sub layR.mR (off := off) (w := 8) (by omega))
    fun x hx hw => ?_
  have aOff := layR.mR.add_toNat (off := off) (by omega)
  have aV := layR.mV.add_toNat (off := PvOff.totalPendingShares) (by omega)
  have aR := layR.mR.add_toNat (off := 88) (by decide)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e64 : (64 : UInt64).toNat = 64 := rfl
  have e88 : (88 : UInt64).toNat = 88 := rfl
  have dVR := layR.dVR
  unfold spansDisjoint at dVR
  unfold inSpan at hx
  unfold ReqWall at hw
  rcases hw with hw | hw
  · unfold inSpan at hw
    omega
  · unfold inSpan at hw
    omega

/-- Path 1 (Full cross-tx 2-step composition for `0 ≤ k ≤ 8` markets): constructive `RequestWithdrawVault`
    at `s0` (`withdrawDelaySlots > 0`) on tx buffer `inputR`, cross-tx Agave account-database continuity
    (`CrossTxAccountSync r a s1 s1'`) into freshly serialized matured tx state `s1'` (`inputW`,
    `s1'.slot ≥ s0.slot + withdrawDelaySlots`), and constructive `WithdrawVault` at `s1'` paying
    `min (live, floor (burn * exitCapAtReq / reqShares))`, clearing the queue and restoring
    `vault.totalPendingShares` when `burn = reqShares`. -/
theorem vault_delayed_request_and_withdraw_succeeds {nAccounts : UInt64}
    (inputR inputW : Ptr) (r : ReqAccs) (a : Accs) (mktsR mktsW : List AccountView)
    (ixR ixW : LeanSVM.ByteSlice) (progIdR progIdW : Ptr) (s0 s1' : SvmState)
    (hDelay : s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) > 0)
    (hdrR : ReqHdr (11 - 6 + UInt64.ofNat mktsR.length) inputR r ixR progIdR s0)
    (roomR : StackRoom s0 400) (alignR : s0.stackSp.toNat % 8 = 0)
    (layR : ReqLay r ixR mktsR) (rh : ReqHyp r ixR s0)
    (fhR : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mktsR s0.slot 2 s0)
    (hMatured : s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) ≤ s1'.slot)
    (hBurnLeReq : s1'.readU64 (ixW.ptr + 1) ≤ s0.readU64 (ixR.ptr + 1))
    (hSync : ∀ s1, handleRequestWithdrawVault inputR s0 = .ok () s1 → ReqPost r ixR s0 s1 →
      CrossTxAccountSync r a s1 s1')
    (safe : WithdrawSafety a mktsW nAccounts s1')
    (hdrW : HdrN nAccounts inputW a ixW progIdW s1')
    (roomW : StackRoom s1' 2000) (alignW : s1'.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ixW mktsW) (nhW : NavHyp a ixW s1'.slot s1')
    (fhW : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mktsW s1'.slot 0 s1')
    (hB1W : B1HypFull a ixW s1') (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ixW s1').toNat → PayHypsTrail a mktsW s1')
    (C : 0 < (payoutOfFull a ixW s1').toNat → PayContractTrail a mktsW (payoutOfFull a ixW s1') s1') :
    ∃ s1 v,
      handleRequestWithdrawVault inputR s0 = .ok () s1 ∧
      ReqPost r ixR s0 s1 ∧
      CrossTxAccountSync r a s1 s1' ∧
      handleWithdrawVault inputW s1' = .ok () v ∧
      WithdrawPostFull a ixW s1' v (fun x => Wall a x ∨ CpiFoot s1' (WViews a mktsW) x) ∧
      payoutOfFull a ixW s1' =
        (let reqShares := s0.readU64 (ixR.ptr + 1)
         let capAtReq := UInt64.ofNat (floorMulDiv reqShares.toNat
           (s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.capital) +
             s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.totalLockedMm)).toNat
           (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat)
         let live := payoutOf a ixW s1'
         let capLim := UInt64.ofNat (floorMulDiv (s1'.readU64 (ixW.ptr + 1)).toNat capAtReq.toNat reqShares.toNat)
         if live ≤ capLim then live else capLim) ∧
      (s1'.readU64 (ixW.ptr + 1) = s0.readU64 (ixR.ptr + 1) →
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0 ∧
        v.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
          s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares)) := by
  obtain ⟨s1, hs1, rp⟩ := handleRequestWithdrawVault_delayed_exists inputR r mktsR ixR progIdR s0
    hDelay hdrR roomR alignR layR rh fhR
  have sync := hSync s1 hs1 rp
  have kDel : s1'.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) =
      s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) :=
    (sync.vaultU64 layR.mV layT.toLay.mV PvOff.withdrawDelaySlots (by decide)).trans
      (reqPost_vaultU64_lo rp layR PvOff.withdrawDelaySlots (by decide))
  have kPend := sync.receiptU64 layR.mR layT.toLay.mR PvRecOff.pendingWithdrawShares (by decide)
  have kUnl := sync.receiptU64 layR.mR layT.toLay.mR PvRecOff.withdrawUnlockSlot (by decide)
  have kCap := sync.receiptU64 layR.mR layT.toLay.mR PvRecOff.exitCapPayout (by decide)
  have kTotPend := sync.vaultU64 layR.mV layT.toLay.mV PvOff.totalPendingShares (by decide)
  have hReqPos : s0.readU64 (ixR.ptr + 1) > 0 := by
    have g17 := hdrR.g17
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g17
    exact g17.1.1.1
  have hDelay' : s1'.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0 := by
    rw [kDel]
    exact hDelay
  have hPend' : s1'.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) =
      s0.readU64 (ixR.ptr + 1) :=
    kPend.trans rp.2.2.1
  have hPendPos' : s1'.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0 := by
    rw [hPend']
    exact hReqPos
  have hBurnLe' : s1'.readU64 (ixW.ptr + 1) ≤
      s1'.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) := by
    rw [hPend']
    exact hBurnLeReq
  have hMatured' : s1'.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s1'.slot := by
    rw [kUnl, rp.2.2.2.1]
    exact hMatured
  obtain ⟨v, hv, wp, hpay, hclr⟩ := handleWithdrawVault_delayed_exists inputW a mktsW ixW progIdW s1'
    hDelay' hPendPos' hBurnLe' hMatured' safe hdrW roomW alignW layT nhW fhW hB1W BH PH C
  refine ⟨s1, v, hs1, rp, sync, hv, wp, ?_, fun hfull => ?_⟩
  · rw [hpay, hPend', kCap, rp.2.2.2.2.2.1]
  · have hfull' : s1'.readU64 (ixW.ptr + 1) =
        s1'.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) := by
      rw [hPend']
      exact hfull
    obtain ⟨-, c1, c2, c3, c4⟩ := hclr hfull'
    refine ⟨c1, c2, c3, c4, ?_⟩
    have htp := wp.2.2.1
    rw [hfull', if_t (UInt64.le_refl _), hPend', kTotPend, rp.2.2.2.2.2.2] at htp
    rw [htp]
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by
      rw [u64_add_toNat_noWrap rh.fitPend]
      omega), u64_add_toNat_noWrap rh.fitPend]
    omega

/-- Path 1 (Positive-payout cross-tx composition): executes `RequestWithdrawVault` on `s0` (`inputR`,
    `withdrawDelaySlots > 0`), syncs post-request `vault` (`304 B`) and `receipt` (`152 B`) account bytes and
    keys into a freshly serialized matured tx buffer `s1'` (`inputW`, `s1'.slot ≥ s0.slot + delay`), derives
    `NavHyp`, `QueueHyp`, and share-burn invariants automatically from `s0` + `CrossTxAccountSync`, and executes
    `WithdrawVault` with `0 < payoutOfFull a ixW s1'`, debiting `dexVault`, crediting `destTok`, enforcing the
    `5 × IM` gate, and restoring queue & `vault.totalPendingShares` on full drain. -/
theorem vault_delayed_request_and_withdraw_pos_cross_tx {nAccounts : UInt64}
    (inputR inputW : Ptr) (r : ReqAccs) (a : Accs) (mktsR mktsW : List AccountView)
    (ixR ixW : LeanSVM.ByteSlice) (progIdR progIdW : Ptr) (s0 s1' : SvmState)
    (hDelay : s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) > 0)
    (hdrR : ReqHdr (11 - 6 + UInt64.ofNat mktsR.length) inputR r ixR progIdR s0)
    (roomR : StackRoom s0 400) (alignR : s0.stackSp.toNat % 8 = 0)
    (layR : ReqLay r ixR mktsR) (rh : ReqHyp r ixR s0)
    (fhR : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mktsR s0.slot 2 s0)
    (hMatured : s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) ≤ s1'.slot)
    (hSync : ∀ s1, handleRequestWithdrawVault inputR s0 = .ok () s1 → ReqPost r ixR s0 s1 →
      CrossTxAccountSync r a s1 s1')
    (safe : WithdrawSafety a mktsW nAccounts s1')
    (hdrW : HdrN nAccounts inputW a ixW progIdW s1')
    (roomW : StackRoom s1' 2000) (alignW : s1'.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ixW mktsW)
    (fhW : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mktsW s1'.slot 0 s1')
    (hBurnPos : 0 < s1'.readU64 (ixW.ptr + 1))
    (hBurnLeReq : s1'.readU64 (ixW.ptr + 1) ≤ s0.readU64 (ixR.ptr + 1))
    (fitU0 : (s0.readU64 (AccountView.dataPtr r.receipt + PvRecOff.lastDepositSlot)).toNat +
      (s0.readU64 (AccountView.dataPtr r.vault + PvOff.lockupSlots)).toNat < 2 ^ 64)
    (lock1 : decide (s1'.slot ≥ s0.readU64 (AccountView.dataPtr r.receipt + PvRecOff.lastDepositSlot) +
      s0.readU64 (AccountView.dataPtr r.vault + PvOff.lockupSlots)) = true)
    (pre1 : (s1'.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) == 0 ||
      decide (s1'.slot > s0.readU64 (AccountView.dataPtr r.receipt + PvRecOff.lastDepositSlot))) = true)
    (fitLam : s1'.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) - s1'.readU64 (ixW.ptr + 1) = 0 →
      (s1'.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (s1'.readU64 (a.receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (hPosPay : 0 < (payoutOfFull a ixW s1').toNat)
    (BH : BalHyps a) (PH : PayHypsTrail a mktsW s1')
    (C : PayContractTrail a mktsW (payoutOfFull a ixW s1') s1') :
    ∃ s1 v,
      handleRequestWithdrawVault inputR s0 = .ok () s1 ∧
      ReqPost r ixR s0 s1 ∧
      CrossTxAccountSync r a s1 s1' ∧
      handleWithdrawVault inputW s1' = .ok () v ∧
      WithdrawPostFull a ixW s1' v (fun x => Wall a x ∨ CpiFoot s1' (WViews a mktsW) x) ∧
      0 < (payoutOfFull a ixW s1').toNat ∧
      (splBalance s1' a.destTok).toNat < (splBalance v a.destTok).toNat ∧
      (splBalance v a.dexVault).toNat < (splBalance s1' a.dexVault).toNat ∧
      GateWords v.readU64 (AccountView.dataPtr a.vaultPfl) ∧
      FiveImGateWords v.readU64 (AccountView.dataPtr a.vaultPfl) ∧
      (s1'.readU64 (ixW.ptr + 1) = s0.readU64 (ixR.ptr + 1) →
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0 ∧
        v.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
          s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares)) := by
  obtain ⟨s1, hs1, rp⟩ := handleRequestWithdrawVault_delayed_exists inputR r mktsR ixR progIdR s0
    hDelay hdrR roomR alignR layR rh fhR
  have sync := hSync s1 hs1 rp
  have lay := layT.toLay
  have eSh : s1'.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) =
      s0.readU64 (AccountView.dataPtr r.receipt + PvRecOff.shares) :=
    (sync.receiptU64 layR.mR lay.mR PvRecOff.shares (by decide)).trans
      (reqPost_receiptU64_lo rp layR PvRecOff.shares (by decide))
  have eLastDep : s1'.readU64 (AccountView.dataPtr a.receipt + PvRecOff.lastDepositSlot) =
      s0.readU64 (AccountView.dataPtr r.receipt + PvRecOff.lastDepositSlot) :=
    (sync.receiptU64 layR.mR lay.mR PvRecOff.lastDepositSlot (by decide)).trans
      (reqPost_receiptU64_lo rp layR PvRecOff.lastDepositSlot (by decide))
  have eTot : s1'.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) =
      s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares) :=
    (sync.vaultU64 layR.mV lay.mV PvOff.totalShares (by decide)).trans
      (reqPost_vaultU64_lo rp layR PvOff.totalShares (by decide))
  have eLockSlots : s1'.readU64 (AccountView.dataPtr a.vault + PvOff.lockupSlots) =
      s0.readU64 (AccountView.dataPtr r.vault + PvOff.lockupSlots) :=
    (sync.vaultU64 layR.mV lay.mV PvOff.lockupSlots (by decide)).trans
      (reqPost_vaultU64_lo rp layR PvOff.lockupSlots (by decide))
  have hPend1' : s1'.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) =
      s0.readU64 (ixR.ptr + 1) :=
    (sync.receiptU64 layR.mR lay.mR PvRecOff.pendingWithdrawShares (by decide)).trans rp.2.2.1
  have hTotPend1' : s1'.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
      s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares) + s0.readU64 (ixR.ptr + 1) :=
    (sync.vaultU64 layR.mV lay.mV PvOff.totalPendingShares (by decide)).trans rp.2.2.2.2.2.2
  have nhW : NavHyp a ixW s1'.slot s1' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eLastDep, eLockSlots]
      exact fitU0
    · rw [eLastDep, eLockSlots]
      exact lock1
    · rw [eLastDep]
      exact pre1
    · rw [hPend1', hTotPend1']
      have hnw := u64_add_toNat_noWrap rh.fitPend
      have hle := UInt64.le_iff_toNat_le.mp hBurnLeReq
      split
      · omega
      · omega
  have hB1W : B1HypFull a ixW s1' := by
    refine ⟨?_, fitLam, fhW.fitCap⟩
    have g17 := hdrR.g17
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g17
    obtain ⟨⟨⟨-, hReqLeSh⟩, hShLeTot⟩, hDead⟩ := g17
    rw [eSh, eTot]
    have hBurnLeSh : s1'.readU64 (ixW.ptr + 1) ≤ s0.readU64 (AccountView.dataPtr r.receipt + PvRecOff.shares) :=
      UInt64.le_trans hBurnLeReq hReqLeSh
    have hRemDead : s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares) - s1'.readU64 (ixW.ptr + 1) ≥
        DEAD_PV_SHARES := by
      have h1 : (s0.readU64 (ixR.ptr + 1)).toNat ≤
          (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat :=
        UInt64.le_iff_toNat_le.mp (UInt64.le_trans hReqLeSh hShLeTot)
      have h2 : (s1'.readU64 (ixW.ptr + 1)).toNat ≤ (s0.readU64 (ixR.ptr + 1)).toNat :=
        UInt64.le_iff_toNat_le.mp hBurnLeReq
      have h3 : (s1'.readU64 (ixW.ptr + 1)).toNat ≤
          (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat := by omega
      have hs1 : (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares) - s0.readU64 (ixR.ptr + 1)).toNat =
          (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat -
            (s0.readU64 (ixR.ptr + 1)).toNat := u64_sub_toNat_noWrap h1
      have hs2 : (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares) - s1'.readU64 (ixW.ptr + 1)).toNat =
          (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat -
            (s1'.readU64 (ixW.ptr + 1)).toNat := u64_sub_toNat_noWrap h3
      have hdNat := UInt64.le_iff_toNat_le.mp hDead
      refine UInt64.le_iff_toNat_le.mpr ?_
      omega
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hBurnPos, hBurnLeSh⟩, hShLeTot⟩, hRemDead⟩
  have hDel' : s1'.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0 := by
    rw [sync.vaultU64 layR.mV lay.mV PvOff.withdrawDelaySlots (by decide),
      reqPost_vaultU64_lo rp layR PvOff.withdrawDelaySlots (by decide)]
    exact hDelay
  have hReqPos : s0.readU64 (ixR.ptr + 1) > 0 := by
    have g17 := hdrR.g17
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g17
    exact g17.1.1.1
  have hPendPos' : s1'.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0 := by
    rw [hPend1']
    exact hReqPos
  have hBurnLe' : s1'.readU64 (ixW.ptr + 1) ≤
      s1'.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) := by
    rw [hPend1']
    exact hBurnLeReq
  have hUnl' : s1'.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s1'.slot := by
    rw [sync.receiptU64 layR.mR lay.mR PvRecOff.withdrawUnlockSlot (by decide), rp.2.2.2.1]
    exact hMatured
  obtain ⟨v, hv, wp, _, hclr⟩ := handleWithdrawVault_delayed_exists inputW a mktsW ixW progIdW s1'
    hDel' hPendPos' hBurnLe' hUnl' safe hdrW roomW alignW layT nhW fhW hB1W BH (fun _ => PH) (fun _ => C)
  obtain ⟨hgw, h5⟩ := wp.2.2.2.2.2.2.2.2 hPosPay
  refine ⟨s1, v, hs1, rp, sync, hv, wp, hPosPay, ?_, ?_, hgw, h5, fun hfull => ?_⟩
  · have := wp.2.2.2.2.2.2.1
    omega
  · have := wp.2.2.2.2.2.2.2.1
    omega
  · have hfull' : s1'.readU64 (ixW.ptr + 1) =
        s1'.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) := by
      rw [hPend1']
      exact hfull
    obtain ⟨-, c1, c2, c3, c4⟩ := hclr hfull'
    refine ⟨c1, c2, c3, c4, ?_⟩
    have htp := wp.2.2.1
    rw [hfull', if_t (UInt64.le_refl _), hPend1', hTotPend1'] at htp
    rw [htp]
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by
      rw [u64_add_toNat_noWrap rh.fitPend]
      omega), u64_add_toNat_noWrap rh.fitPend]
    omega

/-- Path 2 (`n = 12 + 2 * k` accounts with `1 ≤ k ≤ 8` open LP legs while the `5 × IM` gate holds): constructive
    forward theorem directly on the entire `PercolatorVault.handleWithdrawVault` handler for BOTH immediate
    (`withdrawDelaySlots == 0`) and matured queued (`withdrawDelaySlots > 0`) vaults. Executes the `7 + k`
    Core `WithdrawCollateral` CPI, checks the compiled `5 × IM` exit gate (`FiveImGateWords` / `GateWords`),
    and updates vault & receipt accounting cleanly. -/
theorem handleWithdrawVault_open_lp_exists {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hOpen : 1 ≤ mkts.length ∧ mkts.length ≤ 8)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (C5 : 0 < (payoutOfFull a ix s).toNat → PayContractTrail5x a mkts (payoutOfFull a ix s) s) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧ 1 ≤ mkts.length ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x) := by
  obtain ⟨v, hv, wp⟩ := handleWithdrawVault_full_exists input a mkts ix progId s safe hdr room align layT
    nh fh h qh BH PH
    (fun hp => (C5 hp).toPayContractTrail)
  exact ⟨v, hv, hOpen.1, wp⟩

/-- Sparse serialized fixture: vault at `0x400000000`, portfolio at `0x400000400`,
    market at `0x400004000`, matcher at `0x400006a30`, and Pyth feed at `0x4000099d0`.
    The Pyth price is one with exponent zero, giving an E6 price of one million and zero confidence. -/
private def spotWitnessMem (p : Ptr) : UInt8 :=
  if p == 17179870288 then 208 else
  if p == 17179870289 then 3 else
  if p == 17179870400 then 1 else
  if p == 17179885568 then 255 else
  if p == 17179885648 then 208 else
  if p == 17179885649 then 1 else
  if p == 17179885656 then 77 else
  if p == 17179885657 then 75 else
  if p == 17179885658 then 84 else
  if p == 17179885659 then 80 else
  if p == 17179885736 then 64 else
  if p == 17179885737 then 66 else
  if p == 17179885738 then 15 else
  if p == 17179896368 then 255 else
  if p == 17179896448 then 64 else
  if p == 17179896449 then 7 else
  if p == 17179896456 then 77 else
  if p == 17179896457 then 82 else
  if p == 17179896458 then 69 else
  if p == 17179896459 then 84 else
  if p == 17179896625 then 1 else
  if p == 17179896840 then 1 else
  if p == 17179908560 then 255 else
  if p == 17179908640 then 133 else
  if p == 17179908648 then 34 else
  if p == 17179908649 then 241 else
  if p == 17179908650 then 35 else
  if p == 17179908651 then 99 else
  if p == 17179908652 then 157 else
  if p == 17179908653 then 126 else
  if p == 17179908654 then 244 else
  if p == 17179908655 then 205 else
  if p == 17179908688 then 1 else
  if p == 17179908721 then 1 else
  0

private def spotWitnessState : SvmState := { mem := spotWitnessMem, stackSp := 4096 }

private def spotWitnessAccs : Accs :=
  ⟨0x400000000, 0, 0, 0, 0, 0x400000400, 0, 0, 0, 0, 0x400002000⟩

private abbrev SpotWitnessPtr (p : Ptr) (sz : Nat) : Prop :=
  0x400000000 ≤ p.toNat ∧ p.toNat + sz ≤ 0x400010000 ∧
    (p.toNat + sz ≤ 0x400000180 ∨ 0x400000188 ≤ p.toNat)

private theorem spotWitness_read64 {w : SvmState}
    (f : MemStackOr spotWitnessState w (fun x => inSpan 0x400000180 8 x))
    (p : Ptr) (hp : SpotWitnessPtr p 8) : w.readU64 p = spotWitnessState.readU64 p := by
  apply CpiBufAuto.readU64_outside_writes f
  · constructor
    · have := hp.1
      have hl : STACK_MEM_HI.toNat ≤ 0x400000000 := by decide
      omega
    · have := hp.2.1
      omega
  · intro x hx hw
    unfold inSpan at hx hw
    change 0x400000180 ≤ x.toNat ∧ x.toNat < 0x400000180 + 8 at hw
    obtain ⟨lo, hi, h | h⟩ := hp
    all_goals simp only [UInt64.reduceToNat] at hx
    all_goals omega

private theorem spotWitness_read32 {w : SvmState}
    (f : MemStackOr spotWitnessState w (fun x => inSpan 0x400000180 8 x))
    (p : Ptr) (hp : SpotWitnessPtr p 4) : w.readU32 p = spotWitnessState.readU32 p := by
  apply CpiBufAuto.readU32_outside_writes f
  · constructor
    · have := hp.1
      have hl : STACK_MEM_HI.toNat ≤ 0x400000000 := by decide
      omega
    · have := hp.2.1
      omega
  · intro x hx hw
    unfold inSpan at hx hw
    change 0x400000180 ≤ x.toNat ∧ x.toNat < 0x400000180 + 8 at hw
    obtain ⟨lo, hi, h | h⟩ := hp
    all_goals simp only [UInt64.reduceToNat] at hx
    all_goals omega

private theorem spotWitness_read8 {w : SvmState}
    (f : MemStackOr spotWitnessState w (fun x => inSpan 0x400000180 8 x))
    (p : Ptr) (hp : SpotWitnessPtr p 1) : w.readU8 p = spotWitnessState.readU8 p := by
  apply CpiBufAuto.readU8_outside_writes f
  · constructor
    · have := hp.1
      have hl : STACK_MEM_HI.toNat ≤ 0x400000000 := by decide
      omega
    · have := hp.2.1
      omega
  · intro x hx hw
    unfold inSpan at hx hw
    change 0x400000180 ≤ x.toNat ∧ x.toNat < 0x400000180 + 8 at hw
    obtain ⟨lo, hi, h | h⟩ := hp
    all_goals simp only [UInt64.reduceToNat] at hx
    all_goals omega

private theorem spotWitness_readKey {w : SvmState}
    (f : MemStackOr spotWitnessState w (fun x => inSpan 0x400000180 8 x))
    (p : Ptr) (hp : SpotWitnessPtr p 32) : readPubkey w p = readPubkey spotWitnessState p := by
  apply CpiBufAuto.readPubkey_outside_writes f
  · constructor
    · have := hp.1
      have hl : STACK_MEM_HI.toNat ≤ 0x400000000 := by decide
      omega
    · have := hp.2.1
      omega
  · intro x hx hw
    unfold inSpan at hx hw
    change 0x400000180 ≤ x.toNat ∧ x.toNat < 0x400000180 + 8 at hw
    obtain ⟨lo, hi, h | h⟩ := hp
    all_goals simp only [UInt64.reduceToNat] at hx
    all_goals omega

private theorem spotWitness_value64_400000450 :
    spotWitnessState.readU64 0x400000450 = 976 := by decide

private theorem spotWitness_value64_4000004c0 :
    spotWitnessState.readU64 0x4000004c0 = 1 := by decide

private theorem spotWitness_value8_400004000 :
    spotWitnessState.readU8 0x400004000 = 255 := by decide

private theorem spotWitness_value64_400004050 :
    spotWitnessState.readU64 0x400004050 = 464 := by decide

private theorem spotWitness_value8_400006a30 :
    spotWitnessState.readU8 0x400006a30 = 255 := by decide

private theorem spotWitness_value64_400006a80 :
    spotWitnessState.readU64 0x400006a80 = 1856 := by decide

private theorem spotWitness_value32_400006a88 :
    spotWitnessState.readU32 0x400006a88 = 1413829197 := by decide

private theorem spotWitness_keys_400000408_4000000a0 :
    readPubkey spotWitnessState 0x400000408 = readPubkey spotWitnessState 0x4000000a0 := by decide

private theorem spotWitness_keys_400006a38_4000004c8 :
    readPubkey spotWitnessState 0x400006a38 = readPubkey spotWitnessState 0x4000004c8 := by decide

private theorem spotWitness_keys_400006a58_400000100 :
    readPubkey spotWitnessState 0x400006a58 = readPubkey spotWitnessState 0x400000100 := by decide

private theorem spotWitness_value32_400004058 :
    spotWitnessState.readU32 0x400004058 = 1347701581 := by decide

private theorem spotWitness_value8_40000405c :
    spotWitnessState.readU8 0x40000405c = 0 := by decide

private theorem spotWitness_value64_400004060 :
    spotWitnessState.readU64 0x400004060 = 0 := by decide

private theorem spotWitness_value64_4000040a8 :
    spotWitnessState.readU64 0x4000040a8 = 1000000 := by decide

private theorem spotWitness_value8_400006b31 :
    spotWitnessState.readU8 0x400006b31 = 1 := by decide

private theorem spotWitness_value64_400006b38 :
    spotWitnessState.readU64 0x400006b38 = 0 := by decide

private theorem spotWitness_value8_400006c08 :
    spotWitnessState.readU8 0x400006c08 = 1 := by decide

private theorem spotWitness_value8_400006c09 :
    spotWitnessState.readU8 0x400006c09 = 0 := by decide

private theorem spotWitness_value64_400006c20 :
    spotWitnessState.readU64 0x400006c20 = 0 := by decide

private theorem spotWitness_value64_400006c28 :
    spotWitnessState.readU64 0x400006c28 = 0 := by decide

private theorem spotWitness_value8_4000099d0 :
    spotWitnessState.readU8 0x4000099d0 = 255 := by decide

private theorem spotWitness_value64_400009a20 :
    spotWitnessState.readU64 0x400009a20 = 133 := by decide

private theorem spotWitness_value64_400009a28 :
    spotWitnessState.readU64 0x400009a28 = 14840625886530892066 := by decide

private theorem spotWitness_value8_400009a50 :
    spotWitnessState.readU8 0x400009a50 = 1 := by decide

private theorem spotWitness_value64_400009a71 :
    spotWitnessState.readU64 0x400009a71 = 1 := by decide

private theorem spotWitness_value64_400009a79 :
    spotWitnessState.readU64 0x400009a79 = 0 := by decide

private theorem spotWitness_value32_400009a81 :
    spotWitnessState.readU32 0x400009a81 = 0 := by decide

private theorem spotWitness_value64_400009a85 :
    spotWitnessState.readU64 0x400009a85 = 0 := by decide

private theorem spotWitness_value64_400009aa5 :
    spotWitnessState.readU64 0x400009aa5 = 0 := by decide

private theorem spotWitness_keys_400004028_400002008 :
    readPubkey spotWitnessState 0x400004028 = readPubkey spotWitnessState 0x400002008 := by decide

private theorem spotWitness_keys_400004068_400000080 :
    readPubkey spotWitnessState 0x400004068 = readPubkey spotWitnessState 0x400000080 := by decide

private theorem spotWitness_keys_4000099d8_400006c30 :
    readPubkey spotWitnessState 0x4000099d8 = readPubkey spotWitnessState 0x400006c30 := by decide

private theorem spotWitness_keys_4000099f8_400006c50 :
    readPubkey spotWitnessState 0x4000099f8 = readPubkey spotWitnessState 0x400006c50 := by decide

private theorem spotWitness_keyEq {w : SvmState}
    (f : MemStackOr spotWitnessState w (fun x => inSpan 0x400000180 8 x))
    (p q : Ptr) (hp : SpotWitnessPtr p 32) (hq : SpotWitnessPtr q 32)
    (he : readPubkey spotWitnessState p = readPubkey spotWitnessState q) :
    pubkeyEq p q w = .ok true w := by
  apply (pubkeyEq_ok_iff ..).mpr
  rw [spotWitness_readKey f p hp, spotWitness_readKey f q hq, he]
  exact ⟨(decide_eq_true rfl).symm, rfl⟩

private theorem spotWitness_count {w : SvmState}
    (f : MemStackOr spotWitnessState w (fun x => inSpan 0x400000180 8 x)) :
    pvDepositMktCount 0x400000058 0x400000400 13 w = .ok 1 w := by
  have hk := spotWitness_keyEq f 0x400000408 0x4000000a0 (by decide) (by decide) spotWitness_keys_400000408_4000000a0
  have hd : w.readU64 0x400000450 = 976 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_400000450
  have hi : w.readU64 0x4000004c0 = 1 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_4000004c0
  simp [pvDepositMktCount, AccountView.keyPtr, AccountView.dataPtr, ABI.accKeyOffset,
    PvOff.vaultPortfolio, ABI.accDataOffset, ABI.accDataLenOffset, hk, hd, hi,
    PflOff.totalIm, PortfolioHeader.totalImOff, PflOff.size, AccountView.dataLen, loadU64, rawLoadU64,
    Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure]

private theorem spotWitness_clock_above {s t : SvmState} {r : UInt64 × UInt64}
    (room : StackRoom s 41) (run : OracleAdapter.getClockSlotAndTs s = .ok r t) :
    t.stackSp = s.stackSp - 40 ∧
      ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x := by
  unfold OracleAdapter.getClockSlotAndTs at run
  svm_symexec run
  constructor
  · subst hs₁
    unfold sysGetClock at hclock
    split at hclock
    · cases hclock
      exact hbuf
    · split at hclock
      · cases hclock
      · cases hclock
        exact hbuf
  · intro x hx
    apply hframe.mem
    have hb := buf.toNat_lt
    have hxlt := x.toNat_lt
    unfold SymExec.WSpan
    omega

private theorem spotWitness_prefix {w : SvmState}
    (f : MemStackOr spotWitnessState w (fun x => inSpan 0x400000180 8 x))
    (ctx : Ptr) (hc0 : w.readU64 (ctx + 0) = 0x400004000)
    (hc16 : w.readU64 (ctx + 16) = 1) :
    pvCheckDepositSpotAligned 0x400000058 0x400000400 0x400002000 ctx true w =
      (OracleAdapter.getClockSlotAndTs >>= fun r =>
        pvDepositPairsLoop 0x400000058 0x400006a88 0x400002000
          0x400004000 0x4000099d0 1 r.1 r.2 true) w := by
  have h0 : w.readU64 0x4000004c0 = 1 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_4000004c0
  have h1 : w.readU8 0x400004000 = 255 :=
    (spotWitness_read8 f _ (by decide)).trans spotWitness_value8_400004000
  have h2 : w.readU64 0x400004050 = 464 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_400004050
  have h3 : w.readU8 0x400006a30 = 255 :=
    (spotWitness_read8 f _ (by decide)).trans spotWitness_value8_400006a30
  have h4 : w.readU64 0x400006a80 = 1856 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_400006a80
  have h5 : w.readU32 0x400006a88 = 1413829197 :=
    (spotWitness_read32 f _ (by decide)).trans spotWitness_value32_400006a88
  have hk0 := spotWitness_keyEq f 0x400006a38 0x4000004c8 (by decide) (by decide) spotWitness_keys_400006a38_4000004c8
  have hk1 := spotWitness_keyEq f 0x400006a58 0x400000100 (by decide) (by decide) spotWitness_keys_400006a58_400000100
  have hn : AccountView.nextCursor 0x400004000 w = .ok 0x400006a30 w := by
    simp [AccountView.nextCursor, rawLoadU8, rawLoadU64, Bind.bind, Pure.pure,
      SolanaM.bind, SolanaM.pure, ABI.accDataLenOffset, ABI.accStrideRoundAdd,
      ABI.align8Mask, ABI.nonDupMarker, h1, h2]
  have hz : pvSkipAccounts 0x400006a30 0 w = .ok 0x400006a30 w := by
    rw [pvSkipAccounts]
    rfl
  have hs : pvSkipAccounts 0x400004000 1 w = .ok 0x400006a30 w := by
    rw [pvSkipAccounts]
    simpa [Bind.bind, SolanaM.bind, hn] using hz
  simp only [UInt64.add_zero] at hc0
  rw [pvCheckDepositSpotAligned]
  simp [hs, AccountView.nextCursor,
    PercolatorVault.requireNonDup, AccountView.keyPtr, AccountView.ownerPtr, AccountView.dataPtr,
    AccountView.dataLen, ABI.accKeyOffset, ABI.accOwnerOffset, ABI.accDataOffset,
    ABI.accDataLenOffset, ABI.accStrideRoundAdd, ABI.align8Mask, ABI.nonDupMarker,
    PflOff.totalIm, PortfolioHeader.totalImOff, PflOff.matcherCtx, PortfolioHeader.matcherCtxOff,
    PvOff.allowedMatcherProg, OracleAmmMatcher.AmmOff.size, MAGIC_MRET,
    loadU64, rawLoadU64, loadU32, rawLoadU32, rawLoadU8,
    Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure,
    hc0, hc16, hk0, hk1, h0, h3, h4, h5]

private theorem spotWitness_feed {w : SvmState}
    (f : MemStackOr spotWitnessState w (fun x => inSpan 0x400000180 8 x)) :
    OracleAdapter.parseOracleFeed 0x4000099d0 0x400006c30 0x400006c50 0x400006c70
      1 false false 0 0 0 w = .ok (1000000, 0) w := by
  have h13 : w.readU64 0x400009a20 = 133 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_400009a20
  have h14 : w.readU64 0x400009a28 = 14840625886530892066 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_400009a28
  have h15 : w.readU8 0x400009a50 = 1 :=
    (spotWitness_read8 f _ (by decide)).trans spotWitness_value8_400009a50
  have h16 : w.readU64 0x400009a71 = 1 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_400009a71
  have h17 : w.readU64 0x400009a79 = 0 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_400009a79
  have h18 : w.readU32 0x400009a81 = 0 :=
    (spotWitness_read32 f _ (by decide)).trans spotWitness_value32_400009a81
  have h19 : w.readU64 0x400009a85 = 0 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_400009a85
  have h20 : w.readU64 0x400009aa5 = 0 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_400009aa5
  have hk2 := spotWitness_keyEq f 0x4000099d8 0x400006c30 (by decide) (by decide) spotWitness_keys_4000099d8_400006c30
  have hk3 := spotWitness_keyEq f 0x4000099f8 0x400006c50 (by decide) (by decide) spotWitness_keys_4000099f8_400006c50
  unfold OracleAdapter.parseOracleFeed
  simp [AccountView.keyPtr, AccountView.ownerPtr, AccountView.dataPtr, AccountView.dataLen,
    ABI.accKeyOffset, ABI.accOwnerOffset, ABI.accDataOffset, ABI.accDataLenOffset,
    OracleAdapter.FEED_CUSTOM, OracleAdapter.FEED_PYTH_V2, OracleAdapter.PythOff.minSize,
    OracleAdapter.PythOff.verLevel, OracleAdapter.PythOff.price, OracleAdapter.PythOff.conf,
    OracleAdapter.PythOff.expo, OracleAdapter.PythOff.publishTime, OracleAdapter.PythOff.postedSlot,
    OracleAdapter.DISC_PYTH_V2, show OracleAdapter.pow10Loop 1 6 = 1000000 from by simp [OracleAdapter.pow10Loop],
    MAX_PRICE, loadU64, rawLoadU64, loadU32, rawLoadU32, loadU8, rawLoadU8,
    Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure,
    hk2, hk3, h13, h14, h15, h16, h17, h18, h19, h20]

private theorem spotWitness_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  change SolanaM.bind m f s = f a t
  unfold SolanaM.bind
  rw [h]

private theorem spotWitness_singlePair {w : SvmState}
    (f : MemStackOr spotWitnessState w (fun x => inSpan 0x400000180 8 x)) :
    pvDepositPairAligned 0x400000058 0x400006a88 0x400002000
      0x400004000 0x4000099d0 0 0 true w = .ok () w := by
  have h0 : w.readU8 0x400004000 = 255 :=
    (spotWitness_read8 f _ (by decide)).trans spotWitness_value8_400004000
  have h1 : w.readU64 0x400004050 = 464 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_400004050
  have h2 : w.readU32 0x400004058 = 1347701581 :=
    (spotWitness_read32 f _ (by decide)).trans spotWitness_value32_400004058
  have h3 : w.readU8 0x40000405c = 0 :=
    (spotWitness_read8 f _ (by decide)).trans spotWitness_value8_40000405c
  have h4 : w.readU64 0x400004060 = 0 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_400004060
  have h5 : w.readU64 0x4000040a8 = 1000000 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_4000040a8
  have h6 : w.readU8 0x400006b31 = 1 :=
    (spotWitness_read8 f _ (by decide)).trans spotWitness_value8_400006b31
  have h7 : w.readU64 0x400006b38 = 0 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_400006b38
  have h8 : w.readU8 0x400006c08 = 1 :=
    (spotWitness_read8 f _ (by decide)).trans spotWitness_value8_400006c08
  have h9 : w.readU8 0x400006c09 = 0 :=
    (spotWitness_read8 f _ (by decide)).trans spotWitness_value8_400006c09
  have h10 : w.readU64 0x400006c20 = 0 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_400006c20
  have h11 : w.readU64 0x400006c28 = 0 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_400006c28
  have h12 : w.readU8 0x4000099d0 = 255 :=
    (spotWitness_read8 f _ (by decide)).trans spotWitness_value8_4000099d0
  have hk0 := spotWitness_keyEq f 0x400004028 0x400002008 (by decide) (by decide) spotWitness_keys_400004028_400002008
  have hk1 := spotWitness_keyEq f 0x400004068 0x400000080 (by decide) (by decide) spotWitness_keys_400004068_400000080
  have hm : OracleAmmMatcher.findAmmMarketSlotLoop 0x400006a88 0 0 1 w = .ok 0 w := by
    rw [OracleAmmMatcher.findAmmMarketSlotLoop]
    simp [loadU64, rawLoadU64, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
      OracleAmmMatcher.AmmOff.allowedMarkets, h7]
  have hf := spotWitness_feed f
  have hmul : LeanSVM.Math.mulDiv64 1000000 0 BPS_DEN w = .ok 0 w := rfl
  have l64 {p v : UInt64} (h : w.readU64 p = v) : rawLoadU64 p w = .ok v w := by
    change SvmStep.ok (w.readU64 p) w = SvmStep.ok v w
    rw [h]
  have l32 {p : Ptr} {v : UInt32} (h : w.readU32 p = v) : rawLoadU32 p w = .ok v w := by
    change SvmStep.ok (w.readU32 p) w = SvmStep.ok v w
    rw [h]
  have l8 {p : Ptr} {v : UInt8} (h : w.readU8 p = v) : rawLoadU8 p w = .ok v w := by
    change SvmStep.ok (w.readU8 p) w = SvmStep.ok v w
    rw [h]
  have pass (b : Bool) (hb : b = true) (e : UInt64) : SolanaM.require b e w = .ok () w := by
    rw [hb]
    rfl
  have ndM : PercolatorVault.requireNonDup 0x400004000 w = .ok () w := by
    simp [PercolatorVault.requireNonDup, rawLoadU8, SolanaM.require, Bind.bind,
      SolanaM.bind, SolanaM.pure, ABI.nonDupMarker, h0]
  have ndF : PercolatorVault.requireNonDup 0x4000099d0 w = .ok () w := by
    simp [PercolatorVault.requireNonDup, rawLoadU8, SolanaM.require, Bind.bind,
      SolanaM.bind, SolanaM.pure, ABI.nonDupMarker, h12]
  unfold pvDepositPairAligned
  rw [spotWitness_bind ndM]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [AccountView.ownerPtr, AccountView.keyPtr, AccountView.dataPtr, AccountView.dataLen,
    ABI.accOwnerOffset, ABI.accKeyOffset, ABI.accDataOffset, ABI.accDataLenOffset,
    MktOff.size, Market.size, MktOff.magic, Market.magicOff, MktOff.status, Market.statusOff,
    MktOff.dex, Market.dexOff, MktOff.marketId, Market.marketIdOff, MktOff.markPrice, Market.markPriceOff,
    PvOff.dex, OracleAmmMatcher.AmmOff.allowedCount, OracleAmmMatcher.AmmOff.slotsBase,
    OracleAmmMatcher.AmmOff.slotStride, OracleAmmMatcher.AmmSlotOff.feedType,
    OracleAmmMatcher.AmmSlotOff.flags, OracleAmmMatcher.AmmSlotOff.maxFeedAge,
    OracleAmmMatcher.AmmSlotOff.maxConfBps, OracleAmmMatcher.AmmSlotOff.feedAccount,
    OracleAmmMatcher.AmmSlotOff.feedOwner, OracleAmmMatcher.AmmSlotOff.feedId,
    loadU64, loadU32, loadU8, UInt64.reduceAdd]
  rw [spotWitness_bind hk0, spotWitness_bind (pass true rfl _), spotWitness_bind (l64 h1),
    spotWitness_bind (pass ((464 : UInt64) == 464) (by decide) _), spotWitness_bind (l32 h2),
    spotWitness_bind (pass ((1347701581 : UInt32) == MAGIC_MARKET) (by decide) _),
    spotWitness_bind hk1, spotWitness_bind (pass true rfl _), spotWitness_bind (l8 h3)]
  simp only [show ((0 : UInt8) == STATUS_WINDDOWN || (0 : UInt8) == STATUS_RESOLVED) = false from by decide,
    Bool.false_eq_true, ↓reduceIte]
  rw [spotWitness_bind (pass ((0 : UInt8) == STATUS_ACTIVE) (by decide) _), spotWitness_bind ndF,
    spotWitness_bind (l64 h4), spotWitness_bind (l8 h6)]
  rw [show (1 : UInt8).toUInt64 = (1 : UInt64) from rfl]
  rw [spotWitness_bind (pass (decide ((1 : UInt64) >= 1) && decide ((1 : UInt64) <= MAX_LEGS)) (by decide) _),
    spotWitness_bind hm, spotWitness_bind (pass (decide ((0 : UInt64) < 1)) (by decide) _)]
  simp only [UInt64.reduceMul, UInt64.reduceAdd]
  rw [spotWitness_bind (l8 h8), spotWitness_bind (l8 h9), spotWitness_bind (l64 h10),
    spotWitness_bind (l64 h11), spotWitness_bind (pass ((1 : UInt8) != OracleAdapter.FEED_CUSTOM) (by decide) _)]
  simp only [show ((0 : UInt8) &&& 1 != 0) = false from by decide]
  rw [spotWitness_bind hf, spotWitness_bind hmul,
    spotWitness_bind (pass (decide ((0 : UInt64) <= 0)) (by decide) _), spotWitness_bind (l64 h5)]
  exact pass ((1000000 : UInt64) == 1000000) (by decide) _

private theorem spotWitness_pair {w : SvmState}
    (f : MemStackOr spotWitnessState w (fun x => inSpan 0x400000180 8 x)) :
    pvDepositPairsLoop 0x400000058 0x400006a88 0x400002000
      0x400004000 0x4000099d0 1 0 0 true w = .ok () w := by
  have h0 : w.readU8 0x400004000 = 255 :=
    (spotWitness_read8 f _ (by decide)).trans spotWitness_value8_400004000
  have h1 : w.readU64 0x400004050 = 464 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_400004050
  have h12 : w.readU8 0x4000099d0 = 255 :=
    (spotWitness_read8 f _ (by decide)).trans spotWitness_value8_4000099d0
  have h13 : w.readU64 0x400009a20 = 133 :=
    (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_400009a20
  have hz : ∀ mc fc : Ptr, pvDepositPairsLoop 0x400000058 0x400006a88 0x400002000
      mc fc 0 0 0 true w = .ok () w := by
    intro mc fc
    rw [pvDepositPairsLoop]
    rfl
  have hp := spotWitness_singlePair f
  have hn : AccountView.nextCursor 0x400004000 w = .ok 0x400006a30 w := by
    simp [AccountView.nextCursor, ABI.accDataLenOffset, ABI.accStrideRoundAdd, ABI.align8Mask,
      ABI.nonDupMarker, rawLoadU8, rawLoadU64, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1]
  have fn : AccountView.nextCursor 0x4000099d0 w = .ok (0x4000099d0 + 10472) w := by
    simp [AccountView.nextCursor, ABI.accDataLenOffset, ABI.accStrideRoundAdd, ABI.align8Mask,
      ABI.nonDupMarker, rawLoadU8, rawLoadU64, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h12, h13]
  rw [pvDepositPairsLoop]
  simp only [show (1 : UInt64) > 0 from by decide, ↓reduceDIte]
  apply (bind_ok_iff ..).mpr
  refine ⟨(), w, hp, ?_⟩
  apply (bind_ok_iff ..).mpr
  refine ⟨0x400006a30, w, hn, ?_⟩
  apply (bind_ok_iff ..).mpr
  exact ⟨0x4000099d0 + 10472, w, fn, hz _ _⟩

private theorem spotWitness_safety : WithdrawSafety spotWitnessAccs [0x400004000] 14 spotWitnessState := by
  constructor
  · intro w f
    exact spotWitness_count f
  · decide
  · decide
  · intro w f
    have hi : w.readU64 0x4000004c0 = 1 :=
      (spotWitness_read64 f _ (by decide)).trans spotWitness_value64_4000004c0
    change (if w.readU64 0x4000004c0 == 0 then 3 else 1) = 1
    rw [hi]
    rfl
  · intro w ctx f pl hc0 hc8 hc16 room align
    change MemStackOr spotWitnessState w (fun x => inSpan 0x400000180 8 x) at f
    change w.readU64 ctx = 0x400004000 at hc0
    change w.readU64 (ctx + 16) = 1 at hc16
    have hslot : w.slot = 0 := by
      obtain ⟨m, sp, rfl⟩ := pl
      rfl
    have hts : w.unixTimestamp = 0 := by
      obtain ⟨m, sp, rfl⟩ := pl
      rfl
    obtain ⟨t, run, step, frame⟩ :=
      Percolator.Verify.TypedReduceOnlyForwardPrefix.getClockSlotAndTs_exists w (room.mono (by decide)) align
    obtain ⟨sp, above⟩ := spotWitness_clock_above (room.mono (by decide)) run
    have room40 : 40 ≤ w.stackSp.toNat := by
      have hr := room.1
      omega
    have ps := (clk_pl w _ t room40 run).1
    have ls : LocalStackRun 40 w t := by
      refine ⟨frame, ps, step, above, fun ha => ?_⟩
      rw [sp, u64_sub_toNat_noWrap (a := w.stackSp) (b := 40) room40]
      change (w.stackSp.toNat - 40) % 8 = 0
      omega
    have ft := f.trans_same (frame.weaken fun _ h => False.elim h)
    have hp := spotWitness_pair ft
    refine ⟨t, ?_, ls.mono (by decide)⟩
    change pvCheckDepositSpotAligned 0x400000058 0x400000400 0x400002000 ctx true w = .ok () t
    rw [spotWitness_prefix f ctx (by simpa only [UInt64.add_zero, trailStartOf] using hc0) hc16]
    apply (bind_ok_iff ..).mpr
    refine ⟨(w.slot, w.unixTimestamp), t, run, ?_⟩
    simpa only [hslot, hts] using hp

/-- Concrete open-vault witness: positive IM, one active market, and a pinned Pyth price equal to the mark.
    The full framed safety contract holds for every stack-aligned caller with the required stack room. -/
theorem withdrawSafety_open_one_market_witness :
    ∃ (a : Accs) (m : AccountView) (s : SvmState),
      s.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) > 0 ∧
      s.readU8 (AccountView.dataPtr m + MktOff.status) = STATUS_ACTIVE ∧
      s.readU64 (AccountView.dataPtr m + MktOff.markPrice) = 1000000 ∧
      OracleAdapter.parseOracleFeed 0x4000099d0 0x400006c30 0x400006c50 0x400006c70
        OracleAdapter.FEED_PYTH_V2 false false 0 0 0 s = .ok (1000000, 0) s ∧
      pvDepositPairsLoop (AccountView.dataPtr a.vault) 0x400006a88 a.percProg
        m 0x4000099d0 1 0 0 true s = .ok () s ∧
      StackRoom s 372 ∧ s.stackSp.toNat % 8 = 0 ∧ WithdrawSafety a [m] 14 s := by
  refine ⟨spotWitnessAccs, 0x400004000, spotWitnessState,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, spotWitness_safety⟩
  · decide
  · decide
  · exact spotWitness_value64_4000040a8
  · exact spotWitness_feed (MemStackOr.refl _ _)
  · exact spotWitness_pair (MemStackOr.refl _ _)
  · exact ⟨by decide, by decide⟩
  · decide

end Percolator.Verify.TypedVaultWithdrawFull

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultWithdrawFull."



