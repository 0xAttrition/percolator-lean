import Percolator.LimitMatcher
import Percolator.OracleAmmMatcher
import Percolator.PercolatorVault
import Percolator.Core.Dispatch
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify
import LeanSVM.Verify.Hygiene

/-!
# Compiled companion handler specifications

The authorization proofs follow successful executions through the actual
parsers and guards. The quote and NAV proofs observe the values consumed
by the compiled handlers at their arithmetic and write sites.
-/

namespace Percolator.Verify.TypedCompanionSuite

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open LeanSVM.Math LeanSVM.Verify.MathSpecs

local macro "step " h:ident " with " v:ident st:ident hr:ident : tactic =>
  `(tactic| obtain ⟨$v, $st, $hr, $h⟩ := (bind_ok_iff ..).mp $h)

local macro "skipStep " h:ident : tactic =>
  `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff ..).mp $h)

local macro "readOnly " h:ident " using " proof:term " with " v:ident hr:ident : tactic =>
  `(tactic| obtain ⟨$v, $hr, $h⟩ := (do_bind_pure_ok_iff $proof ..).mp $h)

local macro "guard " h:ident " with " hc:ident : tactic =>
  `(tactic| obtain ⟨$hc, $h⟩ := LeanSVM.Verify.bind_require_ok $h)

local macro "skipGuard " h:ident : tactic =>
  `(tactic| obtain ⟨_, $h⟩ := LeanSVM.Verify.bind_require_ok $h)

local macro "readByte " h:ident : tactic =>
  `(tactic| have $h := LeanSVM.Verify.bind_loadU8_ok $h)

local macro "readWord " h:ident : tactic =>
  `(tactic| have $h := LeanSVM.Verify.bind_loadU64_ok $h)

private theorem signerOk {a : AccountView} {s : SvmState}
    (h : AccountView.isSigner a s = .ok true s) :
    s.readU8 (a + ABI.accIsSignerOffset) ≠ 0 := by
  unfold AccountView.isSigner at h
  step h with b st hr
  obtain ⟨rfl, rfl⟩ := do_rawReadU8_ok hr
  exact bne_iff_ne.mp ((pure_ok_iff ..).mp h).1.symm

private abbrev Reaches {α β : Type} (next : α → SolanaM β) (v : β) (t : SvmState) : Prop :=
  ∃ x atNext, next x atNext = .ok v t

private theorem reachesHere {α β : Type} {next : α → SolanaM β}
    {x : α} {v : β} {s t : SvmState} (h : next x s = .ok v t) :
    Reaches next v t := ⟨x, s, h⟩

private theorem reachesStep {α β : Type} {m : SolanaM α} {next : α → SolanaM β}
    {s t : SvmState} {v : β} (h : (m >>= next) s = .ok v t) : Reaches next v t := by
  step h with x st run
  exact reachesHere h

private theorem reachesBind {α β γ : Type} {m : SolanaM α} {f : α → SolanaM β}
    {next : γ → SolanaM β} {s t : SvmState} {v : β}
    (cont : ∀ x st, f x st = .ok v t → Reaches next v t)
    (h : (m >>= f) s = .ok v t) : Reaches next v t := by
  step h with x st run
  exact cont x st h

private theorem reachesIf {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM β}
    {next : α → SolanaM β} {s t : SvmState} {v : β}
    (yes : a s = .ok v t → Reaches next v t)
    (no : b s = .ok v t → Reaches next v t)
    (h : (if c then a else b) s = .ok v t) : Reaches next v t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
  · exact yes h
  · exact no h

private theorem reachesThen {α β γ : Type} {join : α → SolanaM β} {next : γ → SolanaM β}
    {t : SvmState} {v : β} (h : Reaches join v t)
    (cont : ∀ x st, join x st = .ok v t → Reaches next v t) : Reaches next v t := by
  obtain ⟨x, st, run⟩ := h
  exact cont x st run

private theorem readIf {α β : Type} {c : Prop} [Decidable c]
    {a b : SolanaM α} {x y : α} {next : α → SolanaM β}
    {s t : SvmState} {v : β}
    (ha : ∀ a' st, a s = .ok a' st → a' = x ∧ st = s)
    (hb : ∀ b' st, b s = .ok b' st → b' = y ∧ st = s)
    (h : (if c then a >>= next else b >>= next) s = .ok v t) :
    next (if c then x else y) s = .ok v t := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h ⊢
  · obtain ⟨_, _, run, tail⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, rfl⟩ := ha _ _ run
    exact tail
  · obtain ⟨_, _, run, tail⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, rfl⟩ := hb _ _ run
    exact tail

section Limit
open Percolator.LimitMatcher

/-- The book owner must sign, and a successful place targets an in-bounds slot. -/
theorem limitMatcher_place_requires_owner_signer {input : Ptr} {s t : SvmState}
    (h : handlePlaceOrder input s = .ok () t) :
    ∃ (book owner : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (book, owner, ix, prog) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s owner = readPubkey s (book.dataPtr + BookOff.owner) ∧
      s.readU32 (book.dataPtr + BookOff.magic) = MAGIC_MRET ∧
      (s.readU8 (ix.ptr + 1)).toUInt64 < MAX_ORDERS := by
  unfold handlePlaceOrder at h
  obtain ⟨⟨book, owner, ix, prog⟩, hp, h⟩ :=
    (do_bind_pure_ok_iff (PureM.parseStrict2 _ _) ..).mp h
  skipGuard h
  readOnly h using (PureM.isSigner _) with signed hs
  guard h with hsig
  readOnly h using (PureM.isWritable _) with ignored ignoredRun
  skipGuard h
  readOnly h using (PureM.pubkeyEq _ _) with ignored ignoredRun
  skipGuard h
  readOnly h using (PureM.dataLen _) with ignored ignoredRun
  skipGuard h
  have h := LeanSVM.Verify.bind_loadU32_ok h
  guard h with hm
  readOnly h using (PureM.pubkeyEq _ _) with eqOwner heq
  guard h with hown
  iterate 5 (readByte h)
  iterate 6 (readWord h)
  guard h with hslot
  exact ⟨book, owner, ix, prog, hp, signerOk (hsig ▸ hs),
    of_decide_eq_true (((pubkeyEq_ok_iff ..).mp heq).1 ▸ hown),
    beq_iff_eq.mp hm, of_decide_eq_true hslot⟩

/-- Canonical `Sysvar1nstructions1111111111111111111111111` pubkey. -/
private def sysvarInstructionsId : Pubkey :=
  { w0 := SYSVAR_IX_W0, w1 := SYSVAR_IX_W1, w2 := SYSVAR_IX_W2, w3 := SYSVAR_IX_W3 }

/-- **T12A (`checkCallerIsPercolatorTradeWithMatcher_ok`)**:
    Directly on compiled `LimitMatcher.checkCallerIsPercolatorTradeWithMatcher`:
    100% pure (leaves `SvmState` unchanged) and proves `sysvarAcc` is canonical `Sysvar1nstructions`
    whose currently executing top-level instruction has:
      - account 0 (`p + 3`)   = `dexPtr`,
      - account 3 (`p + 102`) = `lpPfl.key`,
      - account 5 (`p + 168`) = `ctx.key`,
      - program_id (`p + 2 + accBytes`) = `percolatorProgPtr`,
      - dataLen (`p + 34 + accBytes`) ≥ 20,
      - opcode (`p + 36 + accBytes`) = `IxOp.tradeWithMatcher` (`23`). -/
private theorem checkCallerIsPercolatorTradeWithMatcher_ok
    {ctx sysvarAcc lpPfl : AccountView} {percolatorProgPtr dexPtr : Ptr} {s s' : SvmState}
    (h : LimitMatcher.checkCallerIsPercolatorTradeWithMatcher ctx sysvarAcc lpPfl percolatorProgPtr dexPtr s = .ok () s') :
    let sysLen   := s.readU64 (sysvarAcc + ABI.accDataLenOffset)
    let sysData  := AccountView.dataPtr sysvarAcc
    let curIdx   := (s.readU16 (sysData + (sysLen - 2))).toUInt64
    let ixStart  := (s.readU16 (sysData + (2 + curIdx * 2))).toUInt64
    let p        := sysData + ixStart
    let numAccs  := (s.readU16 (p + 0)).toUInt64
    let accBytes := numAccs * 33
    s' = s ∧
    accKey s sysvarAcc = sysvarInstructionsId ∧
    8 ≤ numAccs.toNat ∧ numAccs.toNat ≤ 64 ∧
    readPubkey s (p + 3) = readPubkey s dexPtr ∧
    readPubkey s (p + 102) = accKey s lpPfl ∧
    readPubkey s (p + 168) = accKey s ctx ∧
    readPubkey s (p + 2 + accBytes) = readPubkey s percolatorProgPtr ∧
    20 ≤ (s.readU16 (p + (34 + accBytes))).toUInt64.toNat ∧
    s.readU8 (p + (36 + accBytes)) = IxOp.tradeWithMatcher := by
  unfold LimitMatcher.checkCallerIsPercolatorTradeWithMatcher AccountView.dataLen at h
  -- 4 words of `sysvarAcc.keyPtr`
  have h := LeanSVM.Verify.bind_loadU64_ok h
  have h := LeanSVM.Verify.bind_loadU64_ok h
  have h := LeanSVM.Verify.bind_loadU64_ok h
  have h := LeanSVM.Verify.bind_loadU64_ok h
  guard h with hSysKeyB
  -- `sysLen`, `numIxs`, `curIdx`, `ixStart`, `numAccs`
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hSL, h⟩; rcases do_rawReadU64_ok hSL with ⟨rfl, hS1⟩; subst s1
  skipGuard h
  have h := LeanSVM.Verify.bind_loadU16_ok h
  have h := LeanSVM.Verify.bind_loadU16_ok h
  skipGuard h
  have h := LeanSVM.Verify.bind_loadU16_ok h
  skipGuard h
  have h := LeanSVM.Verify.bind_loadU16_ok h
  guard h with hNumAccsB
  skipGuard h
  -- 4 pubkey checks: dex @ p+3, lpPfl @ p+102, ctx @ p+168, percProg @ p+2+accBytes
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hPk0, h⟩; rcases (pubkeyEq_ok_iff ..).mp hPk0 with ⟨rfl, hS1⟩; subst s1
  guard h with hDexB
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hPk3, h⟩; rcases (pubkeyEq_ok_iff ..).mp hPk3 with ⟨rfl, hS1⟩; subst s1
  guard h with hLpB
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hPk5, h⟩; rcases (pubkeyEq_ok_iff ..).mp hPk5 with ⟨rfl, hS1⟩; subst s1
  guard h with hCtxB
  rw [do_bind_ok_iff] at h; rcases h with ⟨_, s1, hPkP, h⟩; rcases (pubkeyEq_ok_iff ..).mp hPkP with ⟨rfl, hS1⟩; subst s1
  guard h with hProgB
  -- `topDataLen >= 20`, `topOp == IxOp.tradeWithMatcher`
  have h := LeanSVM.Verify.bind_loadU16_ok h
  guard h with hTopLenB
  have h := LeanSVM.Verify.bind_loadU8_ok h
  rcases (do_require_ok_iff ..).mp h with ⟨hTopOpB, hEqS⟩
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSysKeyB hNumAccsB hTopLenB hTopOpB
  rcases hSysKeyB with ⟨⟨⟨hw0, hw1⟩, hw2⟩, hw3⟩
  rw [u64_add_0] at hw0
  have hSysKey : accKey s sysvarAcc = sysvarInstructionsId := by
    unfold accKey readPubkey sysvarInstructionsId
    rw [hw0, hw1, hw2, hw3]
  exact ⟨hEqS, hSysKey,
    UInt64.le_iff_toNat_le.mp hNumAccsB.1, UInt64.le_iff_toNat_le.mp hNumAccsB.2,
    of_decide_eq_true hDexB, of_decide_eq_true hLpB, of_decide_eq_true hCtxB, of_decide_eq_true hProgB,
    UInt64.le_iff_toNat_le.mp hTopLenB, hTopOpB⟩

/-- **T12B (`limitMatcher_match_checks_lpPfl_and_caller`)**:
    Directly on compiled `LimitMatcher.handleFillOrders`:
    EVERY succeeding `Op 2 (FillOrders)` unpacks 3 non-duplicated accounts `(ctx, sysvarIx, lpPfl)`
    via `parseStrict3` and proves:
      1. `lpPfl` is owned by `ctx.percolatorProg` with `dataLen = PflOff.size` and `magic = MAGIC_PORTFOLIO`,
      2. `lpPfl.dex = ctx.dex`,
      3. `lpPfl.owner = ctx.owner` (blocks third-party cross-portfolio grief-drain!),
      4. `lpPfl.matcherCtx = ctx.key`,
      5. `sysvarIx` is canonical `Sysvar1nstructions` whose active top-level instruction is
         `Percolator::TradeWithMatcher` (`op = 23`) targeting `ctx.percolatorProg`,
         account 0 = `ctx.dex`, account 3 = `lpPfl`, and account 5 = `ctx`! -/
theorem limitMatcher_match_checks_lpPfl_and_caller {input : Ptr} {s s' : SvmState}
    (h : LimitMatcher.handleFillOrders input s = .ok () s') :
    ∃ (ctx sysvarIx lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, sysvarIx, lpPfl, ix, progId) s ∧
      accOwner s ctx = readPubkey s progId ∧
      s.readU64 (ctx + ABI.accDataLenOffset) = BookOff.size ∧
      s.readU32 (AccountView.dataPtr ctx + BookOff.magic) = MAGIC_MRET ∧
      s.readU8 (AccountView.dataPtr ctx + BookOff.paused) = 0 ∧
      accOwner s lpPfl = readPubkey s (AccountView.dataPtr ctx + BookOff.percolatorProg) ∧
      s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr lpPfl + PflOff.magic) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.dex) =
        readPubkey s (AccountView.dataPtr ctx + BookOff.dex) ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.owner) =
        readPubkey s (AccountView.dataPtr ctx + BookOff.owner) ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) = accKey s ctx ∧
      (let sysLen   := s.readU64 (sysvarIx + ABI.accDataLenOffset)
       let sysData  := AccountView.dataPtr sysvarIx
       let curIdx   := (s.readU16 (sysData + (sysLen - 2))).toUInt64
       let ixStart  := (s.readU16 (sysData + (2 + curIdx * 2))).toUInt64
       let p        := sysData + ixStart
       let numAccs  := (s.readU16 (p + 0)).toUInt64
       let accBytes := numAccs * 33
       accKey s sysvarIx = sysvarInstructionsId ∧
       readPubkey s (p + 3) = readPubkey s (AccountView.dataPtr ctx + BookOff.dex) ∧
       readPubkey s (p + 102) = accKey s lpPfl ∧
       readPubkey s (p + 168) = accKey s ctx ∧
       readPubkey s (p + 2 + accBytes) = readPubkey s (AccountView.dataPtr ctx + BookOff.percolatorProg) ∧
       s.readU8 (p + (36 + accBytes)) = IxOp.tradeWithMatcher) := by
  unfold LimitMatcher.handleFillOrders at h
  rcases (do_bind_pure_ok_iff (PureM.parseStrict3 input PErr.aliasedAccounts) ..).mp h with
    ⟨⟨ctx, sysvarIx, lpPfl, ix, progId⟩, hP, k⟩
  skipGuard k
  rw [do_bind_pure_ok_iff (PureM.isWritable ctx)] at k; rcases k with ⟨_, _, k⟩
  skipGuard k
  -- `ctx` owner, dataLen, magic, paused:
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, s1, hCtxO, k⟩; rcases (pubkeyEq_ok_iff ..).mp hCtxO with ⟨rfl, hS1⟩; subst s1
  guard k with hCtxOB
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, s1, hCtxL, k⟩; unfold AccountView.dataLen at hCtxL; rcases do_rawReadU64_ok hCtxL with ⟨rfl, hS1⟩; subst s1
  guard k with hCtxLB
  have k := LeanSVM.Verify.bind_loadU32_ok k
  guard k with hCtxMB
  have k := LeanSVM.Verify.bind_loadU8_ok k
  guard k with hCtxPB
  -- `lpPfl` owner, dataLen, magic, dex, owner, matcherCtx:
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, s1, hLpO, k⟩; rcases (pubkeyEq_ok_iff ..).mp hLpO with ⟨rfl, hS1⟩; subst s1
  guard k with hLpOB
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, s1, hLpL, k⟩; unfold AccountView.dataLen at hLpL; rcases do_rawReadU64_ok hLpL with ⟨rfl, hS1⟩; subst s1
  guard k with hLpLB
  have k := LeanSVM.Verify.bind_loadU32_ok k
  guard k with hLpMB
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, s1, hLpDex, k⟩; rcases (pubkeyEq_ok_iff ..).mp hLpDex with ⟨rfl, hS1⟩; subst s1
  guard k with hLpDexB
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, s1, hLpOwn, k⟩; rcases (pubkeyEq_ok_iff ..).mp hLpOwn with ⟨rfl, hS1⟩; subst s1
  guard k with hLpOwnB
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, s1, hLpMc, k⟩; rcases (pubkeyEq_ok_iff ..).mp hLpMc with ⟨rfl, hS1⟩; subst s1
  guard k with hLpMcB
  -- `checkCallerIsPercolatorTradeWithMatcher`:
  rw [do_bind_ok_iff] at k; rcases k with ⟨⟨⟩, s1, hCaller, _⟩
  have ⟨_, hSysKey, _, _, hTopDex, hTopLp, hTopCtx, hTopProg, _, hTopOp⟩ :=
    checkCallerIsPercolatorTradeWithMatcher_ok hCaller
  exact ⟨ctx, sysvarIx, lpPfl, ix, progId, hP,
    of_decide_eq_true hCtxOB, beq_iff_eq.mp hCtxLB, beq_iff_eq.mp hCtxMB, beq_iff_eq.mp hCtxPB,
    of_decide_eq_true hLpOB, beq_iff_eq.mp hLpLB, beq_iff_eq.mp hLpMB,
    of_decide_eq_true hLpDexB, of_decide_eq_true hLpOwnB, of_decide_eq_true hLpMcB,
    hSysKey, hTopDex, hTopLp, hTopCtx, hTopProg, hTopOp⟩

private theorem u64_one_toNat : (1 : UInt64).toNat = 1 := rfl
private theorem u64_zero_toNat : (0 : UInt64).toNat = 0 := rfl

private theorem u64_not_lt {a b : UInt64} (h : ¬(a < b)) : b.toNat ≤ a.toNat :=
  Nat.le_of_not_lt fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)

private theorem u64_not_le {a b : UInt64} (h : ¬(a ≤ b)) : b.toNat < a.toNat :=
  Nat.lt_of_not_le fun hle => h (UInt64.le_iff_toNat_le.mpr hle)

private theorem if_pure {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then (pure a : SolanaM α) else pure b) = pure (if c then a else b) := by
  split <;> rfl

private theorem u64_min_toNat (a b : UInt64) : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  split <;> rename_i h
  · have : a.toNat < b.toNat := h; omega
  · have : ¬ (a.toNat < b.toNat) := h; omega

/-- The trigger executor caps the requested slippage by the band. With a
    nonzero maker limit and positive mark, a nonzero execution respects both
    the maker's limit and the mark on the appropriate side. -/
theorem limitMatcher_trigger_price_sound
    {buy : Bool} {mark maxDelta limit bps price : UInt64} {s t : SvmState}
    (room : bps ≠ 0 → 8 ≤ s.stackSp.toNat)
    (h : computeTriggerExecPrice buy mark maxDelta limit bps s = .ok price t) :
    let slip := min (mark.toNat * bps.toNat / BPS_DEN.toNat) maxDelta.toNat
    let raw := if buy then mark.toNat + slip else max 1 (mark.toNat - slip)
    let expected :=
      if limit = 0 then raw
      else if buy then
        if raw ≤ limit.toNat then raw else if mark.toNat ≤ limit.toNat then limit.toNat else 0
      else
        if limit.toNat ≤ raw then raw else if limit.toNat ≤ mark.toNat then limit.toNat else 0
    price.toNat = expected ∧ (bps = 0 → t = s) ∧
    (t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8) ∧
    (∀ x : UInt64, x < s.stackSp - 8 ∨ s.stackSp ≤ x → t.mem x = s.mem x) := by
  unfold computeTriggerExecPrice at h
  have peelSlip :
      ∃ (rawSlip : UInt64) (st : SvmState),
        rawSlip.toNat = mark.toNat * bps.toNat / BPS_DEN.toNat ∧
        (bps = 0 → st = s) ∧
        (st.stackSp = s.stackSp ∨ st.stackSp = s.stackSp - 8) ∧
        (∀ x : UInt64, x < s.stackSp - 8 ∨ s.stackSp ≤ x → st.mem x = s.mem x) ∧
        (let slip := if rawSlip < maxDelta then rawSlip else maxDelta
         let next := fun raw =>
           if (limit == 0) = true then pure raw
           else if buy = true then
             if raw ≤ limit then pure raw else if mark ≤ limit then pure limit else pure 0
           else if limit ≤ raw then pure raw else if limit ≤ mark then pure limit else pure 0
         if buy = true then checkedAdd64 mark slip >>= next
         else pure (if mark > slip then mark - slip else 1) >>= next) st = .ok price t := by
    by_cases hb : 0 < bps
    · simp only [hb, ↓reduceIte] at h
      step h with rawSlip st hSlip
      have hn : bps ≠ 0 := fun he => by subst bps; exact (by decide : ¬ (0 : UInt64) > 0) hb
      obtain ⟨_, he, hs, hm⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ (room hn) hSlip
      exact ⟨rawSlip, st, he, fun hz => (hn hz).elim, hs, hm, h⟩
    · have hn : bps = 0 := UInt64.toNat_inj.mp (by
        have := u64_not_lt hb
        rw [u64_zero_toNat] at this ⊢
        omega)
      simp only [hb, ↓reduceIte] at h
      obtain ⟨v, st, hp, hTail⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
      exact ⟨0, _, by simp [hn], fun _ => rfl, Or.inl rfl, fun _ _ => rfl, hTail⟩
  obtain ⟨rawSlip, st, hSlip, hZero, hSp, hMem, hTail⟩ := peelSlip
  let slip := if rawSlip < maxDelta then rawSlip else maxDelta
  have hSlipNat : slip.toNat = min (mark.toNat * bps.toNat / BPS_DEN.toNat) maxDelta.toNat := by
    rw [← hSlip]
    exact u64_min_toNat _ _
  let expected (raw : Nat) : Nat :=
    if limit = 0 then raw
    else if buy then
      if raw ≤ limit.toNat then raw else if mark.toNat ≤ limit.toNat then limit.toNat else 0
    else if limit.toNat ≤ raw then raw else if limit.toNat ≤ mark.toNat then limit.toNat else 0
  have hRaw {raw : UInt64} (he : raw.toNat =
      if buy then mark.toNat + slip.toNat else max 1 (mark.toNat - slip.toNat))
      (hTail : (if (limit == 0) = true then pure raw
        else if buy = true then
          if raw ≤ limit then pure raw else if mark ≤ limit then pure limit else pure 0
        else if limit ≤ raw then pure raw else if limit ≤ mark then pure limit else pure 0 :
        SolanaM UInt64) st = .ok price t) :
      price.toNat = expected (if buy then mark.toNat + slip.toNat else max 1 (mark.toNat - slip.toNat)) ∧
      (bps = 0 → t = s) ∧ (t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8) ∧
      (∀ x : UInt64, x < s.stackSp - 8 ∨ s.stackSp ≤ x → t.mem x = s.mem x) := by
    simp only [if_pure] at hTail
    obtain ⟨hPrice, rfl⟩ := (pure_ok_iff ..).mp hTail
    refine ⟨?_, hZero, hSp, hMem⟩
    rw [← he, hPrice]
    simp only [expected, beq_iff_eq, UInt64.le_iff_toNat_le]
    repeat (first | split | rfl)
  rw [← hSlipNat]
  cases hb : buy
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hTail
    obtain ⟨raw, st', hPure, runTail⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨hVal, hState⟩ := (pure_ok_iff ..).mp hPure
    subst raw
    subst st'
    have he : (if mark > slip then mark - slip else 1).toNat =
        if buy then mark.toNat + slip.toNat else max 1 (mark.toNat - slip.toNat) := by
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hc : slip < mark
      · have hn := UInt64.lt_iff_toNat_lt.mp hc
        rw [ite_eq_left hc, u64_sub_toNat_noWrap (Nat.le_of_lt hn), Nat.max_eq_right (by omega)]
      · have hn := u64_not_lt hc
        rw [ite_eq_right hc, u64_one_toNat, Nat.sub_eq_zero_of_le hn]
        rfl
    simpa only [expected, hb] using hRaw he (by simpa only [hb, Bool.false_eq_true, ↓reduceIte] using runTail)
  · simp only [hb, ↓reduceIte] at hTail
    obtain ⟨raw, st', hAdd, runTail⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨_, _, he, hs⟩ := (checkedAdd64_ok_iff ..).mp hAdd
    subst st'
    simpa only [expected, hb] using hRaw (by simp only [hb, ↓reduceIte]; exact he)
      (by simpa only [hb, ↓reduceIte] using runTail)

private theorem continueOnFill {c : Prop} [Decidable c] {next : SolanaM Bool} {s t : SvmState}
    (h : (if c then pure false else next) s = .ok true t) :
    ¬ c ∧ next s = .ok true t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, bad⟩ | good
  · have := ((pure_ok_iff ..).mp bad).1
    contradiction
  · exact good

private theorem optionalFillChecks {p q r u : Prop}
    [Decidable p] [Decidable q] [Decidable r] [Decidable u]
    {next : SolanaM Bool} {s t : SvmState}
    (h : (if p then
      if q then pure false else if r then pure false else if u then pure false else next
      else next) s = .ok true t) : next s = .ok true t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
  · exact (continueOnFill (continueOnFill (continueOnFill h).2).2).2
  · exact h

/-- A successful compiled stop-loss or take-profit fill has the appropriate
    mark trigger. Equality with the trigger fires on either side. -/
theorem limitMatcher_stop_trigger_direction {book offer qOff idx now : UInt64} {s t : SvmState}
    (h : tryFillOrderSlot book offer qOff idx now s = .ok true t) :
    let order := orderPtrAt book idx
    let buy := s.readU8 (order + OrdOff.makerIsBuy) ≠ 0
    let mark := s.readU64 (offer + 32)
    let trigger := s.readU64 (order + OrdOff.triggerPrice)
    let kind := s.readU8 (order + OrdOff.orderType)
    (kind = OrdType.stopLoss → (buy → trigger ≤ mark) ∧ (¬ buy → mark ≤ trigger)) ∧
    (kind = OrdType.takeProfit → (buy → mark ≤ trigger) ∧ (¬ buy → trigger ≤ mark)) := by
  unfold tryFillOrderSlot at h
  readByte h
  obtain ⟨_, h⟩ := continueOnFill h
  readWord h
  readWord h
  obtain ⟨_, h⟩ := continueOnFill h
  readWord h
  obtain ⟨_, h⟩ := continueOnFill h
  readWord h
  obtain ⟨_, h⟩ := continueOnFill h
  iterate 2 (readByte h)
  iterate 4 (readWord h)
  readByte h
  obtain ⟨_, h⟩ := continueOnFill h
  readByte h
  obtain ⟨_, h⟩ := continueOnFill h
  readByte h
  obtain ⟨_, h⟩ := continueOnFill h
  readByte h
  iterate 3 (readWord h)
  skipStep h
  have h := optionalFillChecks h
  dsimp only
  have hLimitSL : (OrdType.stopLoss == OrdType.limit) = false := by decide
  have hLimitTP : (OrdType.takeProfit == OrdType.limit) = false := by decide
  have hTpSL : (OrdType.takeProfit == OrdType.stopLoss) = false := by decide
  constructor
  · intro hType
    simp only [hType, hLimitSL, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hf, _⟩ := continueOnFill h
    constructor
    · intro hb
      have hb' := bne_iff_ne.mpr hb
      simp only [hb', ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at hf
      exact Classical.not_not.mp hf
    · intro hb
      have hb' : (s.readU8 (orderPtrAt book idx + OrdOff.makerIsBuy) != 0) = false :=
        Bool.eq_false_iff.mpr (fun h => hb (bne_iff_ne.mp h))
      simp [hb'] at hf
      exact hf
  · intro hType
    simp only [hType, hLimitTP, hTpSL, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hf, _⟩ := continueOnFill h
    constructor
    · intro hb
      have hb' := bne_iff_ne.mpr hb
      simp only [hb', ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at hf
      exact Classical.not_not.mp hf
    · intro hb
      have hb' : (s.readU8 (orderPtrAt book idx + OrdOff.makerIsBuy) != 0) = false :=
        Bool.eq_false_iff.mpr (fun h => hb (bne_iff_ne.mp h))
      simp [hb'] at hf
      exact hf

end Limit


section Amm
open OracleAmmMatcher OracleAdapter

private theorem u64_add_nw {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

private theorem readU64_writeU32_disjoint (s : SvmState) (a b : UInt64) (v : UInt32)
    (ha : a.toNat + 4 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) (hDisj : a.toNat + 4 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    (s.writeU32 a v).readU64 b = s.readU64 b :=
  readU64_eq_of_memEqRange hb (memEqRange_of_memEqOutside_span (fun x hx => mem_writeU32_outside s a x v ha hx) hDisj)

private theorem amm_trailing_stores_readback (d execPrice fillQty reqSeq : UInt64) (s0 s' : SvmState)
    (hdNW : d.toNat + 32 ≤ 2 ^ 64)
    (hTail : (do storeU64 d AmmOff.quotesBase execPrice; storeU64 d (AmmOff.quotesBase + 8) fillQty
                 storeU32 d AmmOff.magic MAGIC_MRET; storeU32 d AmmOff.status 0; storeU64 d AmmOff.seq reqSeq) s0 = .ok () s') :
    s'.readU64 (d + AmmOff.quotesBase) = execPrice ∧ s'.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty := by
  simp only [bind_ok_iff, storeU64_ok_iff, storeU32_ok_iff] at hTail
  rcases hTail with ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, rfl⟩
  have h0  : (d + AmmOff.magic).toNat = d.toNat := by change (d + 0).toNat = d.toNat; rw [u64_add_0]
  have h4  : (d + AmmOff.status).toNat = d.toNat + 4 := u64_add_nw (by change d.toNat + 4 < 2 ^ 64; omega)
  have h8  : (d + AmmOff.seq).toNat = d.toNat + 8 := u64_add_nw (by change d.toNat + 8 < 2 ^ 64; omega)
  have h16 : (d + AmmOff.quotesBase).toNat = d.toNat + 16 := u64_add_nw (by change d.toNat + 16 < 2 ^ 64; omega)
  have h24 : (d + (AmmOff.quotesBase + 8)).toNat = d.toNat + 24 := u64_add_nw (by change d.toNat + 24 < 2 ^ 64; omega)
  have h8n : (8 : UInt64).toNat = 8 := rfl
  constructor
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inl (by omega)),
        readU64_writeU32_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        readU64_writeU32_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        SvmState.readU64_writeU64_same]
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inl (by omega)),
        readU64_writeU32_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        readU64_writeU32_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        SvmState.readU64_writeU64_same]

private theorem amm_jp_readback {c c2 : Prop} [Decidable c] [Decidable c2] {A B C D E F G : SolanaM Unit}
    (d execPrice fillQty reqSeq : UInt64) (s0 s' : SvmState) (hdNW : d.toNat + 32 ≤ 2 ^ 64)
    (h : (let tail : SolanaM Unit := do
            storeU64 d AmmOff.quotesBase execPrice; storeU64 d (AmmOff.quotesBase + 8) fillQty
            storeU32 d AmmOff.magic MAGIC_MRET; storeU32 d AmmOff.status 0; storeU64 d AmmOff.seq reqSeq
          SolanaM.require (execPrice > 0 && execPrice <= MAX_PRICE) PErr.invalidParams >>= fun _ =>
          if c then (A >>= fun _ => B >>= fun _ => C >>= fun _ => D >>= fun _ => E >>= fun _ => F >>= fun _ => tail)
          else if c2 then (G >>= fun _ => tail) else tail) s0 = .ok () s') :
    s'.readU64 (d + AmmOff.quotesBase) = execPrice ∧ s'.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty ∧
    0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat := by
  rcases LeanSVM.Verify.bind_require_ok h with ⟨hPB, h⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at hPB
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩; rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩; rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩; rcases (bind_ok_iff ..).mp h with ⟨_, _, _, hT⟩
    have ⟨h1, h2⟩ := amm_trailing_stores_readback d execPrice fillQty reqSeq _ s' hdNW hT; exact ⟨h1, h2, hPB.1, hPB.2⟩
  · by_cases hc2 : c2 <;> simp only [hc2, ↓reduceIte] at h
    · rcases (bind_ok_iff ..).mp h with ⟨_, _, _, hT⟩
      have ⟨h1, h2⟩ := amm_trailing_stores_readback d execPrice fillQty reqSeq _ s' hdNW hT; exact ⟨h1, h2, hPB.1, hPB.2⟩
    · have ⟨h1, h2⟩ := amm_trailing_stores_readback d execPrice fillQty reqSeq _ s' hdNW h; exact ⟨h1, h2, hPB.1, hPB.2⟩

private theorem peel_if_req_jp {β : Type} {c p : Bool} {e : UInt64} {f : Unit → SolanaM β}
    {s s' : SvmState} {r : β}
    (h : (if c = true then SolanaM.require p e >>= f else f ()) s = .ok r s') :
    (c = true → p = true) ∧ f () s = .ok r s' := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨fun hc => (by cases hc), h⟩
  · simp only [↓reduceIte] at h
    rcases LeanSVM.Verify.bind_require_ok h with ⟨hp, h'⟩
    exact ⟨fun _ => hp, h'⟩


/-- The exact oracle validation performed before either inventory branch. -/
def AmmFeedAccepted (slot : Ptr) (feed : AccountView) (afterConfidence : SvmState) : Prop :=
  ∃ (beforeClock beforeParse afterParse : SvmState)
    (clockSlot clockTs feedPrice confidence maxConfidence : UInt64),
    getClockSlotAndTs beforeClock = .ok (clockSlot, clockTs) beforeParse ∧
    parseOracleFeed feed (slot + AmmSlotOff.feedAccount) (slot + AmmSlotOff.feedOwner)
      (slot + AmmSlotOff.feedId) (beforeParse.readU8 (slot + AmmSlotOff.feedType))
      ((beforeParse.readU8 (slot + AmmSlotOff.flags) &&& 1) != 0) false
      (beforeParse.readU64 (slot + AmmSlotOff.maxFeedAge)) clockSlot clockTs beforeParse =
        .ok (feedPrice, confidence) afterParse ∧
    mulDiv64 feedPrice (beforeParse.readU64 (slot + AmmSlotOff.maxConfBps)) BPS_DEN afterParse =
      .ok maxConfidence afterConfidence ∧ confidence ≤ maxConfidence

private theorem findPflLegSlotLoop_pure (fData mid i : UInt64) :
    PureM (OracleAmmMatcher.findPflLegSlotLoop fData mid i) := by
  intro s r s' h; unfold OracleAmmMatcher.findPflLegSlotLoop at h; split at h
  · readByte h; readWord h; split at h
    · exact ((pure_ok_iff _ _ _ _).mp h).2
    · exact findPflLegSlotLoop_pure fData mid (i + 1) _ r s' h
  · exact ((pure_ok_iff _ _ _ _).mp h).2
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by
  have hMax : MAX_LEGS.toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
  have hLt : i.toNat < 8 := by rw [← hMax]; exact UInt64.lt_iff_toNat_lt.mp ‹i < MAX_LEGS›
  have := u64_add_nw (a := i) (b := 1) (by omega); omega

/-- Quantity, price and band bounds measured at the compiled quote stores. -/
def AmmQuoteBounds (d slot portfolio : Ptr) (mid maxQty mark maxMove : UInt64)
    (mode takerLong : UInt8) (s t maxFillState : SvmState) : Prop :=
    ∃ (invSlot : UInt64) (deltaState afterDelta : SvmState) (delta : UInt64),
      findPflLegSlotLoop portfolio mid 0 s = .ok invSlot s ∧
      mulDiv64 mark maxMove BPS_DEN deltaState = .ok delta afterDelta ∧
      let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
      let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
      let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
      let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
      let reducing := (buying && side == SIDE_LONG && inv > 0) ||
        (!buying && side == SIDE_SHORT && inv > 0)
      let cap := (maxFillState.readU64 (slot + AmmSlotOff.maxFillQty)).toNat
      let raw := min maxQty.toNat cap
      let qty := (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat
      let price := (t.readU64 (d + AmmOff.quotesBase)).toNat
      let lo := if delta.toNat < mark.toNat then mark.toNat - delta.toNat else 1
      0 < price ∧ price ≤ MAX_PRICE.toNat ∧
      (8 ≤ deltaState.stackSp.toNat → delta.toNat = mark.toNat * maxMove.toNat / BPS_DEN.toNat) ∧
      (reducing = true → qty = min raw inv.toNat ∧ 0 < qty) ∧
      (reducing = false → qty = raw ∧
        (buying = true → mark.toNat ≤ price) ∧ (buying = false → price ≤ mark.toNat) ∧
        (mode ≠ 1 → lo ≤ price ∧ price ≤ mark.toNat + delta.toNat))

private theorem skipVolume {c stale prior : Prop} [Decidable c] [Decidable stale] [Decidable prior]
    {decay sample : SolanaM UInt64} {cap : UInt64 → UInt64}
    {combine : UInt64 → UInt64 → UInt64}
    {next : UInt64 → SolanaM Unit} {s t : SvmState}
    (h : (if c then
      let stepSample := fun dec =>
        let finish := fun inst => pure (combine dec inst) >>= next
        if prior then sample >>= (fun x => pure (cap x) >>= finish) else pure 0 >>= finish
      if stale then pure 0 >>= stepSample else decay >>= stepSample
      else pure 0 >>= next) s = .ok () t) : Reaches next () t :=
  reachesIf (fun h =>
    reachesThen (reachesIf reachesStep reachesStep h) fun _ _ h =>
      reachesThen (reachesIf (reachesBind fun _ _ => reachesStep) reachesStep h) fun _ _ => reachesStep)
    reachesStep h

private theorem ammQuoteFacts
    {d slot portfolio : Ptr} {feed : AccountView} {seq mid maxQty mark maxMove slotIdx count : UInt64}
    {mode takerLong ramp : UInt8} {s t : SvmState}
    (hSpan : d.toNat + 32 ≤ 2 ^ 64) (hMark : 0 < mark)
    (h : oracleAmmQuoteBody d slot portfolio feed seq mid maxQty mark maxMove slotIdx count
      mode takerLong ramp s = .ok () t) :
    ∃ afterConfidence, AmmFeedAccepted slot feed afterConfidence ∧
      AmmQuoteBounds d slot portfolio mid maxQty mark maxMove mode takerLong s t afterConfidence := by
  unfold oracleAmmQuoteBody at h
  readOnly h using (findPflLegSlotLoop_pure _ _ _) with invSlot hSlot
  have h := readIf (fun _ _ h => do_readU8_ok h) (fun _ _ h => (pure_ok_iff ..).mp h) h
  have h := readIf (fun _ _ h => do_readU64_ok h) (fun _ _ h => (pure_ok_iff ..).mp h) h
  readWord h
  readWord h
  as_aux_lemma =>
    step h with equity beforeClock hEquity
    obtain ⟨⟨clockSlot, clockTs⟩, beforeParse, hClock, h⟩ := (bind_ok_iff ..).mp h
    readByte h
    readByte h
    readWord h
    readWord h
    obtain ⟨⟨feedPrice, confidence⟩, afterParse, hFeed, h⟩ := (bind_ok_iff ..).mp h
    step h with maxConfidence maxFillState hMaxConf
    guard h with hConf
    as_aux_lemma =>
      refine ⟨maxFillState, ⟨beforeClock, beforeParse, afterParse, clockSlot, clockTs,
        feedPrice, confidence, maxConfidence, hClock, hFeed, hMaxConf, of_decide_eq_true hConf⟩, ?_⟩
      iterate 4 (readWord h)
      obtain ⟨confPad, deltaState, h⟩ := reachesIf reachesStep reachesStep h
      step h with delta afterDelta hDelta
      step h with hi bandState hHi
      have hHiNat := (checkedAdd64_ok_iff ..).mp hHi |>.2.2.1
      have hDeltaNat (hr : 8 ≤ deltaState.stackSp.toNat) :=
        (Math.mulDiv64_ok_spec _ _ _ _ _ _ hr hDelta).2.1
      refine ⟨invSlot, deltaState, afterDelta, delta, hSlot, hDelta, ?_⟩
      dsimp only
      skipStep h -- EWMA decay slots (load and conversion)
      as_aux_lemma =>
        readWord h -- previous feed price
        obtain ⟨_, _, h⟩ := reachesIf
          (fun h => reachesBind (fun _ _ => reachesBind (fun _ _ => reachesStep)) h)
          (reachesHere (x := ())) h
        iterate 5 (skipStep h)
        obtain ⟨_, _, h⟩ := skipVolume
          (cap := fun x => if x < BPS_DEN then x else BPS_DEN)
          (combine := fun dec inst => if dec + inst < BPS_DEN then dec + inst else BPS_DEN) h
        as_aux_lemma =>
          obtain ⟨_, _, h⟩ := reachesIf (fun h =>
            reachesThen (reachesIf reachesStep
              (reachesIf (reachesBind fun _ _ => reachesStep) (reachesBind fun _ _ => reachesStep)) h)
              fun _ _ => reachesIf (reachesBind fun _ _ => reachesIf reachesStep reachesStep) reachesStep)
            reachesStep h
          as_aux_lemma =>
            let buying : Bool := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
            let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
            let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
            let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
            let reducing : Bool := (buying && side == SIDE_LONG && inv > 0) ||
              (!buying && side == SIDE_SHORT && inv > 0)
            let maxFill := maxFillState.readU64 (slot + AmmSlotOff.maxFillQty)
            let raw := if maxQty < maxFill then maxQty else maxFill
            have hRaw : raw.toNat = min maxQty.toNat maxFill.toNat := u64_min_toNat _ _
            have hLo : (if mark > delta then mark - delta else 1).toNat =
                if delta.toNat < mark.toNat then mark.toNat - delta.toNat else 1 := by
              by_cases hc : delta < mark
              · have hn := UInt64.lt_iff_toNat_lt.mp hc
                simp only [hc, hn, ↓reduceIte]
                exact u64_sub_toNat_noWrap (Nat.le_of_lt hn)
              · have hn := u64_not_lt hc
                simp [hc, show ¬ delta.toNat < mark.toNat by omega, u64_one_toNat]
            change _ ∧ _ ∧ _ ∧ (reducing = true → _) ∧ (reducing = false → _)
            by_cases hRed : reducing = true
            · as_aux_lemma =>
                simp only [reducing, side, inv, leg, buying] at hRed
                simp only [hRed, ↓reduceIte, Bool.true_and] at h
                skipGuard h
                guard h with hqPos
                have hPositive : 0 < (if decide (raw > inv) = true then inv else raw).toNat :=
                  UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hqPos)
                skipStep h
                skipStep h
                obtain ⟨price, _, h⟩ := reachesIf
                  (reachesBind fun _ _ h =>
                    reachesThen (reachesIf (reachesBind fun _ _ => reachesStep)
                      (reachesBind fun _ _ => reachesStep) h)
                      fun _ _ => reachesIf reachesStep (reachesBind fun _ _ => reachesStep))
                  (fun h => reachesThen (reachesIf (reachesBind fun _ _ => reachesStep)
                    (reachesBind fun _ _ => reachesStep) h)
                    fun _ _ => reachesIf reachesStep (reachesBind fun _ _ => reachesStep)) h
                have ⟨hp, hq, hpos, hmax⟩ := amm_jp_readback d price _ seq _ _ hSpan h
                refine ⟨hp ▸ hpos, hp ▸ hmax, hDeltaNat, fun _ => ?_, ?_⟩
                · rw [hq, ← hRaw]
                  constructor
                  · change (if decide (raw > inv) = true then inv else raw).toNat = min raw.toNat inv.toNat
                    by_cases hc : inv < raw
                    · simp [hc, Nat.min_eq_right (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hc))]
                    · simp [hc, Nat.min_eq_left (u64_not_lt hc)]
                  · exact hPositive
                · simp [reducing, side, inv, leg, buying, hRed]
            · as_aux_lemma =>
                have hFalse : reducing = false := Bool.eq_false_iff.mpr hRed
                have hz := hFalse
                simp only [reducing, side, inv, leg, buying] at hz
                simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at h
                readByte h
                skipGuard h
                skipStep h -- post-fill inventory
                skipGuard h
                readWord h
                obtain ⟨_, _, h⟩ := reachesIf
                  (reachesBind fun _ _ => reachesBind fun _ _ => reachesStep)
                  (reachesHere (x := ())) h
                iterate 5 (skipStep h) -- skew, base spread, linear impact, quadratic coefficient
                obtain ⟨_, _, h⟩ := reachesIf
                  (reachesBind fun _ _ => reachesBind fun _ _ => reachesStep) reachesStep h
                iterate 2 (skipStep h) -- cross-beta cap and correlation group
                obtain ⟨_, _, h⟩ := reachesIf
                  (reachesBind fun _ _ => reachesBind fun _ _ =>
                    reachesIf (reachesBind fun _ _ => reachesIf reachesStep reachesStep) reachesStep)
                  reachesStep h
                iterate 2 (skipStep h) -- toxic flow cap and volatility multiplier
                obtain ⟨_, _, h⟩ := reachesIf (reachesBind fun _ _ => reachesStep) reachesStep h
                obtain ⟨_, _, h⟩ := reachesIf (reachesBind fun _ _ => reachesStep) reachesStep h
                skipStep h -- basis surcharge multiplier
                obtain ⟨_, _, h⟩ := reachesIf
                  (reachesBind fun _ _ => reachesBind fun _ _ => reachesStep) reachesStep h
                iterate 8 (skipStep h) -- market fee and checked edge sums
                cases hb : buying
                · have hb' := hb
                  simp only [buying] at hb'
                  simp only [hb', Bool.false_eq_true, ↓reduceIte] at h
                  guard h with hConfPad
                  step h with edge priceState hEdge
                  guard h with hPositive
                  obtain ⟨hFloor, h⟩ := peel_if_req_jp h
                  readOnly h using (PureM.pure _) with price hPrice
                  have hPriceEq := ((pure_ok_iff ..).mp hPrice).1
                  subst price
                  have ⟨hp, hq, hpos, hmax⟩ := amm_jp_readback d _ _ seq _ _ hSpan h
                  refine ⟨hp ▸ hpos, hp ▸ hmax, hDeltaNat, by simp [hFalse], fun _ => ?_⟩
                  rw [hp, hq, hRaw]
                  refine ⟨rfl, ?_⟩
                  have hLoLe : (if mark < feedPrice then mark else feedPrice).toNat ≤ mark.toNat := by
                    rw [u64_min_toNat]; exact Nat.min_le_left _ _
                  have hConfLe : confPad.toNat ≤ (if mark < feedPrice then mark else feedPrice).toNat :=
                    Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hConfPad))
                  have hEdgeLe : edge.toNat ≤ ((if mark < feedPrice then mark else feedPrice) - confPad).toNat :=
                    Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hPositive))
                  have hBidLe : (((if mark < feedPrice then mark else feedPrice) - confPad) - edge).toNat ≤ mark.toNat := by
                    rw [u64_sub_toNat_noWrap hEdgeLe, u64_sub_toNat_noWrap hConfLe]
                    exact Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Nat.sub_le ..) hLoLe)
                  refine ⟨?_, fun _ => hBidLe, fun hm => ⟨?_, ?_⟩⟩
                  · intro hTrue
                    change buying = true at hTrue
                    rw [hb] at hTrue
                    cases hTrue
                  · exact hLo ▸ UInt64.le_iff_toNat_le.mp (of_decide_eq_true (hFloor (bne_iff_ne.mpr hm)))
                  · exact Nat.le_trans hBidLe (Nat.le_add_right ..)
                · have hb' := hb
                  simp only [buying] at hb'
                  simp only [hb', ↓reduceIte] at h
                  step h with ref refState hRef
                  skipStep h -- spread delta
                  step h with ask askState hAsk
                  obtain ⟨hCeil, h⟩ := peel_if_req_jp h
                  readOnly h using (PureM.pure _) with price hPrice
                  have hPriceEq := ((pure_ok_iff ..).mp hPrice).1
                  subst price
                  have ⟨hp, hq, hpos, hmax⟩ := amm_jp_readback d _ _ seq _ _ hSpan h
                  refine ⟨hp ▸ hpos, hp ▸ hmax, hDeltaNat, by simp [hFalse], fun _ => ?_⟩
                  rw [hp, hq, hRaw]
                  refine ⟨rfl, ?_⟩
                  have hr := (checkedAdd64_ok_iff ..).mp hRef |>.2.2.1
                  have ha := (checkedAdd64_ok_iff ..).mp hAsk |>.2.2.1
                  have hRefLe : mark.toNat ≤ (if mark > feedPrice then mark else feedPrice).toNat := by
                    split <;> rename_i hc
                    · exact Nat.le_refl _
                    · exact u64_not_lt hc
                  have hAskGe : mark.toNat ≤ ask.toNat := by omega
                  refine ⟨fun _ => hAskGe, ?_, fun hm => ⟨?_, ?_⟩⟩
                  · intro hFalse
                    change buying = false at hFalse
                    rw [hb] at hFalse
                    cases hFalse
                  · rw [← hLo]
                    split <;> rename_i hc
                    · rw [u64_sub_toNat_noWrap (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hc))]
                      omega
                    · have := UInt64.lt_iff_toNat_lt.mp hMark
                      rw [u64_zero_toNat] at this
                      change 1 ≤ ask.toNat
                      omega
                  · rw [← hHiNat]
                    exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true (hCeil (bne_iff_ne.mpr hm)))

/-- Stale, invalid or over-wide feeds cannot reach the quote stores in either branch. -/
theorem oracleAmm_blackout_fail_closed
    {d slot portfolio : Ptr} {feed : AccountView} {seq mid maxQty mark maxMove slotIdx count : UInt64}
    {mode takerLong ramp : UInt8} {s t : SvmState}
    (hSpan : d.toNat + 32 ≤ 2 ^ 64) (hMark : 0 < mark)
    (h : oracleAmmQuoteBody d slot portfolio feed seq mid maxQty mark maxMove slotIdx count
      mode takerLong ramp s = .ok () t) : ∃ afterConfidence, AmmFeedAccepted slot feed afterConfidence := by
  obtain ⟨st, hf, _⟩ := ammQuoteFacts hSpan hMark h
  exact ⟨st, hf⟩

/-- An increasing fill uses the exact quantity cap. Modes 0 and 4 must pass
    the price band, while mode 1 quotes remain subject to the positive price
    and protocol maximum checks. -/
theorem oracleAmm_nonReducing_clamp_exact
    {d slot portfolio : Ptr} {feed : AccountView} {seq mid maxQty mark maxMove slotIdx count : UInt64}
    {mode takerLong ramp : UInt8} {s t : SvmState}
    (hSpan : d.toNat + 32 ≤ 2 ^ 64) (hMark : 0 < mark)
    (h : oracleAmmQuoteBody d slot portfolio feed seq mid maxQty mark maxMove slotIdx count
      mode takerLong ramp s = .ok () t) :
    ∃ afterConfidence, AmmFeedAccepted slot feed afterConfidence ∧
      AmmQuoteBounds d slot portfolio mid maxQty mark maxMove mode takerLong s t afterConfidence :=
  ammQuoteFacts hSpan hMark h

/-- The stored increasing bid is at most the mark and the stored increasing
    ask is at least the mark. The inventory slot is tied to the compiled scan. -/
theorem oracleAmm_spread_edge_nonneg
    {d slot portfolio : Ptr} {feed : AccountView} {seq mid maxQty mark maxMove slotIdx count : UInt64}
    {mode takerLong ramp : UInt8} {s t : SvmState}
    (hSpan : d.toNat + 32 ≤ 2 ^ 64) (hMark : 0 < mark)
    (h : oracleAmmQuoteBody d slot portfolio feed seq mid maxQty mark maxMove slotIdx count
      mode takerLong ramp s = .ok () t) :
    ∃ invSlot, findPflLegSlotLoop portfolio mid 0 s = .ok invSlot s ∧
      let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
      let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
      let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
      let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
      let reducing := (buying && side == SIDE_LONG && inv > 0) ||
        (!buying && side == SIDE_SHORT && inv > 0)
      let price := (t.readU64 (d + AmmOff.quotesBase)).toNat
      reducing = false →
        (buying = false → price ≤ mark.toNat) ∧ (buying = true → mark.toNat ≤ price) := by
  obtain ⟨_, _, idx, _, _, _, hSlot, _, _, _, _, _, hNonReducing⟩ :=
    ammQuoteFacts hSpan hMark h
  exact ⟨idx, hSlot, fun hr => ⟨(hNonReducing hr).2.2.1, (hNonReducing hr).2.1⟩⟩


end Amm

section Vault
open PercolatorVault LeanSVM.CPI

private theorem pvCheckPure (vault : AccountView) (prog : Ptr) : PureM (checkPvVault vault prog) := by
  unfold checkPvVault
  exact PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.dataLen _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.loadU32 _ _) fun _ => PureM.require _ _

private theorem pvTokenCheckPure (tok : AccountView) : PureM (checkSplTokenProg tok) := by
  unfold checkSplTokenProg
  exact PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ =>
  PureM.require _ _

private theorem pvTokenOwnerPure (p : Ptr) : PureM (checkSplTokenOwnerPtr p) := by
  unfold checkSplTokenOwnerPtr
  exact PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ =>
  PureM.require _ _

/-- The init handler zeroes the vault, writes its magic and configuration, and
    calls portfolio initialization using the vault key and stored bump as PDA seeds.
    The authority is the PDA supplied to that CPI. -/
theorem percolatorVault_init_pins_authorities {input : Ptr} {s t : SvmState}
    (h : handleInitVault input s = .ok () t) :
    ∃ (vault payer dex pfl auth fee perc matcher : AccountView) (ix : LeanSVM.ByteSlice)
      (prog : Ptr) (zeroed written beforeCpi : SvmState),
      parseStrict8 input PErr.aliasedAccounts s =
        .ok (vault, payer, dex, pfl, auth, fee, perc, matcher, ix, prog) s ∧
      let d := vault.dataPtr
      let bump := s.readU8 (ix.ptr + 1)
      let count := s.readU8 (ix.ptr + 2)
      zeroWords d 0 (PvOff.size >>> 3) s = .ok () zeroed ∧
      (d.toNat + PvOff.size.toNat < 2 ^ 64 →
        ∀ x : UInt64, d.toNat + PvOff.totalShares.toNat ≤ x.toNat →
          x.toNat < d.toNat + PvOff.totalShares.toNat + 8 → zeroed.mem x = 0) ∧
      (do
        storeU32 d PvOff.magic MAGIC_PVAULT
        storeU8 d PvOff.pdaBump bump
        storeU8 d PvOff.allowedCount count
        pubkeyCopy (d + PvOff.percProg) perc.keyPtr
        pubkeyCopy (d + PvOff.dex) dex.keyPtr
        pubkeyCopy (d + PvOff.vaultPortfolio) pfl.keyPtr
        pubkeyCopy (d + PvOff.vaultFeeTok) fee.keyPtr
        pubkeyCopy (d + PvOff.allowedMatcherProg) matcher.keyPtr
        storeU64 d PvOff.lockupSlots (s.readU64 (ix.ptr + 4))
        storeU64 d PvOff.depositCap (s.readU64 (ix.ptr + 12))
        storeU64 d PvOff.minDeposit (s.readU64 (ix.ptr + 20))) zeroed = .ok () written ∧
      copyPvMarketsLoop (d + PvOff.allowedMarkets) (ix.ptr + 28) 0 count.toUInt64 written =
        .ok () beforeCpi ∧
      cpiInitPvPortfolio perc dex pfl auth vault.keyPtr bump beforeCpi = .ok () t := by
  unfold handleInitVault at h
  obtain ⟨⟨vault, payer, dex, pfl, auth, fee, perc, matcher, ix, prog⟩, hp, h⟩ :=
    (do_bind_pure_ok_iff (PureM.parseStrict8 _ _) ..).mp h
  skipGuard h
  readOnly h using (PureM.isSigner _) with sign run
  skipGuard h
  readOnly h using (PureM.isWritable _) with write run
  skipGuard h
  readOnly h using (PureM.pubkeyEq _ _) with own run
  skipGuard h
  readOnly h using (PureM.dataLen _) with len run
  skipGuard h
  have h := LeanSVM.Verify.bind_loadU32_ok h
  skipGuard h
  iterate 2 (readByte h)
  iterate 3 (readWord h)
  iterate 2 (skipGuard h)
  readOnly h using (PureM.isSigner _) with sign run
  skipGuard h
  readOnly h using (PureM.isExecutable _) with executable run
  skipGuard h
  iterate 2 (readOnly h using (PureM.pubkeyEq _ _) with equal run; skipGuard h)
  readOnly h using (PureM.dataLen _) with len run
  skipGuard h
  have h := LeanSVM.Verify.bind_loadU32_ok h
  skipGuard h
  readOnly h using (pvTokenOwnerPure _) with checked hToken
  readOnly h using (PureM.dataLen _) with len hLen
  skipGuard h
  readByte h
  readWord h
  skipGuard h
  iterate 3 (readOnly h using (PureM.pubkeyEq _ _) with equal hKey; skipGuard h)
  step h with checked zeroed hZero
  cases checked
  step h with a z₁ h₁
  step h with b z₂ h₂
  step h with c z₃ h₃
  step h with e z₄ h₄
  step h with f z₅ h₅
  step h with g z₆ h₆
  step h with j z₇ h₇
  step h with k z₈ h₈
  step h with l z₉ h₉
  step h with m z₁₀ h₁₀
  step h with n written h₁₁
  step h with u beforeCpi hMarkets
  refine ⟨vault, payer, dex, pfl, auth, fee, perc, matcher, ix, prog, zeroed, written,
    beforeCpi, hp, hZero, ?_, by
      cases n
      simp only [bind_ok_iff]
      exact ⟨a, z₁, h₁, b, z₂, h₂, c, z₃, h₃, e, z₄, h₄, f, z₅, h₅, g, z₆, h₆,
        j, z₇, h₇, k, z₈, h₈, l, z₉, h₉, m, z₁₀, h₁₀, h₁₁⟩,
    by cases u; exact hMarkets, h⟩
  intro span x hl hh
  have hsize : PvOff.size.toNat = 264 := rfl
  have hsh : PvOff.totalShares.toNat = 152 := rfl
  have hn : (PvOff.size >>> 3).toNat = 33 := rfl
  have hzero : (0 : UInt64).toNat = 0 := rfl
  exact (zeroWords_exact _ _ _ _ _ (by omega) hZero).2.1 x (by omega) (by omega)

private theorem freshReceiptJoin {α : Type} {magic : UInt32} {receipt : AccountView}
    {a b c d : SolanaM Unit} {existing : SolanaM α} {next : Unit → SolanaM α}
    {s t : SvmState} {v : α}
    (h : (if (magic == 0) = true then
      AccountView.isSigner receipt >>= fun signed =>
        SolanaM.require signed Err.missingRequiredSignature >>= fun _ =>
        a >>= fun _ => b >>= fun _ => c >>= fun _ => d >>= next
      else existing) s = .ok v t)
    (other : existing s = .ok v t → Reaches next v t) :
    (magic = 0 → s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧ Reaches next v t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨he, h⟩ | ⟨hn, h⟩
  · readOnly h using (PureM.isSigner _) with signed hSigned
    guard h with hs
    iterate 3 (skipStep h)
    exact ⟨fun _ => signerOk (hs ▸ hSigned), reachesStep h⟩
  · exact ⟨fun hz => (hn (beq_iff_eq.mpr hz)).elim, other h⟩

private theorem requireKeyReadOnly {α : Type} {p q : Ptr} {err : UInt64}
    {next : Unit → SolanaM α} {s t : SvmState} {v : α}
    (h : (pubkeyEq p q >>= fun eq => SolanaM.require eq err >>= next) s = .ok v t) :
    readPubkey s p = readPubkey s q ∧ next () s = .ok v t := by
  readOnly h using (PureM.pubkeyEq _ _) with eqKey heq
  guard h with hc
  exact ⟨of_decide_eq_true (((pubkeyEq_ok_iff ..).mp heq).1 ▸ hc), h⟩

private theorem symmetricNav {d mCtx : Ptr} {pfl perc : AccountView} {slot cap : UInt64}
    {s t : SvmState} (h : loadFreshPvNav d pfl perc mCtx slot s = .ok (cap, cap) t) :
    ∃ st, scanPvPflPosPnlLoop pfl.dataPtr mCtx slot 0 0 s = .ok 0 st := by
  unfold loadFreshPvNav at h
  iterate 2 (obtain ⟨_, h⟩ := requireKeyReadOnly h)
  readOnly h using (PureM.dataLen _) with len hLen
  skipGuard h
  have h := LeanSVM.Verify.bind_loadU32_ok h
  skipGuard h
  step h with pnl st hPnl
  iterate 2 (readWord h)
  step h with total afterTotal hTotal
  step h with nav afterNav hNav
  have ⟨he, _⟩ := (pure_ok_iff ..).mp h
  have hcap := (Prod.mk.inj he).1
  have hnav := (Prod.mk.inj he).2
  have hs := (checkedAdd64_ok_iff ..).mp hNav |>.2.2.1
  have hz : pnl.toNat = 0 := by rw [← hcap, ← hnav] at hs; omega
  have hp : pnl = 0 := UInt64.toNat_inj.mp hz
  exact ⟨st, hp ▸ hPnl⟩

def DepositChecks (input : Ptr) (s : SvmState) : Prop :=
    ∃ (n : UInt64) (vault receipt : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, prog) s ∧
      AccountView.nextCursor vault s = .ok receipt s ∧
      (s.readU32 (receipt.dataPtr + PvRecOff.magic) = 0 →
        s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧
      ∃ (pfl percProg : AccountView) (mCtx : Ptr) (slot cap : UInt64) (navIn navOut : SvmState),
        loadFreshPvNav vault.dataPtr pfl percProg mCtx slot navIn = .ok (cap, cap) navOut ∧
        ∃ scanOut, scanPvPflPosPnlLoop pfl.dataPtr mCtx slot 0 0 navIn = .ok 0 scanOut

private theorem depositChecks {input : Ptr} {s t : SvmState}
    (h : handleDepositVault input s = .ok () t) : DepositChecks input s := by
  unfold handleDepositVault at h
  obtain ⟨⟨n, vault, ix, prog⟩, hp, h⟩ := (do_bind_pure_ok_iff (PureM.parseIxOnly _) ..).mp h
  skipGuard h
  readOnly h using (PureM.nextCursor _) with receipt hReceipt
  iterate 8 (readOnly h using (PureM.nextCursor _) with acc cursorRun)
  iterate 10 (readOnly h using (PureM.requireNonDup _ _) with checked nonDupRun)
  readOnly h using (PureM.isSigner _) with signed signedRun
  skipGuard h
  iterate 2
    readOnly h using (PureM.isWritable _) with writable writableRun
    skipGuard h
  readOnly h using (pvCheckPure _ _) with checked checkRun
  iterate 2 (obtain ⟨_, h⟩ := requireKeyReadOnly h)
  readOnly h using (pvTokenCheckPure _) with checked tokenRun
  readWord h
  skipGuard h
  obtain ⟨_, h⟩ := requireKeyReadOnly h
  readOnly h using (PureM.dataLen _) with len lenRun
  skipGuard h
  have h := LeanSVM.Verify.bind_loadU32_ok h
  obtain ⟨hSig, _, _, h⟩ := freshReceiptJoin h (fun h => by
    skipGuard h
    obtain ⟨_, h⟩ := requireKeyReadOnly h
    exact reachesHere (x := ()) ((requireKeyReadOnly h).2))
  step h with slot clockState hClock
  obtain ⟨_, _, h⟩ := reachesIf reachesStep reachesStep h
  step h with mCtx ctxState hCtx
  iterate 3 (skipStep h)
  obtain ⟨⟨cap, nav⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
  guard h with hn
  have he := beq_iff_eq.mp hn
  subst nav
  exact ⟨n, vault, receipt, ix, prog, hp, hReceipt, hSig, _, _, mCtx, slot, cap, _, navOut, hNav, symmetricNav hNav⟩

private theorem payoutJoin {α : Type} {cap burn shares : UInt64} {next : UInt64 → SolanaM α}
    {s t : SvmState} {v : α}
    (h : (if (cap == 0) = true then pure 0 >>= next else mulDiv64 burn cap shares >>= next)
      s = .ok v t) :
    ∃ payout st, (cap = 0 → payout = 0) ∧ (cap ≠ 0 → mulDiv64 burn cap shares s = .ok payout st) ∧
      next payout st = .ok v t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨hc, h⟩ | ⟨hc, h⟩
  · obtain ⟨_, st, hZero, tail⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hZero
    exact ⟨0, _, fun _ => rfl, fun hn => (hn (beq_iff_eq.mp hc)).elim, tail⟩
  · obtain ⟨payout, st, hPay, tail⟩ := (bind_ok_iff ..).mp h
    exact ⟨payout, st, fun hz => (hc (beq_iff_eq.mpr hz)).elim, fun _ => hPay, tail⟩

def WithdrawChecks (input : Ptr) (s : SvmState) : Prop :=
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, prog) s ∧
      ∃ (pfl percProg : AccountView) (mCtx : Ptr) (slot cap nav : UInt64)
          (navIn navOut afterPayout afterBurn : SvmState) (payout : UInt64),
        loadFreshPvNav vault.dataPtr pfl percProg mCtx slot navIn = .ok (cap, nav) navOut ∧
        let burn := navOut.readU64 (ix.ptr + 1)
        let shares := navOut.readU64 (vault.dataPtr + PvOff.totalShares)
        0 < burn ∧ burn ≤ shares ∧ DEAD_PV_SHARES ≤ shares - burn ∧
        (cap = 0 → payout = 0) ∧
        (cap ≠ 0 → mulDiv64 burn cap shares navOut = .ok payout afterPayout) ∧
        storeU64 vault.dataPtr PvOff.totalShares (shares - burn) afterPayout = .ok () afterBurn ∧
        (8 ≤ navOut.stackSp.toNat →
          payout.toNat = pvWithdrawPayoutNat burn.toNat shares.toNat cap.toNat ∧
          payout.toNat ≤ cap.toNat)

private theorem withdrawChecks {input : Ptr} {s t : SvmState}
    (h : handleWithdrawVault input s = .ok () t) : WithdrawChecks input s := by
  unfold handleWithdrawVault at h
  obtain ⟨⟨n, vault, ix, prog⟩, hp, h⟩ := (do_bind_pure_ok_iff (PureM.parseIxOnly _) ..).mp h
  skipGuard h
  iterate 10 (skipStep h)
  iterate 11 (skipStep h)
  iterate 5 (skipStep h; skipGuard h)
  skipStep h -- vault validation
  iterate 2 (skipStep h; skipGuard h)
  skipStep h -- SPL program validation
  iterate 5 (skipStep h; skipGuard h)
  step h with slot clockState hClock
  iterate 3 (skipStep h)
  skipGuard h
  obtain ⟨_, _, h⟩ := reachesIf reachesStep reachesStep h
  step h with mCtx ctxState hCtx
  iterate 3 (skipStep h)
  obtain ⟨⟨cap, nav⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
  iterate 3 (readWord h)
  guard h with hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨payout, afterPayout, hz, hDiv, h⟩ := payoutJoin h
  obtain ⟨⟨⟩, afterBurn, hBurn, _⟩ := (bind_ok_iff ..).mp h
  have hle := UInt64.le_iff_toNat_le.mp hb.1.1.2
  have hTot := UInt64.le_iff_toNat_le.mp hb.1.2
  have hBurnTotal := Nat.le_trans hle hTot
  refine ⟨n, vault, ix, prog, hp, _, _, mCtx, slot, cap, nav, _, navOut, afterPayout,
    afterBurn, payout, hNav, hb.1.1.1, UInt64.le_iff_toNat_le.mpr hBurnTotal, hb.2, hz, hDiv,
    hBurn, fun room => ?_⟩
  have he : payout.toNat = pvWithdrawPayoutNat (navOut.readU64 (ix.ptr + 1)).toNat
      (navOut.readU64 (vault.dataPtr + PvOff.totalShares)).toNat cap.toNat := by
    by_cases hc : cap = 0
    · simp [hc, hz hc, pvWithdrawPayoutNat]
    · have htPos : (navOut.readU64 (vault.dataPtr + PvOff.totalShares)).toNat ≠ 0 := by
        have hbPos := UInt64.lt_iff_toNat_lt.mp hb.1.1.1
        rw [show (0 : UInt64).toNat = 0 from rfl] at hbPos
        omega
      simpa [pvWithdrawPayoutNat, htPos] using
        (Math.mulDiv64_ok_spec _ _ _ _ _ _ room (hDiv hc)).2.1
  exact ⟨he, he ▸ pv_withdraw_le_capital _ _ _ hBurnTotal⟩

/-- Deposit checks the receipt signature and uses symmetric NAV. Withdrawal deducts the
    requested shares and observes the floor-rounded pro-rata payout at its division site. -/
theorem percolatorVault_deposit_withdraw_nav_bounds {input : Ptr} {s t : SvmState} :
    (handleDepositVault input s = .ok () t → DepositChecks input s) ∧
    (handleWithdrawVault input s = .ok () t → WithdrawChecks input s) :=
  ⟨depositChecks, withdrawChecks⟩

end Vault


section Core
open Percolator.Core Percolator.Core.VaultOps Percolator.Core.Kernels
open Percolator.Verify.TypedChainComposition

private theorem signerPure (acc : AccountView) : PureM (AccountView.requireSigner acc) :=
  PureM.bind (PureM.isSigner _) fun _ => PureM.require _ _

private theorem writablePure (acc : AccountView) : PureM (AccountView.requireWritable acc) :=
  PureM.bind (PureM.isWritable _) fun _ => PureM.require _ _

private theorem magicPure (acc : AccountView) (prog size : Ptr) (magic : UInt32) (err : UInt64) :
    PureM (checkOwnedMagic acc prog size magic err) := by
  unfold checkOwnedMagic checkOwned checkMagic
  exact PureM.bind
    (PureM.bind (PureM.requireKeyEq _ _ _) fun _ =>
      PureM.bind (PureM.dataLen _) fun _ => PureM.require _ _)
    (fun _ => PureM.bind (PureM.readDataU32 _ _) fun _ => PureM.require _ _)

private theorem collateralParsePure (input : Ptr) :
    PureM (parseStrict7Trail input PErr.aliasedAccounts) := by
  unfold parseStrict7Trail numAccounts
  exact PureM.bind (PureM.rawLoadU64 _) fun _ =>
  PureM.bind (PureM.require _ _) fun _ =>
  PureM.bind (PureM.nextCursor _) fun _ =>
  PureM.bind (PureM.nextCursor _) fun _ =>
  PureM.bind (PureM.nextCursor _) fun _ =>
  PureM.bind (PureM.nextCursor _) fun _ =>
  PureM.bind (PureM.nextCursor _) fun _ =>
  PureM.bind (PureM.nextCursor _) fun _ =>
  PureM.bind (PureM.nextCursor _) fun _ =>
  PureM.bind (PureM.skipAccounts _ _) fun _ =>
  PureM.bind (PureM.rawLoadU64 _) fun _ =>
  PureM.bind (PureM.requireNonDup _ _) fun _ =>
  PureM.bind (PureM.requireNonDup _ _) fun _ =>
  PureM.bind (PureM.requireNonDup _ _) fun _ =>
  PureM.bind (PureM.requireNonDup _ _) fun _ =>
  PureM.bind (PureM.requireNonDup _ _) fun _ =>
  PureM.bind (PureM.requireNonDup _ _) fun _ =>
  PureM.bind (PureM.requireNonDup _ _) fun _ =>
  PureM.pure _

private theorem vaultKeys (d : Ptr) (mint vault tok : AccountView) {s t : SvmState}
    (h : checkDexVaultAndMint d mint vault tok s = .ok () t) :
    accKey s vault = readPubkey s (Dex.ptr_vaultPda d) ∧ t = s := by
  unfold checkDexVaultAndMint at h
  iterate 3 (readOnly h using (PureM.requireNonDup _ _) with checked run)
  have hPure : PureM (Kernels.checkTokenProg tok) := by
    unfold Kernels.checkTokenProg
    exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
      PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
      PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
      PureM.bind (PureM.loadU64 _ _) fun _ => PureM.require _ _
  readOnly h using hPure with checked run
  readOnly h using (PureM.requireKeyEq _ _ _) with checked run
  exact (requireKeyEq_ok_iff ..).mp h

private theorem zeroKeyPure (p : Ptr) : PureM (pubkeyIsZero p) := by
  unfold pubkeyIsZero
  exact PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ =>
  PureM.pure _

/-- The final signed SPL transfer uses the configured vault as source and PDA authority. -/
def SignedVaultTransfer (dex vault mint dest tok : AccountView) (amount : UInt64)
    (t : SvmState) : Prop :=
  ∃ (dec bump : UInt8) (beforeCpi : SvmState),
    LeanSVM.CPI.tokenTransferCheckedSigned tok vault mint dest vault amount dec
      TAG_DEX_VAULT dex.keyPtr bump beforeCpi = .ok () t

def CollateralSigner (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (dex subject auth dest mint vault tok : AccountView) (trail : Ptr) (count : UInt64) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseStrict7Trail input PErr.aliasedAccounts s = .ok (dex, subject, auth, dest, mint, vault, tok, trail, count, ix, prog) s ∧
      s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s auth = readPubkey s (PortfolioHeader.ptr_owner subject.dataPtr) ∧
      accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
      let amount := s.readU64 (ix.ptr + 1)
      0 < amount ∧ SignedVaultTransfer dex vault mint dest tok amount t

private theorem collateralSigner {input : Ptr} {s t : SvmState}
    (h : handleWithdrawCollateral input s = .ok () t) : CollateralSigner input s t := by
  unfold handleWithdrawCollateral at h
  obtain ⟨⟨dex, subject, auth, dest, mint, vault, tok, trail, count, ix, prog⟩, hp, h⟩ := (do_bind_pure_ok_iff (collateralParsePure _) ..).mp h
  skipGuard h
  readOnly h using (signerPure _) with checked hSig
  cases checked
  iterate 2 (readOnly h using (writablePure _) with checked run)
  iterate 2 (readOnly h using (magicPure _ _ _ _ _) with checked run)
  readOnly h using (PureM.requireKeyEq _ _ _) with checked hDex
  readOnly h using (PureM.requireKeyEq _ _ _) with checked hAuth
  step h with u st hVault
  have hVaultKey := (vaultKeys _ _ _ _ hVault).1
  have hvState := (vaultKeys _ _ _ _ hVault).2
  rw [hvState] at h
  readOnly h using (PureM.requireKeyNe _ _ _) with neChecked hNe
  readWord h
  guard h with hpAmt
  iterate 8 (skipStep h) -- freshness context and scan
  iterate 5 (skipStep h) -- capital, margin and checked arithmetic
  skipGuard h
  iterate 3 (skipStep h) -- bucket debits
  step h with dec stDec hDec
  step h with bump beforeCpi hBump
  exact ⟨dex, subject, auth, dest, mint, vault, tok, trail, count, ix, prog, hp, (requireSigner_ok_iff ..).mp hSig |>.1,
    (requireKeyEq_ok_iff ..).mp (by cases checked; exact hAuth) |>.1, hVaultKey, of_decide_eq_true hpAmt, dec, bump, beforeCpi, h⟩

def InsuranceSigner (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (dex subject auth dest mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      VaultTransferAccs.unpack input s = .ok (dex, subject, auth, dest, mint, vault, tok, ix, prog) s ∧
      s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s auth = readPubkey s (Market.ptr_insuranceAuth subject.dataPtr) ∧
      accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
      let amount := s.readU64 (ix.ptr + 1)
      0 < amount ∧ amount ≤ s.readU64 (subject.dataPtr + Market.insuranceOff) ∧
      SignedVaultTransfer dex vault mint dest tok amount t

private theorem insuranceSigner {input : Ptr} {s t : SvmState}
    (h : handleWithdrawInsurance input s = .ok () t) : InsuranceSigner input s t := by
  unfold handleWithdrawInsurance at h
  have unpackPure : PureM (VaultTransferAccs.unpack input) := by
    unfold VaultTransferAccs.unpack
    exact PureM.bind (PureM.parseStrict7 _ _) (fun a => by rcases a with ⟨_, _, _, _, _, _, _, _, _⟩; exact PureM.pure _)
  obtain ⟨⟨dex, subject, auth, dest, mint, vault, tok, ix, prog⟩, hp, h⟩ := (do_bind_pure_ok_iff unpackPure ..).mp h
  skipGuard h
  readOnly h using (signerPure _) with checked hSig
  cases checked
  iterate 4 (readOnly h using (writablePure _) with checked run)
  iterate 2 (readOnly h using (magicPure _ _ _ _ _) with checked run)
  readOnly h using (PureM.requireKeyEq _ _ _) with checked hDex
  readOnly h using (zeroKeyPure _) with z hZero
  skipGuard h
  readOnly h using (PureM.requireKeyEq _ _ _) with checked hAuth
  step h with u st hVault
  have hVaultKey := (vaultKeys _ _ _ _ hVault).1
  have hvState := (vaultKeys _ _ _ _ hVault).2
  rw [hvState] at h
  readOnly h using (PureM.requireKeyNe _ _ _) with neChecked hNe
  readWord h
  guard h with hpAmt
  readWord h
  guard h with hAvail
  iterate 3 (skipStep h)
  step h with dec stDec hDec
  step h with bump beforeCpi hBump
  exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, (requireSigner_ok_iff ..).mp hSig |>.1,
    (requireKeyEq_ok_iff ..).mp (by cases checked; exact hAuth) |>.1, hVaultKey, of_decide_eq_true hpAmt, of_decide_eq_true hAvail, dec, bump, beforeCpi, h⟩

def RewardSigner (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (dex subject auth dest mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      RewardTransferAccs.unpack input s = .ok (dex, subject, auth, mint, vault, dest, tok, ix, prog) s ∧
      s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s auth = readPubkey s (Market.ptr_rewardRecipient subject.dataPtr) ∧
      accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
      let requested := s.readU64 (ix.ptr + 1)
      let available := s.readU64 (subject.dataPtr + Market.rewardAccruedOff)
      let amount := if (requested == 0) = true then available else requested
      0 < amount ∧ amount ≤ available ∧ SignedVaultTransfer dex vault mint dest tok amount t

private theorem rewardSigner {input : Ptr} {s t : SvmState}
    (h : handleClaimReward input s = .ok () t) : RewardSigner input s t := by
  unfold handleClaimReward at h
  have unpackPure : PureM (RewardTransferAccs.unpack input) := by
    unfold RewardTransferAccs.unpack
    exact PureM.bind (PureM.parseStrict7 _ _) (fun a => by rcases a with ⟨_, _, _, _, _, _, _, _, _⟩; exact PureM.pure _)
  obtain ⟨⟨dex, subject, auth, mint, vault, dest, tok, ix, prog⟩, hp, h⟩ := (do_bind_pure_ok_iff unpackPure ..).mp h
  skipGuard h
  readOnly h using (signerPure _) with checked hSig
  cases checked
  iterate 4 (readOnly h using (writablePure _) with checked run)
  iterate 2 (readOnly h using (magicPure _ _ _ _ _) with checked run)
  readOnly h using (PureM.requireKeyEq _ _ _) with checked hDex
  step h with u st hVault
  obtain ⟨hVaultKey, hVaultState⟩ := vaultKeys _ _ _ _ hVault
  rw [hVaultState] at h
  readOnly h using (PureM.requireKeyNe _ _ _) with checked hNe
  readOnly h using (zeroKeyPure _) with z hZero
  skipGuard h
  readOnly h using (PureM.requireKeyEq _ _ _) with checked hAuth
  iterate 2 (readWord h)
  guard h with hAmt
  obtain ⟨hpAmt, hAvail⟩ := Bool.and_eq_true .. |>.mp hAmt
  iterate 3 (skipStep h)
  step h with dec stDec hDec
  step h with bump beforeCpi hBump
  exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, (requireSigner_ok_iff ..).mp hSig |>.1,
    (requireKeyEq_ok_iff ..).mp (by cases checked; exact hAuth) |>.1, hVaultKey, of_decide_eq_true hpAmt, of_decide_eq_true hAvail, dec, bump, beforeCpi, h⟩

def BufferSigner (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (dex subject auth dest mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      VaultTransferAccs.unpack input s = .ok (dex, subject, auth, dest, mint, vault, tok, ix, prog) s ∧
      s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s auth = readPubkey s (Market.ptr_bufferAuth subject.dataPtr) ∧
      accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
      let amount := s.readU64 (ix.ptr + 1)
      0 < amount ∧ amount ≤ s.readU64 (subject.dataPtr + Market.bufferOff) ∧
      SignedVaultTransfer dex vault mint dest tok amount t

private theorem bufferSigner {input : Ptr} {s t : SvmState}
    (h : handleWithdrawBuffer input s = .ok () t) : BufferSigner input s t := by
  unfold handleWithdrawBuffer at h
  have unpackPure : PureM (VaultTransferAccs.unpack input) := by
    unfold VaultTransferAccs.unpack
    exact PureM.bind (PureM.parseStrict7 _ _) (fun a => by rcases a with ⟨_, _, _, _, _, _, _, _, _⟩; exact PureM.pure _)
  obtain ⟨⟨dex, subject, auth, dest, mint, vault, tok, ix, prog⟩, hp, h⟩ := (do_bind_pure_ok_iff unpackPure ..).mp h
  skipGuard h
  readOnly h using (signerPure _) with checked hSig
  cases checked
  iterate 4 (readOnly h using (writablePure _) with checked run)
  iterate 2 (readOnly h using (magicPure _ _ _ _ _) with checked run)
  readOnly h using (PureM.requireKeyEq _ _ _) with checked hDex
  readOnly h using (zeroKeyPure _) with z hZero
  skipGuard h
  readOnly h using (PureM.requireKeyEq _ _ _) with checked hAuth
  step h with u st hVault
  have hVaultKey := (vaultKeys _ _ _ _ hVault).1
  have hvState := (vaultKeys _ _ _ _ hVault).2
  rw [hvState] at h
  readOnly h using (PureM.requireKeyNe _ _ _) with neChecked hNe
  readWord h
  guard h with hpAmt
  readWord h
  guard h with hAvail
  iterate 3 (skipStep h)
  step h with dec stDec hDec
  step h with bump beforeCpi hBump
  exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, (requireSigner_ok_iff ..).mp hSig |>.1,
    (requireKeyEq_ok_iff ..).mp (by cases checked; exact hAuth) |>.1, hVaultKey, of_decide_eq_true hpAmt, of_decide_eq_true hAvail, dec, bump, beforeCpi, h⟩


/-- A debit in a typed chain trace comes from one of the five outbound routes.
    On a successful compiled dispatch, each non-liquidation route checks its
    pinned signer and the dex vault address. The trace claim uses the chain
    composition's handler obligations and initial invariant. -/
theorem core_outflow_ops_exhaustive {input : Ptr} {s t : SvmState} :
    (∀ {w : TypedWorld} (_handlers : WaveHandlers w) {log : List StepRec} {c c' : AccountDb},
      TypedChainTrace w log c c' → w.Inv c →
      ∀ r ∈ log, w.splBal r.post < w.splBal r.pre →
        ∃ o : LiveOp, r.kind = .live o ∧
          (o.code = 7 ∨ o.code = 9 ∨ o.code = 12 ∨ o.code = 21 ∨ o.code = 25)) ∧
    (Core.dispatch input s = .ok () t →
      ∃ (o : LiveOp) (n : UInt64) (firstAcc : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
        parseIxOnly input s = .ok (n, firstAcc, ix, prog) s ∧
        s.readU8 ix.ptr = o.code ∧ o.handler input s = .ok () t ∧
        (o = .withdrawCollateral → CollateralSigner input s t) ∧ (o = .withdrawInsurance → InsuranceSigner input s t) ∧
        (o = .claimReward → RewardSigner input s t) ∧ (o = .withdrawBuffer → BufferSigner input s t)) := by
  constructor
  · intro w H log c c' tr hi
    exact typedChainTrace_no_unauthorized_outflow H tr hi
  intro h
  obtain ⟨o, n, firstAcc, ix, prog, st, hp, _, hop, hRun⟩ := dispatch_ok_exists_op h
  have hs := PureM.parseIxOnly input s _ st hp
  subst st
  refine ⟨o, n, firstAcc, ix, prog, hp, hop, hRun, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact collateralSigner hRun
  · rintro rfl; exact insuranceSigner hRun
  · rintro rfl; exact rewardSigner hRun
  · rintro rfl; exact bufferSigner hRun

end Core

end Percolator.Verify.TypedCompanionSuite
