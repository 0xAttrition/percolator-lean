/-
  Percolator.Verify.T4InsTrace
  **Prizes 1 & 2 Trace-Level Insurance Pot (`I_m`) & Per-Share NAV Monotonicity + T4 Fronting Bound**:

  Closes Re-check 3 Item 1 (`/tmp/perc.md` line 95) directly on ALL 24 compiled opcodes of
  `Percolator.Program.dispatch` across arbitrary multi-tx `WorldTrace w₀ wₙ` / `NonSigningTrace u w₀ wₙ`:

  1. **Per-Share Insurance NAV & Exact Redemption Monotonicity (`ins_pot_trace_monotone`)**:
     For ANY market `m ∈ w₀.markets` with birth-immutable `maxFrontBps = 0` (`worldMktMaxFrontBps w₀ m.base = 0`),
     positive initial insurance `0 < worldMktInsurance w₀ m.base`, and positive initial shares
     `0 < worldMktTotalInsShares w₀ m.base`:
     across ANY finite multi-tx `WorldTrace w₀ wₙ` (all 24 `Program.dispatch` opcodes — including
     arbitrary oracle moves, funding, ADL, liquidations, matcher trades, other-LP deposits &
     withdrawals, external programs, unsolicited SPL donations, and adversarial slot jumps!) where
     `m` retains positive total shares (`0 < totalInsShares` along the trace — guaranteed whenever
     an honest non-signing LP holds `> 0` shares):
       - `m ∈ wₙ.markets`, `worldMktMaxFrontBps wₙ m.base = 0`,
       - `0 < worldMktInsurance wₙ m.base ∧ 0 < worldMktTotalInsShares wₙ m.base`,
       - **Per-share NAV monotonicity**:
         `worldMktInsurance w₀ m.base * worldMktTotalInsShares wₙ m.base ≤
          worldMktInsurance wₙ m.base * worldMktTotalInsShares w₀ m.base`,
       - **Exact on-chain redemption payout monotonicity** for ANY fixed LP share balance `sh`:
         `(sh * worldMktInsurance w₀ m.base) / worldMktTotalInsShares w₀ m.base ≤
          (sh * worldMktInsurance wₙ m.base) / worldMktTotalInsShares wₙ m.base`!
  2. **Raw Insurance Pot Monotonicity (`ins_pot_raw_trace_monotone`)**:
     Across ANY multi-tx trace where no `Op 9 (WithdrawInsurance)` withdraws from `m`, raw
     insurance pot `I_m` is strictly non-decreasing:
     `worldMktInsurance w₀ m.base ≤ worldMktInsurance wₙ m.base`!
  3. **General `maxFrontBps > 0` T4 Fronting Cap Linked to `DeploymentFacts` (`deployed_fronting_cap_bound`)**:
     Combines compiled `T4.fronting_bounded` with `df.maxFrontBps_le`: even when fronting is
     enabled (`df.maxFrontBpsBound > 0`), `ins' + insFronted' = ins + insFronted` and
     `insFronted' ≤ ⌊(ins + insFronted) * df.maxFrontBpsBound / BPS_DEN⌋`!

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.T3NonSigner
import Percolator.Verify.T4Fronting

namespace Percolator.Verify.T4Ins

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Input
open Percolator
open Percolator.UserSecurity hiding Pubkey inSpan memEqRange SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF spansDisjoint u64_add_toNat_noWrap STACK_MEM_HI ACC_MEM_LO readPubkey
open Percolator.Verify

/-! ===========================================================================
    SECTION 1: WORLD MARKET ACCESSORS & PURE-ARITHMETIC NAV MONOTONICITY
    =========================================================================== -/

/-- Market `mBase`'s birth-immutable `MktOff.maxFrontBps` read directly from `w.svm.mem`. -/
def worldMktMaxFrontBps (w : World) (mBase : Ptr) : UInt16 :=
  w.svm.readU16 (AccountView.dataPtr mBase + MktOff.maxFrontBps)

/-- Market `mBase`'s total insurance shares (`MktOff.totalInsShares`) read directly from `w.svm.mem`. -/
def worldMktTotalInsShares (w : World) (mBase : Ptr) : Nat :=
  (w.svm.readU64 (AccountView.dataPtr mBase + MktOff.totalInsShares)).toNat

/-- Transitivity of per-share NAV ratio `I₀ / S₀ ≤ I₁ / S₁ ≤ I₂ / S₂` when `S₁ > 0`. -/
theorem nav_ratio_trans {I₀ S₀ I₁ S₁ I₂ S₂ : Nat}
    (h01 : I₀ * S₁ ≤ I₁ * S₀) (h12 : I₁ * S₂ ≤ I₂ * S₁) (hS1 : 0 < S₁) :
    I₀ * S₂ ≤ I₂ * S₀ := by
  have hmul : (I₀ * S₂) * S₁ ≤ (I₂ * S₀) * S₁ := by
    calc (I₀ * S₂) * S₁
        = (I₀ * S₁) * S₂ := by rw [Nat.mul_right_comm]
      _ ≤ (I₁ * S₀) * S₂ := Nat.mul_le_mul_right S₂ h01
      _ = (I₁ * S₂) * S₀ := by rw [Nat.mul_right_comm]
      _ ≤ (I₂ * S₁) * S₀ := Nat.mul_le_mul_right S₀ h12
      _ = (I₂ * S₀) * S₁ := by rw [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right hmul hS1

/-- Positive initial insurance + positive final shares + non-decreasing NAV ratio ⇒ positive final insurance. -/
theorem nav_ratio_pos_ins {I₀ S₀ I₁ S₁ : Nat}
    (hI0 : 0 < I₀) (hS1 : 0 < S₁) (hNav : I₀ * S₁ ≤ I₁ * S₀) : 0 < I₁ := by
  have hPos : 0 < I₀ * S₁ := Nat.mul_pos hI0 hS1
  have h1 : 0 < I₁ * S₀ := Nat.lt_of_lt_of_le hPos hNav
  rcases Nat.eq_zero_or_pos I₁ with h0 | hp
  · simp [h0] at h1
  · exact hp

/-- Non-decreasing per-share NAV (`I₀ * S₁ ≤ I₁ * S₀`) implies exact floored on-chain redemption
    payout `⌊sh * I / S⌋` is non-decreasing for EVERY fixed share balance `sh`! -/
theorem nav_ratio_redemption_monotone {I₀ S₀ I₁ S₁ : Nat} (sh : Nat)
    (hS0 : 0 < S₀) (hS1 : 0 < S₁) (hNav : I₀ * S₁ ≤ I₁ * S₀) :
    (sh * I₀) / S₀ ≤ (sh * I₁) / S₁ := by
  rw [Nat.le_div_iff_mul_le hS1]
  have hq : ((sh * I₀) / S₀) * S₀ ≤ sh * I₀ := Nat.div_mul_le_self (sh * I₀) S₀
  have hmul : (((sh * I₀) / S₀) * S₁) * S₀ ≤ (sh * I₁) * S₀ := by
    calc (((sh * I₀) / S₀) * S₁) * S₀
        = (((sh * I₀) / S₀) * S₀) * S₁ := by rw [Nat.mul_right_comm]
      _ ≤ (sh * I₀) * S₁               := Nat.mul_le_mul_right S₁ hq
      _ = sh * (I₀ * S₁)               := Nat.mul_assoc sh I₀ S₁
      _ ≤ sh * (I₁ * S₀)               := Nat.mul_le_mul_left sh hNav
      _ = (sh * I₁) * S₀               := (Nat.mul_assoc sh I₁ S₀).symm
  exact Nat.le_of_mul_le_mul_right hmul hS0

/-! ===========================================================================
    SECTION 2: HELPER LEMMAS FOR MARKET INSURANCE TRANSITIONS
    =========================================================================== -/

/-- One-step insurance-pot transition for an existing market `m ∈ w.markets`. -/
def MktInsStepRel (m : MarketRec) (w w' : World) : Prop :=
  m ∈ w'.markets ∧
  worldMktMaxFrontBps w' m.base = worldMktMaxFrontBps w m.base ∧
  (worldMktMaxFrontBps w m.base = 0 →
   0 < worldMktTotalInsShares w m.base →
   worldMktInsurance w m.base * worldMktTotalInsShares w' m.base ≤
     worldMktInsurance w' m.base * worldMktTotalInsShares w m.base)

/-- Predicate that a `WorldStep` is NOT an `Op 9 (WithdrawInsurance)` targeting market `mBase`. -/
def NotOp9OnMarket (mBase : Ptr) {w w' : World} (_hStep : UserSecurity.WorldStep w w') : Prop :=
  ∀ signers input,
    PercTxStep signers input w w' →
    ∀ n acc0 ix progId,
      parseIxOnly input w.svm = .ok (n, acc0, ix, progId) w.svm →
      w.svm.mem (ix.ptr + 0) = IxOp.withdrawInsurance →
      ∀ mkt, AccountView.nextCursor acc0 w.svm = .ok mkt w.svm → mkt ≠ mBase

/-- Stronger raw-pot transition when `Op 9` does not withdraw from `m`. -/
def MktInsRawStepRel (m : MarketRec) (w w' : World) : Prop :=
  MktInsStepRel m w w' ∧
  (worldMktMaxFrontBps w m.base = 0 →
   0 < worldMktTotalInsShares w m.base →
   worldMktTotalInsShares w m.base ≤ worldMktTotalInsShares w' m.base ∧
   worldMktInsurance w m.base ≤ worldMktInsurance w' m.base)

private theorem mktInsPres_to_raw {m : MarketRec} {w w' : World}
    (hKeep : m ∈ w'.markets)
    (hPres : MktInsPres (AccountView.dataPtr m.base) w.svm w'.svm) :
    MktInsRawStepRel m w w' := by
  refine ⟨⟨hKeep, hPres.1, fun hMfb hSh => ?_⟩, fun hMfb hSh => ?_⟩
  · have hLe := hPres.2.2 hMfb hSh
    unfold worldMktInsurance worldMktTotalInsShares
    rw [hPres.2.1]
    exact Nat.mul_le_mul_right _ hLe
  · exact ⟨by unfold worldMktTotalInsShares; rw [hPres.2.1]; exact Nat.le_refl _,
           hPres.2.2 hMfb hSh⟩

private theorem mktMemEq_to_mktInsPres {mBase : Ptr} {s s' : SvmState}
    (hBuf : ValidAccBuf mBase MktOff.size)
    (hEq : ∀ x, UserSecurity.inSpan (AccountView.dataPtr mBase) MktOff.size x → s'.mem x = s.mem x) :
    MktInsPres (AccountView.dataPtr mBase) s s' := by
  have hMD := validAccBuf_dataPtr hBuf
  exact ⟨readU16_eq_of_memEqRange s' s rfl rfl hEq hMD.2.2 (by decide),
         readU64_eq_of_memEqRange s' s rfl rfl hEq hMD.2.2 (by decide),
         fun _ _ => by
           unfold mktIns
           rw [readU64_eq_of_memEqRange s' s rfl rfl hEq hMD.2.2 (by decide)]
           exact Nat.le_refl _⟩

private theorem mktThreeFields_to_mktInsPres {mBase : Ptr} {s s' : SvmState}
    (hBuf : ValidAccBuf mBase MktOff.size)
    (hMfb : ∀ x, UserSecurity.inSpan (AccountView.dataPtr mBase + MktOff.maxFrontBps) 2 x → s'.mem x = s.mem x)
    (hIns : ∀ x, UserSecurity.inSpan (AccountView.dataPtr mBase + MktOff.insurance) 8 x → s'.mem x = s.mem x)
    (hSh  : ∀ x, UserSecurity.inSpan (AccountView.dataPtr mBase + MktOff.totalInsShares) 8 x → s'.mem x = s.mem x) :
    MktInsPres (AccountView.dataPtr mBase) s s' := by
  have hMD := validAccBuf_dataPtr hBuf
  have h416 : MktOff.size.toNat = 416 := rfl
  have h6 : MktOff.maxFrontBps.toNat = 6 := rfl
  have h224 : MktOff.insurance.toNat = 224 := rfl
  have h248 : MktOff.totalInsShares.toNat = 248 := rfl
  have hm6 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mBase) MktOff.maxFrontBps (by omega)
  have hm224 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mBase) MktOff.insurance (by omega)
  have hm248 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mBase) MktOff.totalInsShares (by omega)
  have hMfbEq : s'.readU16 (AccountView.dataPtr mBase + MktOff.maxFrontBps) =
      s.readU16 (AccountView.dataPtr mBase + MktOff.maxFrontBps) := by
    have hR := readU16_eq_of_memEqRange s' s rfl rfl (base := AccountView.dataPtr mBase + MktOff.maxFrontBps)
      (sz := 2) (off := 0) hMfb (by have : (2 : UInt64).toNat = 2 := rfl; omega) (by decide)
    rwa [UInt64.add_zero] at hR
  have hInsEq : s'.readU64 (AccountView.dataPtr mBase + MktOff.insurance) =
      s.readU64 (AccountView.dataPtr mBase + MktOff.insurance) := by
    have hR := readU64_eq_of_memEqRange s' s rfl rfl (base := AccountView.dataPtr mBase + MktOff.insurance)
      (sz := 8) (off := 0) hIns (by have : (8 : UInt64).toNat = 8 := rfl; omega) (by decide)
    rwa [UInt64.add_zero] at hR
  have hShEq : s'.readU64 (AccountView.dataPtr mBase + MktOff.totalInsShares) =
      s.readU64 (AccountView.dataPtr mBase + MktOff.totalInsShares) := by
    have hR := readU64_eq_of_memEqRange s' s rfl rfl (base := AccountView.dataPtr mBase + MktOff.totalInsShares)
      (sz := 8) (off := 0) hSh (by have : (8 : UInt64).toNat = 8 := rfl; omega) (by decide)
    rwa [UInt64.add_zero] at hR
  exact ⟨hMfbEq, hShEq, fun _ _ => by unfold mktIns; rw [hInsEq]; exact Nat.le_refl _⟩

private theorem registry_keeps_mkt_ne_close {w w' : World} {input : Ptr} {m : MarketRec}
    (hm : m ∈ w.markets)
    (hReg : RegistryBookkeeping w w' input)
    {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hP0 : parseIxOnly input w.svm = .ok (n, acc0, ix, progId) w.svm)
    (hNotClose : w.svm.mem (ix.ptr + 0) ≠ IxOp.closeAccount) :
    m ∈ w'.markets := by
  have hr := hReg n acc0 ix progId hP0
  dsimp only at hr
  by_cases h2 : (w.svm.mem (ix.ptr + 0) == IxOp.createMarket) = true
  · simp only [h2, ↓reduceIte] at hr
    split at hr
    · obtain ⟨_, _, hM, _⟩ := hr; rw [hM]; exact List.mem_cons_of_mem _ hm
    · rw [hr.1]; exact hm
  · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hr
    by_cases h5 : (w.svm.mem (ix.ptr + 0) == IxOp.initPortfolio) = true
    · simp only [h5, ↓reduceIte] at hr
      split at hr
      · obtain ⟨_, _, _, _, _, hM⟩ := hr; rw [hM]; exact hm
      · rw [hr.1]; exact hm
    · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hr
      have h19 : (w.svm.mem (ix.ptr + 0) == IxOp.closeAccount) = false :=
        beq_false_of_ne hNotClose
      simp only [h19, Bool.false_eq_true, ↓reduceIte] at hr
      rw [hr.1]; exact hm

/-! ===========================================================================
    SECTION 3: ALL 24 OPCODES OF `Program.dispatch` PRESERVE INSURANCE NAV
    =========================================================================== -/

/-- **24-Opcode Single-Transaction Insurance Pot Theorem (`ins_pot_percTx_step`)**:
    Directly on ALL 24 compiled opcodes of `Percolator.Program.dispatch`:
    for ANY existing market `m ∈ w.markets` with positive insurance (`0 < worldMktInsurance w m.base`):
      1. `MktInsStepRel m w w'` ALWAYS holds (birth-immutable `maxFrontBps`, `m ∈ w'.markets`,
         and per-share NAV `I₀ * S₁ ≤ I₁ * S₀` whenever `maxFrontBps = 0 ∧ 0 < S₀`), AND
      2. If this tx is NOT an `Op 9 (WithdrawInsurance)` targeting `m.base`, then
         `MktInsRawStepRel m w w'` holds (`S₀ ≤ S₁ ∧ I₀ ≤ I₁`!). -/
theorem ins_pot_percTx_step
    {signers : UserSecurity.Pubkey → Prop} {input : Ptr} {w w' : World} {m : MarketRec}
    (hInv  : WorldInv w)
    (hm    : m ∈ w.markets)
    (hIPos : 0 < worldMktInsurance w m.base)
    (hTx   : PercTxStep signers input w w') :
    MktInsStepRel m w w' ∧
    ((∀ n acc0 ix progId,
        parseIxOnly input w.svm = .ok (n, acc0, ix, progId) w.svm →
        w.svm.mem (ix.ptr + 0) = IxOp.withdrawInsurance →
        ∀ mkt, AccountView.nextCursor acc0 w.svm = .ok mkt w.svm → mkt ≠ m.base) →
      MktInsRawStepRel m w w') := by
  have hM := hInv.mktsWellFormed m hm
  have hMSlot := hM.1
  have hMCap  := hM.2.1
  have hMOwn  := hM.2.2.2.2.2.1
  have hMLen  := hM.2.2.2.2.2.2.1
  have hMMag  := hM.2.2.2.2.2.2.2.1
  have hMTomb := hM.2.2.2.2.2.2.2.2.2.2
  have hMBuf : ValidAccBuf m.base MktOff.size :=
    validAccBuf_le_cap (hInv.acctSlotValid m.base hMSlot) hMCap
  have hMD := validAccBuf_dataPtr hMBuf
  have hNotTomb : w.svm.mem (AccountView.dataPtr m.base + MktOff.status) ≠ STATUS_TOMBSTONED := by
    intro hT
    have h0 : worldMktInsurance w m.base = 0 := (hMTomb hT).1
    omega
  -- Unpack `Program.dispatch`:
  have hDisp := hTx.dispatchOk
  unfold Program.dispatch at hDisp
  obtain ⟨⟨n, acc0, ix, progId⟩, s0, hP0, k0⟩ := bind_ok_elim hDisp
  have hs0 := parseIxOnly_ok_pure hP0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, hs1⟩ := require_ok_elim h1; subst s1
  obtain ⟨op, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hop, hs2⟩ := loadU8_ok_pure h2; subst s2
  subst hop
  -- Reusable tx-buffer & disjointness helpers (mirroring `T3NonSigner`):
  have hBufValid := hTx.txBufValid n acc0 ix progId hP0
  have hProgEq : UserSecurity.readPubkey w.svm progId = w.percProg := hBufValid.2.2.1
  have hInTxEq : ∀ {n' a' ix' p'}, parseIxOnly input w.svm = .ok (n', a', ix', p') w.svm →
      n' = n ∧ a' = acc0 ∧ ix' = ix ∧ p' = progId := fun h' => by
    rw [hP0] at h'; injection h' with he _; rcases he with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  have hInTxSlot : ∀ a, AccInTx n acc0 w.svm a → w.isAcctSlot a := fun a ha => (hBufValid.2.2.2.2 a ha).1
  have hInTxLenLe : ∀ a, AccInTx n acc0 w.svm a → (w.svm.readU64 (a + ABI.accDataLenOffset)).toNat ≤ (w.slotCap a).toNat :=
    fun a ha => (hBufValid.2.2.2.2 a ha).2.1
  have hInTxSplCap : ∀ a, AccInTx n acc0 w.svm a → SPL_TOKEN_SIZE.toNat ≤ (w.slotCap a).toNat :=
    fun a ha => (hBufValid.2.2.2.2 a ha).2.2.1
  have hValidOf : ∀ {a : AccountView} {sz : UInt64}, w.isAcctSlot a → sz.toNat ≤ (w.slotCap a).toNat → ValidAccBuf a sz :=
    fun ha hsz => validAccBuf_le_cap (hInv.acctSlotValid _ ha) hsz
  have hDisjDataOfNe : ∀ {a b : AccountView} {lA lB : UInt64}, w.isAcctSlot a → w.isAcctSlot b → a ≠ b →
      lA.toNat ≤ (w.slotCap a).toNat → lB.toNat ≤ (w.slotCap b).toNat →
      UserSecurity.spansDisjoint (AccountView.dataPtr a) lA (AccountView.dataPtr b) lB := fun ha hb hne hca hcb =>
    slot_disj_data (hInv.acctSlotValid _ ha) (hInv.acctSlotValid _ hb) (hInv.acctSlotDisj _ _ ha hb hne) hca hcb
  have hXLo : ∀ x, UserSecurity.inSpan (AccountView.dataPtr m.base) MktOff.size x →
      UserSecurity.ACC_MEM_LO.toNat ≤ x.toNat := fun x hx => by
    unfold UserSecurity.inSpan at hx; omega
  have hNotM : ∀ (a : AccountView), w.isAcctSlot a → a ≠ m.base → ∀ (len : UInt64),
      len.toNat ≤ (w.slotCap a).toNat →
      ∀ x, UserSecurity.inSpan (AccountView.dataPtr m.base) MktOff.size x →
      ¬ UserSecurity.inSpan (AccountView.dataPtr a) len x := fun a ha hne len hcap x hx =>
    spansDisjoint_not_inSpan (hDisjDataOfNe hMSlot ha hne.symm hMCap hcap) hx
  have hNotMSub : ∀ (a : AccountView), w.isAcctSlot a → a ≠ m.base → ∀ (len off sub : UInt64),
      len.toNat ≤ (w.slotCap a).toNat → off.toNat + sub.toNat ≤ len.toNat →
      ∀ x, UserSecurity.inSpan (AccountView.dataPtr m.base) MktOff.size x →
      ¬ UserSecurity.inSpan (AccountView.dataPtr a + off) sub x := fun a ha hne len off sub hcap hfit x hx hin =>
    hNotM a ha hne len hcap x hx (inSpan_sub_offset (validAccBuf_dataPtr (hValidOf ha hcap)).2.2 hfit hin)
  have hMagNeM : ∀ (a : AccountView) (mg : UInt32), w.svm.readU32 (AccountView.dataPtr a) = mg →
      mg ≠ MAGIC_MARKET → a ≠ m.base := fun a mg hmg hne heq => by
    rw [heq, hMMag] at hmg; exact hne hmg.symm
  have hSplNeM : ∀ (a : AccountView), SplTokAcc w.svm a → a ≠ m.base := fun a htok =>
    splTokAcc_ne_perc hInv htok hMOwn
  have hNotMLam : ∀ (a : AccountView), w.isAcctSlot a →
      ∀ x, UserSecurity.inSpan (AccountView.dataPtr m.base) MktOff.size x →
      ¬ UserSecurity.inSpan (a + ABI.accLamportsOffset) 8 x := fun a ha x hx =>
    spansDisjoint_not_inSpan (slot_disj_data_lam hInv hMSlot ha hMCap) hx
  -- Shortcut when `op ≠ closeAccount` and `MktInsPres` holds:
  have hPresDone : w.svm.mem (ix.ptr + 0) ≠ IxOp.closeAccount →
      MktInsPres (AccountView.dataPtr m.base) w.svm w'.svm →
      MktInsStepRel m w w' ∧
      ((∀ n' acc0' ix' progId',
          parseIxOnly input w.svm = .ok (n', acc0', ix', progId') w.svm →
          w.svm.mem (ix'.ptr + 0) = IxOp.withdrawInsurance →
          ∀ mkt, AccountView.nextCursor acc0' w.svm = .ok mkt w.svm → mkt ≠ m.base) →
        MktInsRawStepRel m w w') := fun hNC hPres =>
    let hRaw := mktInsPres_to_raw (registry_keeps_mkt_ne_close hm hTx.registryOk hP0 hNC) hPres
    ⟨hRaw.1, fun _ => hRaw⟩
  have hUnchDone : w.svm.mem (ix.ptr + 0) ≠ IxOp.closeAccount →
      (∀ x, UserSecurity.inSpan (AccountView.dataPtr m.base) MktOff.size x → w'.svm.mem x = w.svm.mem x) →
      MktInsStepRel m w w' ∧
      ((∀ n' acc0' ix' progId',
          parseIxOnly input w.svm = .ok (n', acc0', ix', progId') w.svm →
          w.svm.mem (ix'.ptr + 0) = IxOp.withdrawInsurance →
          ∀ mkt, AccountView.nextCursor acc0' w.svm = .ok mkt w.svm → mkt ≠ m.base) →
        MktInsRawStepRel m w w') := fun hNC hMem =>
    hPresDone hNC (mktMemEq_to_mktInsPres hMBuf hMem)
  -- Op 0: InitDex (writes only fresh `dex` (`magic = 0`) + fresh `vaultPda` (`dataLen = 0`))
  by_cases c0 : (w.svm.readU8 (ix.ptr + 0) == IxOp.initDex) = true
  · simp only [c0, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.initDex := beq_iff_eq.mp c0
    obtain ⟨dex, admin, mint, vaultPda, feeVault, tokProg, sysProg, ix0, progId0,
      hP7, _, hDexLen, hDex0, hVpLen0, _, hFrame⟩ := compiled_op0_initDex_spec hTx.initDexCpiLaw k2
    obtain ⟨n0, hP0', hRDex, hRAdm, _, hRVp, _, _, _⟩ := parseStrict7_reach hP7
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hAdmS := hInTxSlot admin hRAdm; have hVpS := hInTxSlot vaultPda hRVp
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hAdmDisjVpLen : UserSecurity.spansDisjoint (admin + ABI.accLamportsOffset) 8 (vaultPda + ABI.accDataLenOffset) 8 := by
      have hABuf := hInv.acctSlotValid admin hAdmS; have hVBuf := hInv.acctSlotValid vaultPda hVpS
      have h72 := validAccBuf_lamPtr hABuf
      have h80 : (vaultPda + ABI.accDataLenOffset).toNat = vaultPda.toNat + 80 := by
        have hO : ABI.accDataLenOffset.toNat = 80 := rfl
        rw [UserSecurity.u64_add_toNat_noWrap vaultPda ABI.accDataLenOffset (by have := hVBuf.2; omega), hO]
      have h8 : (8 : UInt64).toNat = 8 := rfl; have h88 : (88 : UInt64).toNat = 88 := rfl
      by_cases hEq : admin = vaultPda
      · subst hEq; exact Or.inl (by omega)
      · have hD := hInv.acctSlotDisj admin vaultPda hAdmS hVpS hEq
        have hcA := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap admin) (by have := hABuf.2; omega)
        have hcV := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap vaultPda) (by have := hVBuf.2; omega)
        unfold UserSecurity.spansDisjoint at hD ⊢; rcases hD with d1 | d2
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
    have hVpLenZero := hVpLen0 (hValidOf hVpS (Nat.zero_le _)) hAdmDisjVpLen
    have hDexNeM : dex ≠ m.base := hMagNeM dex 0 hDex0 (by decide)
    have hVpNeM : vaultPda ≠ m.base := fun hEq => by
      subst hEq; rw [hMLen] at hVpLenZero; exact absurd hVpLenZero (by decide)
    apply hUnchDone (by rw [hOpE]; decide)
    intro x hx
    have hVpCap := hInTxSplCap vaultPda hRVp
    have hDisjMV := hInv.acctSlotDisj m.base vaultPda hMSlot hVpS hVpNeM.symm
    have hMB := hInv.acctSlotValid m.base hMSlot; have hVB := hInv.acctSlotValid vaultPda hVpS
    have hVO := validAccBuf_ownerPtr hVB; have hVD := validAccBuf_dataPtr (hValidOf hVpS hVpCap)
    have h88 : (88 : UInt64).toNat = 88 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
    have h253 : ((88 : UInt64) + 165).toNat = 253 := by decide
    have h165 : SPL_TOKEN_SIZE.toNat = 165 := rfl
    have hcM := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap m.base) (by have := hMB.2; omega)
    have hcV := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap vaultPda) (by have := hVB.2; omega)
    refine hFrame (hValidOf hDexS hDexCap) x (hXLo x hx)
      (hNotM dex hDexS hDexNeM DexOff.size hDexCap x hx)
      (hNotMLam admin hAdmS x hx)
      (hNotMLam vaultPda hVpS x hx)
      (fun hin => by unfold UserSecurity.inSpan at hx hin; unfold UserSecurity.spansDisjoint at hDisjMV; rcases hDisjMV with d1 | d2 <;> omega)
      (fun hin => by unfold UserSecurity.inSpan at hx hin; unfold UserSecurity.spansDisjoint at hDisjMV; rcases hDisjMV with d1 | d2 <;> omega)
      (hNotM vaultPda hVpS hVpNeM SPL_TOKEN_SIZE hVpCap x hx)
  simp only [c0, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 1: UpdateCreateFee (always fails!)
  by_cases c1 : (w.svm.readU8 (ix.ptr + 0) == IxOp.updateCreateFee) = true
  · simp only [c1, ↓reduceIte] at k2; exact absurd k2 (compiled_op1_updateCreateFee_fails input w.svm w'.svm)
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 2: CreateMarket (fresh `mkt` has `magic = 0 ≠ MAGIC_MARKET`)
  by_cases c2 : (w.svm.readU8 (ix.ptr + 0) == IxOp.createMarket) = true
  · simp only [c2, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.createMarket := beq_iff_eq.mp c2
    obtain ⟨dex, mkt, _mint, oracleAuth, creatorRaw, creator, _cTok, feeVaultTokRaw, _fvTok, _tokProg,
      ix0, progId0, createFee, hP8, hResCr, hResFv, _, hDexOwn, hDexLen, hDexMag, _, hMktLen, hMkt0, _, hToks, hBody⟩ :=
      compiled_op2_createMarket_spec hTx.splLaw (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', _, hRDex, hRMkt, _, hROrac, hRCrR, hRCt, hRFvR, hRTk⟩ := parse8_reach hP8
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hRCr : AccInTx n0 dex w.svm creator := by rcases resolveDup_eq_or hResCr with rfl | rfl; exact hRCrR; exact hROrac
    have hRFv : AccInTx n0 dex w.svm _fvTok := by rcases resolveDup_eq_or hResFv with rfl | rfl; exact hRFvR; exact hRCt
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt
    have hCrS := hInTxSlot creator hRCr; have hCtS := hInTxSlot _cTok hRCt
    have hFvS := hInTxSlot _fvTok hRFv; have hTkS := hInTxSlot _tokProg hRTk
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hDexNeM : dex ≠ m.base := hMagNeM dex MAGIC_DEX hDexMag (by decide)
    have hMktNeM : mkt ≠ m.base := hMagNeM mkt 0 hMkt0 (by decide)
    have hDexNeMkt : dex ≠ mkt := fun hEq => by rw [hEq, hMkt0] at hDexMag; exact absurd hDexMag (by decide)
    have hDisjDM : UserSecurity.spansDisjoint dex (88 + DexOff.size) mkt (88 + MktOff.size) := by
      have hD := hInv.acctSlotDisj dex mkt hDexS hMktS hDexNeMkt
      have hDB := hInv.acctSlotValid dex hDexS; have hMB := hInv.acctSlotValid mkt hMktS
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have h1 := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap dex) (by have := hDB.2; omega)
      have h2 := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap mkt) (by have := hMB.2; omega)
      have h3 := UserSecurity.u64_add_toNat_noWrap 88 DexOff.size (by have := hDB.2; omega)
      have h4 := UserSecurity.u64_add_toNat_noWrap 88 MktOff.size (by have := hMB.2; omega)
      unfold UserSecurity.spansDisjoint at hD ⊢; rcases hD with d1 | d2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hFeePre : createFee > 0 →
        ValidAccBuf _cTok SPL_TOKEN_SIZE ∧ ValidAccBuf _fvTok SPL_TOKEN_SIZE ∧
        UserSecurity.spansDisjoint (AccountView.dataPtr _cTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.dataPtr dex) DexOff.size ∧
        UserSecurity.spansDisjoint (AccountView.dataPtr _fvTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.dataPtr dex) DexOff.size ∧
        (w.svm.readU32 (AccountView.dataPtr _cTok + 72) = 0 ∨
          UserSecurity.spansDisjoint (AccountView.dataPtr _cTok + 72) 57 (AccountView.dataPtr dex) DexOff.size) ∧
        UserSecurity.spansDisjoint (AccountView.dataPtr _cTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.keyPtr dex) 32 ∧
        UserSecurity.spansDisjoint (AccountView.dataPtr _fvTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.keyPtr dex) 32 ∧
        (w.svm.readU32 (AccountView.dataPtr _cTok + 72) = 0 ∨
          UserSecurity.spansDisjoint (AccountView.dataPtr _cTok + 72) 57 (AccountView.keyPtr dex) 32) := by
      intro hPos
      have ⟨hCtTok, hFvTok⟩ := hToks hPos (hValidOf hTkS (Nat.zero_le _)) (hValidOf hCtS (Nat.zero_le _)) (hValidOf hFvS (Nat.zero_le _))
      have ⟨hCtCap, hCtBuf⟩ := splTokAcc_cap hInv hCtS hCtTok
      have ⟨hFvCap, hFvBuf⟩ := splTokAcc_cap hInv hFvS hFvTok
      have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
      have hSubDisj : ∀ (t off sz : UInt64), w.isAcctSlot t → SPL_TOKEN_SIZE.toNat ≤ (w.slotCap t).toNat →
          off.toNat + sz.toNat ≤ SPL_TOKEN_SIZE.toNat → t ≠ dex →
          UserSecurity.spansDisjoint (AccountView.dataPtr t + off) sz (AccountView.dataPtr dex) DexOff.size ∧
          UserSecurity.spansDisjoint (AccountView.dataPtr t + off) sz (AccountView.keyPtr dex) 32 := by
        intro t off sz htS htC hfit hne
        have hTD := validAccBuf_dataPtr (hValidOf htS htC)
        have hAdd := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr t) off (by omega)
        have hD1 := hDisjDataOfNe htS hDexS hne htC hDexCap
        have hD2 := (slot_disj_key_data hInv hDexS htS htC).symm
        refine ⟨?_, ?_⟩
        · unfold UserSecurity.spansDisjoint at hD1 ⊢; rcases hD1 with d1 | d2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        · unfold UserSecurity.spansDisjoint at hD2 ⊢; rcases hD2 with d1 | d2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
      have ⟨a1, a2⟩ := hSubDisj _cTok SPL_TOKEN_AMOUNT_OFF 8 hCtS hCtCap (by decide) (splTokAcc_ne_perc hInv hCtTok hDexOwnP)
      have ⟨b1, b2⟩ := hSubDisj _fvTok SPL_TOKEN_AMOUNT_OFF 8 hFvS hFvCap (by decide) (splTokAcc_ne_perc hInv hFvTok hDexOwnP)
      have ⟨c1', c2'⟩ := hSubDisj _cTok 72 57 hCtS hCtCap (by decide) (splTokAcc_ne_perc hInv hCtTok hDexOwnP)
      exact ⟨hCtBuf, hFvBuf, a1, b1, Or.inr c1', a2, b2, Or.inr c2'⟩
    have ⟨_, _, _, _, _, _, _, _, _, _, hFrame⟩ := hBody (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap)
      (hValidOf hTkS (Nat.zero_le _)) (hValidOf hCrS (Nat.zero_le _)) hDisjDM hFeePre
    apply hUnchDone (by rw [hOpE]; decide)
    intro x hx
    refine hFrame x (hXLo x hx)
      (hNotMSub dex hDexS hDexNeM DexOff.size DexOff.nextMarketId 8 hDexCap (by decide) x hx)
      (hNotM mkt hMktS hMktNeM MktOff.size hMktCap x hx) ?_
    by_cases hCf : createFee = 0
    · exact Or.inl hCf
    · have hPos : createFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h0 => hCf (UInt64.toNat_inj.mp h0))
      have ⟨hCtTok, hFvTok⟩ := hToks hPos (hValidOf hTkS (Nat.zero_le _)) (hValidOf hCtS (Nat.zero_le _)) (hValidOf hFvS (Nat.zero_le _))
      have ⟨hCtCap, _⟩ := splTokAcc_cap hInv hCtS hCtTok
      have ⟨hFvCap, _⟩ := splTokAcc_cap hInv hFvS hFvTok
      exact Or.inr ⟨hNotMSub _cTok hCtS (hSplNeM _cTok hCtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hCtCap (by decide) x hx,
        hNotMSub _fvTok hFvS (hSplNeM _fvTok hFvTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hFvCap (by decide) x hx,
        Or.inr (hNotMSub _cTok hCtS (hSplNeM _cTok hCtTok) SPL_TOKEN_SIZE 72 57 hCtCap (by decide) x hx)⟩
  simp only [c2, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 3: UpdateMarketAuth (always fails!)
  by_cases c3 : (w.svm.readU8 (ix.ptr + 0) == IxOp.updateMarketAuth) = true
  · simp only [c3, ↓reduceIte] at k2; exact absurd k2 (compiled_op3_updateMarketAuth_fails input w.svm w'.svm)
  simp only [c3, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 4: UpdateOracle (`compiled_op4_updateOracle_spec_ext` exposes `MktInsPres`!)
  by_cases c4 : (w.svm.readU8 (ix.ptr + 0) == IxOp.updateOracle) = true
  · simp only [c4, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.updateOracle := beq_iff_eq.mp c4
    obtain ⟨mkt, _oAuth, ix0, progId0, hP2, _, _, hMktLen, _, _, _, hBody⟩ :=
      compiled_op4_updateOracle_spec_ext (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', _, hRMkt, _⟩ := parseStrict2_reach hP2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hMktS := hInTxSlot mkt hRMkt
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have ⟨_, _, _, _, _, _, hFrame, hInsPres⟩ := hBody (hValidOf hMktS hMktCap)
    by_cases hEqM : mkt = m.base
    · subst hEqM; exact hPresDone (by rw [hOpE]; decide) hInsPres
    · exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
        hFrame x (hXLo x hx) (hNotM mkt hMktS hEqM MktOff.size hMktCap x hx)
  simp only [c4, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 5: InitPortfolio
  by_cases c5 : (w.svm.readU8 (ix.ptr + 0) == IxOp.initPortfolio) = true
  · simp only [c5, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.initPortfolio := beq_iff_eq.mp c5
    obtain ⟨dex, pfl, owner, ix0, progId0, hP3, _, _, hDexLen, hDexMag, _, hPflLen, hPfl0, hBody⟩ :=
      compiled_op5_initPortfolio_spec k2
    obtain ⟨n0, hP0', _, hNcOwn, hRDex, hRPfl, hROwn⟩ := parseStrict3_reach hP3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hPflS := hInTxSlot pfl hRPfl; have hOwnS := hInTxSlot owner hROwn
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl hRPfl; rw [hPflLen] at this; exact this
    have hDexNePfl : dex ≠ pfl := fun hEq => by rw [hEq, hPfl0] at hDexMag; exact absurd hDexMag (by decide)
    have hDisjFull : ∀ {a b lenA lenB : UInt64}, w.isAcctSlot a → w.isAcctSlot b → a ≠ b →
        lenA.toNat ≤ (w.slotCap a).toNat → lenB.toNat ≤ (w.slotCap b).toNat →
        UserSecurity.spansDisjoint a (88 + lenA) b (88 + lenB) := by
      intro a b lenA lenB ha hb hne hca hcb
      have hD := hInv.acctSlotDisj a b ha hb hne
      have hAB := hInv.acctSlotValid a ha; have hBB := hInv.acctSlotValid b hb
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have h1 := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap a) (by have := hAB.2; omega)
      have h2 := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap b) (by have := hBB.2; omega)
      have h3 := UserSecurity.u64_add_toNat_noWrap 88 lenA (by have := hAB.2; omega)
      have h4 := UserSecurity.u64_add_toNat_noWrap 88 lenB (by have := hBB.2; omega)
      unfold UserSecurity.spansDisjoint at hD ⊢; rcases hD with d1 | d2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hOwnNePfl : owner ≠ pfl := by
      intro heq; subst owner
      have hnc := hNcOwn
      unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hnc
      simp only [Bind.bind, SolanaM.bind, Pure.pure] at hnc
      split at hnc
      · simp only [SolanaM.bind, SolanaM.pure] at hnc; injection hnc with h1 _
        rw [hPflLen] at h1
        have hEq1 := congrArg UInt64.toNat h1
        have hC0 : ((PflOff.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat = 11312 := by decide
        rw [UInt64.toNat_add, hC0] at hEq1
        have hlt := pfl.toNat_lt; have hsz : UInt64.size = 2 ^ 64 := rfl; omega
      · simp only [SolanaM.pure] at hnc; injection hnc with h1 _
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hEq1 := congrArg UInt64.toNat h1
        rw [UInt64.toNat_add, h8] at hEq1
        have hlt := pfl.toNat_lt; have hsz : UInt64.size = 2 ^ 64 := rfl; omega
    have hFrame := (hBody (hValidOf hDexS hDexCap) (hValidOf hPflS hPflCap) (hValidOf hOwnS (Nat.zero_le _))
      (hDisjFull hDexS hPflS hDexNePfl hDexCap hPflCap)
      (by have hD := hDisjFull (lenA := 0) hOwnS hPflS hOwnNePfl (Nat.zero_le _) hPflCap; exact hD)
      (by
        have hK := slot_disj_key_data hInv hOwnS hDexS hDexCap
        have hDD := validAccBuf_dataPtr (hValidOf hDexS hDexCap)
        have hOff : DexOff.nextPortfolioId.toNat + 8 ≤ DexOff.size.toNat := by decide
        have hAdd := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.nextPortfolioId (by omega)
        have h8 : (8 : UInt64).toNat = 8 := rfl
        unfold UserSecurity.spansDisjoint at hK ⊢; rcases hK with d1 | d2
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))).2.2.2.2.2.2
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (hXLo x hx)
        (hNotMSub dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.nextPortfolioId 8 hDexCap (by decide) x hx)
        (hNotM pfl hPflS (hMagNeM pfl 0 hPfl0 (by decide)) PflOff.size hPflCap x hx)
  simp only [c5, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 6: DepositCollateral
  by_cases c6 : (w.svm.readU8 (ix.ptr + 0) == IxOp.depositCollateral) = true
  · simp only [c6, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.depositCollateral := beq_iff_eq.mp c6
    obtain ⟨dex, pfl, _owner, ownerTok, _mint, vaultPda, _tokProg, ix0, progId0, _amt,
      hP7, _, hDexOwn, hDexLen, hDexMag, hPflOwn, hPflLen, hPflMag, _, _, _, _, _, hOtTok, hVpTok, _, hBody⟩ :=
      compiled_op6_depositCollateral_spec hTx.splLaw k2
    obtain ⟨n0, hP0', hRDex, hRPfl, _, hROt, _, hRVp, _⟩ := parseStrict7_reach hP7
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hPflS := hInTxSlot pfl hRPfl
    have hOtS := hInTxSlot ownerTok hROt; have hVpS := hInTxSlot vaultPda hRVp
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl hRPfl; rw [hPflLen] at this; exact this
    have ⟨hOtCap, _⟩ := splTokAcc_cap hInv hOtS hOtTok
    have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have hPflOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr pfl) = w.percProg := by rw [← hProgEq]; exact hPflOwn
    have hFrame := (hBody (hValidOf hDexS hDexCap) (hValidOf hPflS hPflCap) (hValidOf hVpS hVpCap) (hValidOf hOtS hOtCap)
      (hDisjDataOfNe hDexS hPflS (fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide)) hDexCap hPflCap)
      (hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap)
      (hDisjDataOfNe hDexS hOtS (splTokAcc_ne_perc hInv hOtTok hDexOwnP).symm hDexCap hOtCap)
      (hDisjDataOfNe hPflS hVpS (splTokAcc_ne_perc hInv hVpTok hPflOwnP).symm hPflCap hVpCap)
      (hDisjDataOfNe hPflS hOtS (splTokAcc_ne_perc hInv hOtTok hPflOwnP).symm hPflCap hOtCap)).2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (hXLo x hx)
        (hNotMSub dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
        (hNotMSub dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.totalCapital 8 hDexCap (by decide) x hx)
        (hNotMSub pfl hPflS (hMagNeM pfl MAGIC_PORTFOLIO hPflMag (by decide)) PflOff.size PflOff.capital 8 hPflCap (by decide) x hx)
        (hNotMSub vaultPda hVpS (hSplNeM vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx)
        (hNotMSub ownerTok hOtS (hSplNeM ownerTok hOtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hOtCap (by decide) x hx)
        (Or.inr (hNotMSub ownerTok hOtS (hSplNeM ownerTok hOtTok) SPL_TOKEN_SIZE 72 57 hOtCap (by decide) x hx))
  simp only [c6, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 7: WithdrawCollateral
  by_cases c7 : (w.svm.readU8 (ix.ptr + 0) == IxOp.withdrawCollateral) = true
  · simp only [c7, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.withdrawCollateral := beq_iff_eq.mp c7
    obtain ⟨dex, pfl, _owner, destTok, _mint, vaultPda, tokProg, ix0, progId0, _amt,
      hP7, _, hDexOwn, hDexLen, hDexMag, hPflOwn, hPflLen, hPflMag, _, _, _, _, _, _, hToks, hBody⟩ :=
      compiled_op7_withdrawCollateral_spec hTx.splLaw (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', hRDex, hRPfl, _, hRDt, _, hRVp, hRTk⟩ := parseStrict7_reach hP7
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hPflS := hInTxSlot pfl hRPfl
    have hDtS := hInTxSlot destTok hRDt; have hVpS := hInTxSlot vaultPda hRVp; have hTkS := hInTxSlot tokProg hRTk
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl hRPfl; rw [hPflLen] at this; exact this
    have ⟨hVpTok, hDtTok⟩ := hToks (hValidOf hDexS hDexCap) (hValidOf hPflS hPflCap)
      (hValidOf hTkS (Nat.zero_le _)) (hValidOf hVpS (Nat.zero_le _)) (hValidOf hDtS (Nat.zero_le _))
      (hdrDisj_of_slot hInv hTkS hDexS hDexCap) (hdrDisj_of_slot hInv hTkS hPflS hPflCap)
      (hdrDisj_of_slot hInv hVpS hDexS hDexCap) (hdrDisj_of_slot hInv hVpS hPflS hPflCap)
      (hdrDisj_of_slot hInv hDtS hDexS hDexCap) (hdrDisj_of_slot hInv hDtS hPflS hPflCap)
    have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
    have ⟨hDtCap, _⟩ := splTokAcc_cap hInv hDtS hDtTok
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have hPflOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr pfl) = w.percProg := by rw [← hProgEq]; exact hPflOwn
    have hFrame := (hBody (hValidOf hDexS hDexCap) (hValidOf hPflS hPflCap) (hValidOf hVpS hVpCap) (hValidOf hDtS hDtCap)
      (hValidOf hTkS (Nat.zero_le _))
      (hDisjDataOfNe hDexS hPflS (fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide)) hDexCap hPflCap)
      (hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap)
      (hDisjDataOfNe hDexS hDtS (splTokAcc_ne_perc hInv hDtTok hDexOwnP).symm hDexCap hDtCap)
      (hDisjDataOfNe hPflS hVpS (splTokAcc_ne_perc hInv hVpTok hPflOwnP).symm hPflCap hVpCap)
      (hDisjDataOfNe hPflS hDtS (splTokAcc_ne_perc hInv hDtTok hPflOwnP).symm hPflCap hDtCap)
      (slot_disj_key_data hInv hTkS hDexS hDexCap) (slot_disj_key_data hInv hTkS hPflS hPflCap)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (hXLo x hx)
        (hNotMSub dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
        (hNotMSub dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.totalCapital 8 hDexCap (by decide) x hx)
        (hNotMSub pfl hPflS (hMagNeM pfl MAGIC_PORTFOLIO hPflMag (by decide)) PflOff.size PflOff.capital 8 hPflCap (by decide) x hx)
        (hNotMSub vaultPda hVpS (hSplNeM vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx)
        (hNotMSub destTok hDtS (hSplNeM destTok hDtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hDtCap (by decide) x hx)
  simp only [c7, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 8: DepositInsurance (`compiled_op8_depositInsurance_spec_ext` exposes `MktInsOp8Nav` + `mktIns' = mktIns + amt`!)
  by_cases c8 : (w.svm.readU8 (ix.ptr + 0) == IxOp.depositInsurance) = true
  · simp only [c8, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.depositInsurance := beq_iff_eq.mp c8
    obtain ⟨dex, mkt, receipt, _lp, lpTok, _mint, vaultPda, tokProg, ix0, progId0, amt, donate,
      hP8, _, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, _, _, _, _, _, _, hRecInfo, hToks, hBody⟩ :=
      compiled_op8_depositInsurance_spec_ext hTx.splLaw (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', _, hRDex, hRMkt, hRRec, _, hRLt, _, hRVp, hRTk⟩ := parse8_reach hP8
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt; have hRecS := hInTxSlot receipt hRRec
    have hLtS := hInTxSlot lpTok hRLt; have hVpS := hInTxSlot vaultPda hRVp; have hTkS := hInTxSlot tokProg hRTk
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have hMktOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr mkt) = w.percProg := by rw [← hProgEq]; exact hMktOwn
    have hRecCap : donate = 0 → InsOff.size.toNat ≤ (w.slotCap receipt).toNat := fun hd0 => by
      have := hInTxLenLe receipt hRRec; rw [(hRecInfo hd0).2.1] at this; exact this
    have ⟨hLtTok, hVpTok⟩ := hToks (hValidOf hTkS (Nat.zero_le _)) (hValidOf hVpS (Nat.zero_le _)) (hValidOf hLtS (Nat.zero_le _))
      (fun hd0 => ⟨hValidOf hRecS (hRecCap hd0),
        hdrDisj_of_slot hInv hTkS hRecS (hRecCap hd0),
        hdrDisj_of_slot hInv hVpS hRecS (hRecCap hd0),
        hdrDisj_of_slot hInv hLtS hRecS (hRecCap hd0)⟩)
    have ⟨hLtCap, _⟩ := splTokAcc_cap hInv hLtS hLtTok
    have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
    have hRecNeM : donate = 0 → receipt ≠ m.base := fun hd0 hEq => by
      have hRL := (hRecInfo hd0).2.1
      rw [hEq, hMLen] at hRL; exact absurd hRL (by decide)
    have hRes := hBody (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap) (hValidOf hVpS hVpCap) (hValidOf hLtS hLtCap)
      (hValidOf hTkS (Nat.zero_le _))
      (fun hd0 =>
        let hRecOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr receipt) = w.percProg := by
          rw [← hProgEq]; exact (hRecInfo hd0).1
        ⟨hValidOf hRecS (hRecCap hd0),
         hDisjDataOfNe hRecS hDexS (fun hEq => by have hRL := (hRecInfo hd0).2.1; rw [hEq, hDexLen] at hRL; exact absurd hRL (by decide)) (hRecCap hd0) hDexCap,
         hDisjDataOfNe hRecS hMktS (fun hEq => by have hRL := (hRecInfo hd0).2.1; rw [hEq, hMktLen] at hRL; exact absurd hRL (by decide)) (hRecCap hd0) hMktCap,
         hDisjDataOfNe hRecS hVpS (splTokAcc_ne_perc hInv hVpTok hRecOwnP).symm (hRecCap hd0) hVpCap,
         hDisjDataOfNe hRecS hLtS (splTokAcc_ne_perc hInv hLtTok hRecOwnP).symm (hRecCap hd0) hLtCap,
         (slot_disj_key_data hInv hTkS hRecS (hRecCap hd0)).symm⟩)
      (hDisjDataOfNe hDexS hMktS (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide)) hDexCap hMktCap)
      (hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap)
      (hDisjDataOfNe hDexS hLtS (splTokAcc_ne_perc hInv hLtTok hDexOwnP).symm hDexCap hLtCap)
      (hDisjDataOfNe hMktS hVpS (splTokAcc_ne_perc hInv hVpTok hMktOwnP).symm hMktCap hVpCap)
      (hDisjDataOfNe hMktS hLtS (splTokAcc_ne_perc hInv hLtTok hMktOwnP).symm hMktCap hLtCap)
    have hMIEq := hRes.2.2.2.1
    have hFrame := hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hNav8 := hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    by_cases hEqM : mkt = m.base
    · subst hEqM
      have hKeep := registry_keeps_mkt_ne_close hm hTx.registryOk hP0 (by rw [hOpE]; decide)
      have hRaw : MktInsRawStepRel m w w' :=
        ⟨⟨hKeep, hNav8.1, fun _ hSh => (hNav8.2 hSh).2⟩,
         fun _ hSh => ⟨(hNav8.2 hSh).1, by
           change mktIns w.svm (AccountView.dataPtr m.base) ≤ mktIns w'.svm (AccountView.dataPtr m.base)
           rw [hMIEq]; exact Nat.le_add_right _ _⟩⟩
      exact ⟨hRaw.1, fun _ => hRaw⟩
    · exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
        hFrame x (hXLo x hx)
          (hNotMSub dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
          (hNotMSub dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.totalInsurance 8 hDexCap (by decide) x hx)
          (hNotMSub mkt hMktS hEqM MktOff.size MktOff.insurance 8 hMktCap (by decide) x hx)
          (hNotMSub mkt hMktS hEqM MktOff.size MktOff.totalInsShares 8 hMktCap (by decide) x hx)
          (hNotMSub vaultPda hVpS (hSplNeM vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx)
          (hNotMSub lpTok hLtS (hSplNeM lpTok hLtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hLtCap (by decide) x hx)
          (Or.inr (hNotMSub lpTok hLtS (hSplNeM lpTok hLtTok) SPL_TOKEN_SIZE 72 57 hLtCap (by decide) x hx))
          (if hd0 : donate = 0 then Or.inr (hNotM receipt hRecS (hRecNeM hd0) InsOff.size (hRecCap hd0) x hx) else Or.inl hd0)
  simp only [c8, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 9: WithdrawInsurance (`compiled_op9_withdrawInsurance_spec_ext` exposes `MktInsOp9Nav`!)
  by_cases c9 : (w.svm.readU8 (ix.ptr + 0) == IxOp.withdrawInsurance) = true
  · simp only [c9, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.withdrawInsurance := beq_iff_eq.mp c9
    obtain ⟨dex, mkt, receipt, _lp, destTok, _mint, vaultPda, tokProg, ix0, progId0, payout,
      hP8, _, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, hRecOwn, hRecLen, hRecMag, _, _, _, _, _, hToks, hBody⟩ :=
      compiled_op9_withdrawInsurance_spec_ext hTx.splLaw (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', hRDex, hRMkt, hRRec, _, hRDt, _, hRVp, hRTk⟩ := parseStrict8_reach hP8
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt; have hRecS := hInTxSlot receipt hRRec
    have hDtS := hInTxSlot destTok hRDt; have hVpS := hInTxSlot vaultPda hRVp; have hTkS := hInTxSlot tokProg hRTk
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hRecCap : InsOff.size.toNat ≤ (w.slotCap receipt).toNat := by have := hInTxLenLe receipt hRRec; rw [hRecLen] at this; exact this
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have hMktOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr mkt) = w.percProg := by rw [← hProgEq]; exact hMktOwn
    have hRecOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr receipt) = w.percProg := by rw [← hProgEq]; exact hRecOwn
    have hTokIf : payout > 0 → SplTokAcc w.svm vaultPda ∧ SplTokAcc w.svm destTok := fun hPos =>
      hToks hPos (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap) (hValidOf hRecS hRecCap)
        (hValidOf hTkS (Nat.zero_le _)) (hValidOf hVpS (Nat.zero_le _)) (hValidOf hDtS (Nat.zero_le _))
        (hdrDisj_of_slot hInv hTkS hDexS hDexCap) (hdrDisj_of_slot hInv hTkS hMktS hMktCap) (hdrDisj_of_slot hInv hTkS hRecS hRecCap)
        (hdrDisj_of_slot hInv hVpS hDexS hDexCap) (hdrDisj_of_slot hInv hVpS hMktS hMktCap) (hdrDisj_of_slot hInv hVpS hRecS hRecCap)
        (hdrDisj_of_slot hInv hDtS hDexS hDexCap) (hdrDisj_of_slot hInv hDtS hMktS hMktCap) (hdrDisj_of_slot hInv hDtS hRecS hRecCap)
    have hRes := hBody (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap) (hValidOf hRecS hRecCap) (hValidOf hTkS (Nat.zero_le _))
      (hDisjDataOfNe hDexS hMktS (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide)) hDexCap hMktCap)
      (hDisjDataOfNe hDexS hRecS (fun hEq => by rw [hEq, hRecMag] at hDexMag; exact absurd hDexMag (by decide)) hDexCap hRecCap)
      (hDisjDataOfNe hMktS hRecS (fun hEq => by rw [hEq, hRecMag] at hMktMag; exact absurd hMktMag (by decide)) hMktCap hRecCap)
      (slot_disj_key_data hInv hTkS hDexS hDexCap) (slot_disj_key_data hInv hTkS hMktS hMktCap) (slot_disj_key_data hInv hTkS hRecS hRecCap)
      (fun hPos =>
        let ⟨hVpTok, hDtTok⟩ := hTokIf hPos
        let ⟨hVpCap, hVpBuf⟩ := splTokAcc_cap hInv hVpS hVpTok
        let ⟨hDtCap, hDtBuf⟩ := splTokAcc_cap hInv hDtS hDtTok
        ⟨hVpBuf, hDtBuf,
         hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap,
         hDisjDataOfNe hDexS hDtS (splTokAcc_ne_perc hInv hDtTok hDexOwnP).symm hDexCap hDtCap,
         hDisjDataOfNe hMktS hVpS (splTokAcc_ne_perc hInv hVpTok hMktOwnP).symm hMktCap hVpCap,
         hDisjDataOfNe hMktS hDtS (splTokAcc_ne_perc hInv hDtTok hMktOwnP).symm hMktCap hDtCap,
         hDisjDataOfNe hRecS hVpS (splTokAcc_ne_perc hInv hVpTok hRecOwnP).symm hRecCap hVpCap,
         hDisjDataOfNe hRecS hDtS (splTokAcc_ne_perc hInv hDtTok hRecOwnP).symm hRecCap hDtCap⟩)
    have hFrame := hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hNav9 := hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    by_cases hEqM : mkt = m.base
    · -- `Op 9` targeted `m.base`: per-share NAV is preserved, and `NotOp9OnMarket` is vacuous!
      have hNcMkt : AccountView.nextCursor dex w.svm = .ok mkt w.svm := by
        have hp8 := hP8
        unfold parseStrict8 at hp8
        obtain ⟨⟨x0, x1, x2, x3, x4, x5, x6, x7, ix', p'⟩, s1, h1', k1'⟩ := bind_ok_elim hp8
        obtain ⟨_, s2, h2', k2'⟩ := bind_ok_elim k1'; rw [requireNonDup_ok_pure h2'] at k2'
        obtain ⟨_, s3, h3', k3'⟩ := bind_ok_elim k2'; rw [requireNonDup_ok_pure h3'] at k3'
        obtain ⟨_, s4, h4', k4'⟩ := bind_ok_elim k3'; rw [requireNonDup_ok_pure h4'] at k4'
        obtain ⟨_, s5, h5', k5'⟩ := bind_ok_elim k4'; rw [requireNonDup_ok_pure h5'] at k5'
        obtain ⟨_, s6, h6', k6'⟩ := bind_ok_elim k5'; rw [requireNonDup_ok_pure h6'] at k6'
        obtain ⟨_, s7, h7', k7'⟩ := bind_ok_elim k6'; rw [requireNonDup_ok_pure h7'] at k7'
        obtain ⟨_, s8, h8', k8'⟩ := bind_ok_elim k7'; rw [requireNonDup_ok_pure h8'] at k8'
        obtain ⟨_, s9, h9', k9'⟩ := bind_ok_elim k8'; rw [requireNonDup_ok_pure h9'] at k9'
        injection k9' with heq hs1; subst s1
        rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨_, _, hNc, _⟩ := parse8_reach h1'
        exact hNc
      subst hEqM
      refine ⟨⟨registry_keeps_mkt_ne_close hm hTx.registryOk hP0 (by rw [hOpE]; decide), hNav9.1, fun _ _ => hNav9.2⟩,
              fun hNo9 => absurd rfl (hNo9 n0 dex ix0 progId0 hP0 hOpE m.base hNcMkt)⟩
    · apply hUnchDone (by rw [hOpE]; decide)
      intro x hx
      refine hFrame x (hXLo x hx)
        (hNotMSub dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
        (hNotMSub dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.totalInsurance 8 hDexCap (by decide) x hx)
        (hNotMSub mkt hMktS hEqM MktOff.size MktOff.insurance 8 hMktCap (by decide) x hx)
        (hNotMSub mkt hMktS hEqM MktOff.size MktOff.totalInsShares 8 hMktCap (by decide) x hx)
        (hNotMSub receipt hRecS (hMagNeM receipt MAGIC_INSURANCE hRecMag (by decide)) InsOff.size InsOff.shares 8 hRecCap (by decide) x hx) ?_
      by_cases hp0 : payout = 0
      · exact Or.inl hp0
      · have hPos : payout > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h0 => hp0 (UInt64.toNat_inj.mp h0))
        have ⟨hVpTok, hDtTok⟩ := hTokIf hPos
        have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
        have ⟨hDtCap, _⟩ := splTokAcc_cap hInv hDtS hDtTok
        exact Or.inr ⟨hNotMSub vaultPda hVpS (hSplNeM vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx,
          hNotMSub destTok hDtS (hSplNeM destTok hDtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hDtCap (by decide) x hx⟩
  simp only [c9, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 10: RefreshLeg (`KernelRel1.mktInsPres`)
  by_cases c10 : (w.svm.readU8 (ix.ptr + 0) == IxOp.refreshLeg) = true
  · simp only [c10, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.refreshLeg := beq_iff_eq.mp c10
    obtain ⟨n0, dex, mkt, pfl, ix0, progId0, _optFlag,
      hP0', hn3, hN1, hN2, _, hDexLen, hDexMag, _, hMktLen, hMktMag, _, hPflLen, hPflMag, _, _, _, hKR⟩ :=
      compiled_op10_refreshLeg_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have r1 : CursorReachableN dex w.svm 1 mkt := .next .zero hN1
    have r2 : CursorReachableN dex w.svm 2 pfl := .next r1 hN2
    have hRDex : AccInTx n0 dex w.svm dex := ⟨0, by omega, .zero⟩
    have hRMkt : AccInTx n0 dex w.svm mkt := ⟨1, by omega, r1⟩
    have hRPfl : AccInTx n0 dex w.svm pfl := ⟨2, by omega, r2⟩
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt; have hPflS := hInTxSlot pfl hRPfl
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl hRPfl; rw [hPflLen] at this; exact this
    have hRel := hKR (validLayout1_of_slots hInv hDexS hDexCap hMktS hMktCap hPflS hPflCap
      (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPflMag] at hMktMag; exact absurd hMktMag (by decide)))
    by_cases hEqM : mkt = m.base
    · subst hEqM; exact hPresDone (by rw [hOpE]; decide) hRel.mktInsPres
    · exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
        hRel.memOutside x (hXLo x hx)
          (hNotM dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
          (hNotM mkt hMktS hEqM MktOff.size hMktCap x hx)
          (hNotM pfl hPflS (hMagNeM pfl MAGIC_PORTFOLIO hPflMag (by decide)) PflOff.size hPflCap x hx)
  simp only [c10, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 11: Trade (`KernelRel2.mktInsPres`)
  by_cases c11 : (w.svm.readU8 (ix.ptr + 0) == IxOp.trade) = true
  · simp only [c11, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.trade := beq_iff_eq.mp c11
    obtain ⟨dex, mkt, pflL, _ownerL, pflS, _ownerSRaw, _ownerS, ix0, progId0,
      hP6, _, _, _, hPflNe, _, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag,
      _, hPLLen, hPLMag, _, hPSLen, hPSMag, _, _, _, _, _, hKR⟩ :=
      compiled_op11_trade_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', hRDex, hRMkt, hRPL, _, hRPS, _⟩ := parse6_reach hP6
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt
    have hPLS := hInTxSlot pflL hRPL; have hPSS := hInTxSlot pflS hRPS
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hPLCap : PflOff.size.toNat ≤ (w.slotCap pflL).toNat := by have := hInTxLenLe pflL hRPL; rw [hPLLen] at this; exact this
    have hPSCap : PflOff.size.toNat ≤ (w.slotCap pflS).toNat := by have := hInTxLenLe pflS hRPS; rw [hPSLen] at this; exact this
    have hRewLe := hInv.allMktRewBpsLe mkt hMktS (by rw [← hProgEq]; exact hMktOwn) hMktLen hMktMag
    have hRel := hKR (validLayout2_of_slots hInv hDexS hDexCap hMktS hMktCap hPLS hPLCap hPSS hPSCap
      (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPLMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPSMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPLMag] at hMktMag; exact absurd hMktMag (by decide))
      (fun hEq => by rw [hEq, hPSMag] at hMktMag; exact absurd hMktMag (by decide))
      (fun hEq => hPflNe (by rw [hEq]))) hRewLe
    by_cases hEqM : mkt = m.base
    · subst hEqM; exact hPresDone (by rw [hOpE]; decide) hRel.mktInsPres
    · exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
        hRel.memOutside x (hXLo x hx)
          (hNotM dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
          (hNotM mkt hMktS hEqM MktOff.size hMktCap x hx)
          (hNotM pflL hPLS (hMagNeM pflL MAGIC_PORTFOLIO hPLMag (by decide)) PflOff.size hPLCap x hx)
          (hNotM pflS hPSS (hMagNeM pflS MAGIC_PORTFOLIO hPSMag (by decide)) PflOff.size hPSCap x hx)
  simp only [c11, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 12: Liquidate (`compiled_op12_liquidate_spec_ext` exposes `MktInsPres` in BOTH mode 0 & mode 1!)
  by_cases c12 : (w.svm.readU8 (ix.ptr + 0) == IxOp.liquidate) = true
  · simp only [c12, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.liquidate := beq_iff_eq.mp c12
    obtain ⟨n0, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix0, progId0, mode, liqFee,
      hP0', hn7, hN1, hN2, hN3, hN4, hN5, hN6, hModeLe, _, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, hPflOwn, hPflLen, hPflMag,
      _, _, _, _, _, hBody⟩ :=
      compiled_op12_liquidate_spec_ext hTx.splLaw (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have r1 : CursorReachableN dex w.svm 1 mkt := .next .zero hN1
    have r2 : CursorReachableN dex w.svm 2 pfl := .next r1 hN2
    have r3 : CursorReachableN dex w.svm 3 liqTok := .next r2 hN3
    have r4 : CursorReachableN dex w.svm 4 mint := .next r3 hN4
    have r5 : CursorReachableN dex w.svm 5 vaultPda := .next r4 hN5
    have r6 : CursorReachableN dex w.svm 6 tokProg := .next r5 hN6
    have hDexS := hInTxSlot dex ⟨0, by omega, .zero⟩
    have hMktS := hInTxSlot mkt ⟨1, by omega, r1⟩
    have hPflS := hInTxSlot pfl ⟨2, by omega, r2⟩
    have hLtS  := hInTxSlot liqTok ⟨3, by omega, r3⟩
    have hVpS  := hInTxSlot vaultPda ⟨5, by omega, r5⟩
    have hTkS  := hInTxSlot tokProg ⟨6, by omega, r6⟩
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex ⟨0, by omega, .zero⟩; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt ⟨1, by omega, r1⟩; rw [hMktLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl ⟨2, by omega, r2⟩; rw [hPflLen] at this; exact this
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have hMktOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr mkt) = w.percProg := by rw [← hProgEq]; exact hMktOwn
    have hPflOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr pfl) = w.percProg := by rw [← hProgEq]; exact hPflOwn
    have hDexNeMkt : dex ≠ mkt := fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide)
    have hDexNePfl : dex ≠ pfl := fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide)
    have hMktNePfl : mkt ≠ pfl := fun hEq => by rw [hEq, hPflMag] at hMktMag; exact absurd hMktMag (by decide)
    have ⟨hTokAcc, hBody2⟩ := hBody
      (validLayout1_of_slots hInv hDexS hDexCap hMktS hMktCap hPflS hPflCap hDexNeMkt hDexNePfl hMktNePfl)
      (hValidOf hTkS (Nat.zero_le _))
      (slot_disj_key_data hInv hTkS hDexS hDexCap)
      (slot_disj_key_data hInv hTkS hMktS hMktCap)
      (slot_disj_key_data hInv hTkS hPflS hPflCap)
    have hTokIf : liqFee > 0 → SplTokAcc w.svm vaultPda ∧ SplTokAcc w.svm liqTok := fun hPos =>
      hTokAcc hPos (hValidOf hVpS (Nat.zero_le _)) (hValidOf hLtS (Nat.zero_le _))
        (hdrDisj_of_slot hInv hVpS hDexS hDexCap) (hdrDisj_of_slot hInv hVpS hMktS hMktCap) (hdrDisj_of_slot hInv hVpS hPflS hPflCap)
        (hdrDisj_of_slot hInv hLtS hDexS hDexCap) (hdrDisj_of_slot hInv hLtS hMktS hMktCap) (hdrDisj_of_slot hInv hLtS hPflS hPflCap)
    have hOp12 := hBody2 (fun hPos => by
      have ⟨hVpTok, hLtTok⟩ := hTokIf hPos
      have ⟨hVpCap, hVpBuf⟩ := splTokAcc_cap hInv hVpS hVpTok
      have ⟨hLtCap, hLtBuf⟩ := splTokAcc_cap hInv hLtS hLtTok
      exact ⟨hVpBuf, hLtBuf,
        hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap,
        hDisjDataOfNe hDexS hLtS (splTokAcc_ne_perc hInv hLtTok hDexOwnP).symm hDexCap hLtCap,
        hDisjDataOfNe hMktS hVpS (splTokAcc_ne_perc hInv hVpTok hMktOwnP).symm hMktCap hVpCap,
        hDisjDataOfNe hMktS hLtS (splTokAcc_ne_perc hInv hLtTok hMktOwnP).symm hMktCap hLtCap,
        hDisjDataOfNe hPflS hVpS (splTokAcc_ne_perc hInv hVpTok hPflOwnP).symm hPflCap hVpCap,
        hDisjDataOfNe hPflS hLtS (splTokAcc_ne_perc hInv hLtTok hPflOwnP).symm hPflCap hLtCap⟩)
    have hTokDisjX : ∀ x, UserSecurity.inSpan (AccountView.dataPtr m.base) MktOff.size x →
        liqFee = 0 ∨ (¬ UserSecurity.inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 x ∧
                      ¬ UserSecurity.inSpan (AccountView.dataPtr liqTok + SPL_TOKEN_AMOUNT_OFF) 8 x) := by
      intro x hx
      by_cases hf0 : liqFee = 0
      · exact Or.inl hf0
      · have hPos : liqFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h0 => hf0 (UInt64.toNat_inj.mp h0))
        have ⟨hVpTok, hLtTok⟩ := hTokIf hPos
        have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
        have ⟨hLtCap, _⟩ := splTokAcc_cap hInv hLtS hLtTok
        exact Or.inr ⟨hNotMSub vaultPda hVpS (hSplNeM vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx,
          hNotMSub liqTok hLtS (hSplNeM liqTok hLtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hLtCap (by decide) x hx⟩
    by_cases hm0 : mode = 0
    · have hM0 := hOp12.1 hm0
      have hFrame := hM0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hInsPres := hM0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      by_cases hEqM : mkt = m.base
      · subst hEqM; exact hPresDone (by rw [hOpE]; decide) hInsPres
      · exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
          hFrame x (hXLo x hx)
            (hNotM dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
            (hNotM mkt hMktS hEqM MktOff.size hMktCap x hx)
            (hNotM pfl hPflS (hMagNeM pfl MAGIC_PORTFOLIO hPflMag (by decide)) PflOff.size hPflCap x hx)
            (hTokDisjX x hx)
    · have hm1 : mode = 1 := by
        have hne0 : mode.toNat ≠ 0 := fun h0 => hm0 (by cases mode with | ofBitVec bv => congr 1; exact BitVec.eq_of_toNat_eq h0)
        have h1 : mode.toNat = 1 := by omega
        cases mode with | ofBitVec bv => congr 1; exact BitVec.eq_of_toNat_eq h1
      have ⟨hn9, liqPfl, liqOwner, hNcLp, hPre1, hBody1⟩ := hOp12.2 hm1
        (hdrDisj_of_slot hInv hTkS hDexS hDexCap)
        (hdrDisj_of_slot hInv hTkS hMktS hMktCap)
        (hdrDisj_of_slot hInv hTkS hPflS hPflCap)
        (fun hPos => by
          have ⟨hVpTok, hLtTok⟩ := hTokIf hPos
          have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
          have ⟨hLtCap, _⟩ := splTokAcc_cap hInv hLtS hLtTok
          exact ⟨hdrDisj_of_slot hInv hTkS hVpS hVpCap, hdrDisj_of_slot hInv hTkS hLtS hLtCap⟩)
      have r7 : CursorReachableN dex w.svm 7 liqPfl := .next r6 hNcLp
      have hLpS := hInTxSlot liqPfl ⟨7, by omega, r7⟩
      have hProgDisj : ∀ (b sz : UInt64), w.isAcctSlot b → sz.toNat ≤ (w.slotCap b).toNat →
          ∀ a, UserSecurity.inSpan progId0 32 a → ¬ UserSecurity.inSpan (AccountView.dataPtr b) sz a := fun b sz hb hcap a ha hin => by
        have hd := hBufValid.2.2.2.1 b hb
        have hBD := validAccBuf_dataPtr (hValidOf hb hcap)
        have hBV := hInv.acctSlotValid b hb
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have h88Cap := UserSecurity.u64_add_toNat_noWrap 88 (w.slotCap b) (by have := hBV.2; omega)
        unfold UserSecurity.spansDisjoint at hd; unfold UserSecurity.inSpan at ha hin; rcases hd with d | d <;> omega
      have hKeyData : ∀ (k b sz : UInt64), w.isAcctSlot k → w.isAcctSlot b → sz.toNat ≤ (w.slotCap b).toNat →
          ∀ (a : UInt64), UserSecurity.inSpan (AccountView.keyPtr k) 32 a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr b) sz a := fun k b sz hk hb hcap a hx hin => by
        have hd := slot_disj_key_data hInv hk hb hcap
        unfold UserSecurity.spansDisjoint at hd; unfold UserSecurity.inSpan at hx hin; rcases hd with d | d <;> omega
      have hDBuf := hInv.acctSlotValid dex hDexS; have hPBuf := hInv.acctSlotValid pfl hPflS
      have hKeyDisj : ∀ (a : UInt64), (UserSecurity.inSpan progId0 32 a ∨ UserSecurity.inSpan (AccountView.keyPtr dex) 32 a ∨ UserSecurity.inSpan (AccountView.keyPtr pfl) 32 a) →
          UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat ∧
          ¬ UserSecurity.inSpan (AccountView.dataPtr dex) DexOff.size a ∧
          ¬ UserSecurity.inSpan (AccountView.dataPtr mkt) MktOff.size a ∧
          ¬ UserSecurity.inSpan (AccountView.dataPtr pfl) PflOff.size a ∧
          (liqFee = 0 ∨ (¬ UserSecurity.inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a ∧
                         ¬ UserSecurity.inSpan (AccountView.dataPtr liqTok) SPL_TOKEN_SIZE a)) := fun a ha => by
        have hLo : UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat := by
          rcases ha with h | h | h
          · have := hBufValid.1; unfold UserSecurity.inSpan at h; omega
          · have := validAccBuf_keyPtr hDBuf; have := hDBuf.1; unfold UserSecurity.inSpan at h; omega
          · have := validAccBuf_keyPtr hPBuf; have := hPBuf.1; unfold UserSecurity.inSpan at h; omega
        refine ⟨hLo, ?_, ?_, ?_, ?_⟩
        · rcases ha with h | h | h
          · exact hProgDisj dex DexOff.size hDexS hDexCap a h
          · exact hKeyData dex dex DexOff.size hDexS hDexS hDexCap a h
          · exact hKeyData pfl dex DexOff.size hPflS hDexS hDexCap a h
        · rcases ha with h | h | h
          · exact hProgDisj mkt MktOff.size hMktS hMktCap a h
          · exact hKeyData dex mkt MktOff.size hDexS hMktS hMktCap a h
          · exact hKeyData pfl mkt MktOff.size hPflS hMktS hMktCap a h
        · rcases ha with h | h | h
          · exact hProgDisj pfl PflOff.size hPflS hPflCap a h
          · exact hKeyData dex pfl PflOff.size hDexS hPflS hPflCap a h
          · exact hKeyData pfl pfl PflOff.size hPflS hPflS hPflCap a h
        · by_cases hf0 : liqFee = 0
          · exact Or.inl hf0
          · have hPos : liqFee > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h0 => hf0 (UInt64.toNat_inj.mp h0))
            have ⟨hVpTok, hLtTok⟩ := hTokIf hPos
            have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
            have ⟨hLtCap, _⟩ := splTokAcc_cap hInv hLtS hLtTok
            refine Or.inr ⟨?_, ?_⟩
            · rcases ha with h | h | h
              · exact hProgDisj vaultPda SPL_TOKEN_SIZE hVpS hVpCap a h
              · exact hKeyData dex vaultPda SPL_TOKEN_SIZE hDexS hVpS hVpCap a h
              · exact hKeyData pfl vaultPda SPL_TOKEN_SIZE hPflS hVpS hVpCap a h
            · rcases ha with h | h | h
              · exact hProgDisj liqTok SPL_TOKEN_SIZE hLtS hLtCap a h
              · exact hKeyData dex liqTok SPL_TOKEN_SIZE hDexS hLtS hLtCap a h
              · exact hKeyData pfl liqTok SPL_TOKEN_SIZE hPflS hLtS hLtCap a h
      have hDKp := validAccBuf_keyPtr hDBuf; have hPKp := validAccBuf_keyPtr hPBuf
      have hDkHi : (AccountView.keyPtr dex).toNat + 32 < 2 ^ 64 := by have := hDBuf.2; omega
      have hPkHi : (AccountView.keyPtr pfl).toNat + 32 < 2 ^ 64 := by have := hPBuf.2; omega
      have ⟨hNcLo, hPflNeLpK, hLpOwnE, hLpLenE⟩ := hPre1 (hValidOf hLpS (Nat.zero_le _))
        (hdrDisj_of_slot hInv hLpS hDexS hDexCap)
        (hdrDisj_of_slot hInv hLpS hMktS hMktCap)
        (hdrDisj_of_slot hInv hLpS hPflS hPflCap)
        (fun hPos => by
          have ⟨hVpTok, hLtTok⟩ := hTokIf hPos
          have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
          have ⟨hLtCap, _⟩ := splTokAcc_cap hInv hLtS hLtTok
          exact ⟨hdrDisj_of_slot hInv hLpS hVpS hVpCap, hdrDisj_of_slot hInv hLpS hLtS hLtCap⟩)
        hBufValid.2.1 hPkHi (fun a ha => hKeyDisj a (ha.elim Or.inl (Or.inr ∘ Or.inr)))
      have r8 : CursorReachableN dex w.svm 8 liqOwner := .next r7 hNcLo
      have hLoS := hInTxSlot liqOwner ⟨8, by omega, r8⟩
      have hLpCap : PflOff.size.toNat ≤ (w.slotCap liqPfl).toNat := by have := hInTxLenLe liqPfl ⟨7, by omega, r7⟩; rw [hLpLenE] at this; exact this
      have hLpOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr liqPfl) = w.percProg := by rw [← hProgEq]; exact hLpOwnE
      have hLpNeD : liqPfl ≠ dex := fun hEq => by rw [hEq, hDexLen] at hLpLenE; exact absurd hLpLenE (by decide)
      have hLpNeMkt : liqPfl ≠ mkt := fun hEq => by rw [hEq, hMktLen] at hLpLenE; exact absurd hLpLenE (by decide)
      have hLpNePfl : liqPfl ≠ pfl := fun hEq => hPflNeLpK (by rw [hEq])
      have hLpNeM : liqPfl ≠ m.base := fun hEq => by rw [hEq, hMLen] at hLpLenE; exact absurd hLpLenE (by decide)
      have hB1 := hBody1 (hValidOf hLpS hLpCap)
        (hdrDisj_of_slot hInv hLpS hDexS hDexCap) (hdrDisj_of_slot hInv hLpS hMktS hMktCap) (hdrDisj_of_slot hInv hLpS hPflS hPflCap)
        (hDisjDataOfNe hLpS hDexS hLpNeD hLpCap hDexCap) (hDisjDataOfNe hLpS hMktS hLpNeMkt hLpCap hMktCap)
        (hDisjDataOfNe hLpS hPflS hLpNePfl hLpCap hPflCap)
        (hValidOf hLoS (Nat.zero_le _))
        (hdrDisj_of_slot hInv hLoS hDexS hDexCap) (hdrDisj_of_slot hInv hLoS hMktS hMktCap) (hdrDisj_of_slot hInv hLoS hPflS hPflCap)
        (fun hPos => by
          have ⟨hVpTok, hLtTok⟩ := hTokIf hPos
          have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
          have ⟨hLtCap, _⟩ := splTokAcc_cap hInv hLtS hLtTok
          exact ⟨hdrDisj_of_slot hInv hLpS hVpS hVpCap, hdrDisj_of_slot hInv hLpS hLtS hLtCap,
            hDisjDataOfNe hLpS hVpS (splTokAcc_ne_perc hInv hVpTok hLpOwnP).symm hLpCap hVpCap,
            hDisjDataOfNe hLpS hLtS (splTokAcc_ne_perc hInv hLtTok hLpOwnP).symm hLpCap hLtCap,
            hdrDisj_of_slot hInv hLoS hVpS hVpCap, hdrDisj_of_slot hInv hLoS hLtS hLtCap⟩)
        hBufValid.2.1 hDkHi hPkHi hKeyDisj
      have hFrame := hB1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hInsPres := hB1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      by_cases hEqM : mkt = m.base
      · subst hEqM; exact hPresDone (by rw [hOpE]; decide) hInsPres
      · exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
          hFrame x (hXLo x hx)
            (hNotM dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
            (hNotM mkt hMktS hEqM MktOff.size hMktCap x hx)
            (hNotM pfl hPflS (hMagNeM pfl MAGIC_PORTFOLIO hPflMag (by decide)) PflOff.size hPflCap x hx)
            (hNotM liqPfl hLpS hLpNeM PflOff.size hLpCap x hx)
            (hTokDisjX x hx)
  simp only [c12, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 13: ClearDeadLeg (`KernelRel1.mktInsPres`)
  by_cases c13 : (w.svm.readU8 (ix.ptr + 0) == IxOp.clearDeadLeg) = true
  · simp only [c13, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.clearDeadLeg := beq_iff_eq.mp c13
    obtain ⟨dex, mkt, pfl, ix0, progId0, hP3, _, hDexLen, hDexMag, _, hMktLen, hMktMag, _, hPflLen, hPflMag, _, _, hKR⟩ :=
      compiled_op13_clearDeadLeg_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', _, _, hRDex, hRMkt, hRPfl⟩ := parseStrict3_reach hP3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt; have hPflS := hInTxSlot pfl hRPfl
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl hRPfl; rw [hPflLen] at this; exact this
    have hRel := hKR (validLayout1_of_slots hInv hDexS hDexCap hMktS hMktCap hPflS hPflCap
      (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPflMag] at hMktMag; exact absurd hMktMag (by decide)))
    by_cases hEqM : mkt = m.base
    · subst hEqM; exact hPresDone (by rw [hOpE]; decide) hRel.mktInsPres
    · exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
        hRel.memOutside x (hXLo x hx)
          (hNotM dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
          (hNotM mkt hMktS hEqM MktOff.size hMktCap x hx)
          (hNotM pfl hPflS (hMagNeM pfl MAGIC_PORTFOLIO hPflMag (by decide)) PflOff.size hPflCap x hx)
  simp only [c13, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 14: StartWindDown (writes ONLY `status` (offset 4) and `windDownSlot` (offset 344))
  by_cases c14 : (w.svm.readU8 (ix.ptr + 0) == IxOp.startWindDown) = true
  · simp only [c14, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.startWindDown := beq_iff_eq.mp c14
    obtain ⟨mkt, _caller, ix0, progId0, hP2, _, _, hMktLen, _, _, hBody⟩ :=
      compiled_op14_startWindDown_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', _, hRMkt, _⟩ := parseStrict2_reach hP2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hMktS := hInTxSlot mkt hRMkt
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hFrame := (hBody (hValidOf hMktS hMktCap)).2.2.2.2.2.2.2.2.2
    by_cases hEqM : mkt = m.base
    · subst hEqM
      have h416 : MktOff.size.toNat = 416 := rfl
      have h4 : MktOff.status.toNat = 4 := rfl
      have h6 : MktOff.maxFrontBps.toNat = 6 := rfl
      have h224 : MktOff.insurance.toNat = 224 := rfl
      have h248 : MktOff.totalInsShares.toNat = 248 := rfl
      have h344 : MktOff.windDownSlot.toNat = 128 := rfl
      have hm4 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr m.base) MktOff.status (by omega)
      have hm6 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr m.base) MktOff.maxFrontBps (by omega)
      have hm224 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr m.base) MktOff.insurance (by omega)
      have hm248 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr m.base) MktOff.totalInsShares (by omega)
      have hm344 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr m.base) MktOff.windDownSlot (by omega)
      have h2n : (2 : UInt64).toNat = 2 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
      exact hPresDone (by rw [hOpE]; decide) (mktThreeFields_to_mktInsPres hMBuf
        (fun x hx => hFrame x (by unfold UserSecurity.inSpan at hx; omega)
          (fun heq => by unfold UserSecurity.inSpan at hx; rw [heq] at hx; omega)
          (fun hin => by unfold UserSecurity.inSpan at hx hin; omega))
        (fun x hx => hFrame x (by unfold UserSecurity.inSpan at hx; omega)
          (fun heq => by unfold UserSecurity.inSpan at hx; rw [heq] at hx; omega)
          (fun hin => by unfold UserSecurity.inSpan at hx hin; omega))
        (fun x hx => hFrame x (by unfold UserSecurity.inSpan at hx; omega)
          (fun heq => by unfold UserSecurity.inSpan at hx; rw [heq] at hx; omega)
          (fun hin => by unfold UserSecurity.inSpan at hx hin; omega)))
    · exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
        hFrame x (hXLo x hx)
          (fun hEq => hNotMSub mkt hMktS hEqM MktOff.size MktOff.status 1 hMktCap (by decide) x hx
            (by rw [hEq]; unfold UserSecurity.inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega))
          (hNotMSub mkt hMktS hEqM MktOff.size MktOff.windDownSlot 8 hMktCap (by decide) x hx)
  simp only [c14, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 15: ForceClosePair (`KernelRel2.mktInsPres`)
  by_cases c15 : (w.svm.readU8 (ix.ptr + 0) == IxOp.forceClosePair) = true
  · simp only [c15, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.forceClosePair := beq_iff_eq.mp c15
    obtain ⟨dex, mkt, pflL, pflS, ix0, progId0, hP4, hPLNePSk, _, hDexLen, hDexMag, _, hMktLen, hMktMag,
      _, hPLLen, hPLMag, _, hPSLen, hPSMag, _, _, _, hKR⟩ :=
      compiled_op15_forceClosePair_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', hRDex, hRMkt, hRPL, hRPS⟩ := parseStrict4_reach hP4
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt
    have hPLS := hInTxSlot pflL hRPL; have hPSS := hInTxSlot pflS hRPS
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hPLCap : PflOff.size.toNat ≤ (w.slotCap pflL).toNat := by have := hInTxLenLe pflL hRPL; rw [hPLLen] at this; exact this
    have hPSCap : PflOff.size.toNat ≤ (w.slotCap pflS).toNat := by have := hInTxLenLe pflS hRPS; rw [hPSLen] at this; exact this
    have hRel := hKR (validLayout2_of_slots hInv hDexS hDexCap hMktS hMktCap hPLS hPLCap hPSS hPSCap
      (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPLMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPSMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPLMag] at hMktMag; exact absurd hMktMag (by decide))
      (fun hEq => by rw [hEq, hPSMag] at hMktMag; exact absurd hMktMag (by decide))
      (fun hEq => hPLNePSk (by rw [hEq])))
    by_cases hEqM : mkt = m.base
    · subst hEqM; exact hPresDone (by rw [hOpE]; decide) hRel.mktInsPres
    · exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
        hRel.memOutside x (hXLo x hx)
          (hNotM dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
          (hNotM mkt hMktS hEqM MktOff.size hMktCap x hx)
          (hNotM pflL hPLS (hMagNeM pflL MAGIC_PORTFOLIO hPLMag (by decide)) PflOff.size hPLCap x hx)
          (hNotM pflS hPSS (hMagNeM pflS MAGIC_PORTFOLIO hPSMag (by decide)) PflOff.size hPSCap x hx)
  simp only [c15, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 16: ResolveMarket (`compiled_op16_resolveMarket_spec_ext` exposes `MktInsPres`!)
  by_cases c16 : (w.svm.readU8 (ix.ptr + 0) == IxOp.resolveMarket) = true
  · simp only [c16, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.resolveMarket := beq_iff_eq.mp c16
    obtain ⟨dex, mkt, ix0, progId0, hP2, _, hDexLen, hDexMag, _, hMktLen, hMktMag, _, _, _, _, hBody⟩ :=
      compiled_op16_resolveMarket_spec_ext k2
    obtain ⟨n0, hP0', _, hRDex, hRMkt⟩ := parseStrict2_reach hP2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have ⟨_, _, _, _, _, _, _, _, _, _, _, hFrame, hInsPres⟩ :=
      hBody (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap)
        (hDisjDataOfNe hDexS hMktS (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide)) hDexCap hMktCap)
    by_cases hEqM : mkt = m.base
    · subst hEqM; exact hPresDone (by rw [hOpE]; decide) hInsPres
    · exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
        hFrame x (hXLo x hx)
          (hNotM dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
          (hNotM mkt hMktS hEqM MktOff.size hMktCap x hx)
  simp only [c16, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 17: ClaimResolved (`KernelRel1.mktInsPres`)
  by_cases c17 : (w.svm.readU8 (ix.ptr + 0) == IxOp.claimResolved) = true
  · simp only [c17, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.claimResolved := beq_iff_eq.mp c17
    obtain ⟨dex, mkt, pfl, ix0, progId0, hP3, _, hDexLen, hDexMag, _, hMktLen, hMktMag, _, hPflLen, hPflMag, _, _, _, hKR⟩ :=
      compiled_op17_claimResolved_spec (by have := hTx.stackFrameOk.1; omega) hTx.stackFrameOk.2 k2
    obtain ⟨n0, hP0', _, _, hRDex, hRMkt, hRPfl⟩ := parseStrict3_reach hP3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt; have hPflS := hInTxSlot pfl hRPfl
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl hRPfl; rw [hPflLen] at this; exact this
    have hRel := hKR (validLayout1_of_slots hInv hDexS hDexCap hMktS hMktCap hPflS hPflCap
      (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPflMag] at hDexMag; exact absurd hDexMag (by decide))
      (fun hEq => by rw [hEq, hPflMag] at hMktMag; exact absurd hMktMag (by decide)))
    by_cases hEqM : mkt = m.base
    · subst hEqM; exact hPresDone (by rw [hOpE]; decide) hRel.mktInsPres
    · exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
        hRel.memOutside x (hXLo x hx)
          (hNotM dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
          (hNotM mkt hMktS hEqM MktOff.size hMktCap x hx)
          (hNotM pfl hPflS (hMagNeM pfl MAGIC_PORTFOLIO hPflMag (by decide)) PflOff.size hPflCap x hx)
  simp only [c17, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 18: TombstoneMarket (requires `mkt.insurance == 0`, so `mkt ≠ m.base` since `0 < worldMktInsurance w m.base`!)
  by_cases c18 : (w.svm.readU8 (ix.ptr + 0) == IxOp.tombstoneMarket) = true
  · simp only [c18, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.tombstoneMarket := beq_iff_eq.mp c18
    obtain ⟨mkt, ix0, progId0, hP1, _, hMktLen, _, _, _, _, hMktIns0, _, _, hBody⟩ :=
      compiled_op18_tombstoneMarket_spec k2
    obtain ⟨n0, hP0', hRMkt⟩ := parseStrict1_reach hP1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hMktS := hInTxSlot mkt hRMkt
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have hMktNeM : mkt ≠ m.base := fun hEq => by
      subst hEq; unfold worldMktInsurance at hIPos; rw [hMktIns0] at hIPos; exact absurd hIPos (by decide)
    have hFrame := (hBody (hValidOf hMktS hMktCap)).2.2.2.2.2.2.2.2.2
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (fun hEq => hNotMSub mkt hMktS hMktNeM MktOff.size MktOff.status 1 hMktCap (by decide) x hx
        (by rw [hEq]; unfold UserSecurity.inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega))
  simp only [c18, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 19: CloseAccount (if `acc` is a market, requires `status = STATUS_TOMBSTONED`, contradicting `0 < worldMktInsurance w m.base`!)
  by_cases c19 : (w.svm.readU8 (ix.ptr + 0) == IxOp.closeAccount) = true
  · simp only [c19, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.closeAccount := beq_iff_eq.mp c19
    obtain ⟨acc, auth, destRaw, dest, ix0, progId0, sz, hP3, hResD, _, _, hSzLe, hKind, hBody⟩ :=
      compiled_op19_closeAccount_spec k2
    obtain ⟨n0, hP0', _, _, hRAcc, hRAuth, hRDestR⟩ := parse3_reach hP3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hRDest : AccInTx n0 acc w.svm dest := by rcases resolveDup_eq_or hResD with rfl | rfl; exact hRDestR; exact hRAuth
    have hAccS := hInTxSlot acc hRAcc; have hDestS := hInTxSlot dest hRDest
    have hAccCap : sz.toNat ≤ (w.slotCap acc).toNat := Nat.le_trans hSzLe (hInTxLenLe acc hRAcc)
    have hAccNeM : acc ≠ m.base := by
      rcases hKind with ⟨hMag, _, _, _, _, _⟩ | ⟨hMag, _, _, _⟩ | ⟨_, _, hTomb⟩
      · exact hMagNeM acc MAGIC_PORTFOLIO hMag (by decide)
      · exact hMagNeM acc MAGIC_INSURANCE hMag (by decide)
      · intro hEq; subst hEq; exact hNotTomb hTomb
    have hFrame := (hBody (hValidOf hAccS hAccCap) (hValidOf hDestS (Nat.zero_le _))
      (slot_disj_data_lam hInv hAccS hDestS hAccCap)).2
    have hMemM : ∀ x, UserSecurity.inSpan (AccountView.dataPtr m.base) MktOff.size x → w'.svm.mem x = w.svm.mem x := fun x hx =>
      hFrame x (hNotM acc hAccS hAccNeM sz hAccCap x hx)
        (hNotMLam acc hAccS x hx)
        (hNotMLam dest hDestS x hx)
    have hKeep19 : m ∈ w'.markets := by
      have hReg := hTx.registryOk n0 acc ix0 progId0 hP0
      dsimp only at hReg; rw [hOpE] at hReg
      have h2f : (IxOp.closeAccount == IxOp.createMarket) = false := rfl
      have h5f : (IxOp.closeAccount == IxOp.initPortfolio) = false := rfl
      have h19t : (IxOp.closeAccount == IxOp.closeAccount) = true := rfl
      simp only [h2f, h5f, h19t, Bool.false_eq_true, ↓reduceIte] at hReg
      split at hReg
      · rw [hReg.2]; exact hm
      · split at hReg
        · rw [hReg.1]; exact List.mem_filter.mpr ⟨hm, bne_iff_ne.mpr hAccNeM.symm⟩
        · rw [hReg.1]; exact hm
    have hRaw := mktInsPres_to_raw hKeep19 (mktMemEq_to_mktInsPres hMBuf hMemM)
    exact ⟨hRaw.1, fun _ => hRaw⟩
  simp only [c19, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 20: SweepSurplus
  by_cases c20 : (w.svm.readU8 (ix.ptr + 0) == IxOp.sweepSurplus) = true
  · simp only [c20, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.sweepSurplus := beq_iff_eq.mp c20
    obtain ⟨dex, _caller, _mint, vaultPda, feeVaultTok, tokProg, ix0, progId0, _sweepAmt,
      hP6, _, hDexOwn, hDexLen, hDexMag, _, _, _, _, _, hToks, hBody⟩ :=
      compiled_op20_sweepSurplus_spec hTx.splLaw k2
    obtain ⟨n0, hP0', hRDex, _, _, hRVp, hRFv, hRTok⟩ := parseStrict6_reach hP6
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hVpS := hInTxSlot vaultPda hRVp
    have hFvS := hInTxSlot feeVaultTok hRFv; have hTkS := hInTxSlot tokProg hRTok
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have ⟨hVpTok, hFvTok⟩ := hToks (hValidOf hDexS hDexCap) (hValidOf hTkS (Nat.zero_le _))
      (hValidOf hVpS (Nat.zero_le _)) (hValidOf hFvS (Nat.zero_le _))
      (hdrDisj_of_slot hInv hTkS hDexS hDexCap) (hdrDisj_of_slot hInv hVpS hDexS hDexCap) (hdrDisj_of_slot hInv hFvS hDexS hDexCap)
    have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
    have ⟨hFvCap, _⟩ := splTokAcc_cap hInv hFvS hFvTok
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ :=
      hBody (hValidOf hDexS hDexCap) (hValidOf hVpS hVpCap) (hValidOf hFvS hFvCap) (hValidOf hTkS (Nat.zero_le _))
        (hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap)
        (hDisjDataOfNe hDexS hFvS (splTokAcc_ne_perc hInv hFvTok hDexOwnP).symm hDexCap hFvCap)
        (slot_disj_key_data hInv hTkS hDexS hDexCap)
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (hXLo x hx)
        (hNotMSub dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.totalSurplus 8 hDexCap (by decide) x hx)
        (hNotMSub dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hx)
        (hNotMSub vaultPda hVpS (hSplNeM vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hx)
        (hNotMSub feeVaultTok hFvS (hSplNeM feeVaultTok hFvTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hFvCap (by decide) x hx)
  simp only [c20, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 21: ClaimReward (writes ONLY `dex.{F,V}`, `mkt.rewardAccrued` (360..368), `vaultPda`, `destTok`)
  by_cases c21 : (w.svm.readU8 (ix.ptr + 0) == IxOp.claimReward) = true
  · simp only [c21, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.claimReward := beq_iff_eq.mp c21
    obtain ⟨dex, mkt, _rewAuth, _mint, vaultPda, destTok, tokProg, ix0, progId0, _claimAmt,
      hP7, _, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, _, _, _, _, _, _, hToks, hBody⟩ :=
      compiled_op21_claimReward_spec hTx.splLaw k2
    obtain ⟨n0, hP0', hRDex, hRMkt, _, _, hRVp, hRDt, hRTok⟩ := parseStrict7_reach hP7
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hDexS := hInTxSlot dex hRDex; have hMktS := hInTxSlot mkt hRMkt
    have hVpS := hInTxSlot vaultPda hRVp; have hDtS := hInTxSlot destTok hRDt; have hTkS := hInTxSlot tokProg hRTok
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex hRDex; rw [hDexLen] at this; exact this
    have hMktCap : MktOff.size.toNat ≤ (w.slotCap mkt).toNat := by have := hInTxLenLe mkt hRMkt; rw [hMktLen] at this; exact this
    have ⟨hVpTok, hDtTok⟩ := hToks (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap)
      (hValidOf hTkS (Nat.zero_le _)) (hValidOf hVpS (Nat.zero_le _)) (hValidOf hDtS (Nat.zero_le _))
      (hdrDisj_of_slot hInv hTkS hDexS hDexCap) (hdrDisj_of_slot hInv hTkS hMktS hMktCap)
      (hdrDisj_of_slot hInv hVpS hDexS hDexCap) (hdrDisj_of_slot hInv hVpS hMktS hMktCap)
      (hdrDisj_of_slot hInv hDtS hDexS hDexCap) (hdrDisj_of_slot hInv hDtS hMktS hMktCap)
    have ⟨hVpCap, _⟩ := splTokAcc_cap hInv hVpS hVpTok
    have ⟨hDtCap, _⟩ := splTokAcc_cap hInv hDtS hDtTok
    have hDexOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr dex) = w.percProg := by rw [← hProgEq]; exact hDexOwn
    have hMktOwnP : UserSecurity.readPubkey w.svm (AccountView.ownerPtr mkt) = w.percProg := by rw [← hProgEq]; exact hMktOwn
    have hFrame := (hBody (hValidOf hDexS hDexCap) (hValidOf hMktS hMktCap) (hValidOf hVpS hVpCap) (hValidOf hDtS hDtCap)
      (hValidOf hTkS (Nat.zero_le _))
      (hDisjDataOfNe hDexS hMktS (fun hEq => by rw [hEq, hMktMag] at hDexMag; exact absurd hDexMag (by decide)) hDexCap hMktCap)
      (hDisjDataOfNe hDexS hVpS (splTokAcc_ne_perc hInv hVpTok hDexOwnP).symm hDexCap hVpCap)
      (hDisjDataOfNe hDexS hDtS (splTokAcc_ne_perc hInv hDtTok hDexOwnP).symm hDexCap hDtCap)
      (hDisjDataOfNe hMktS hVpS (splTokAcc_ne_perc hInv hVpTok hMktOwnP).symm hMktCap hVpCap)
      (hDisjDataOfNe hMktS hDtS (splTokAcc_ne_perc hInv hDtTok hMktOwnP).symm hMktCap hDtCap)
      (slot_disj_key_data hInv hTkS hDexS hDexCap) (slot_disj_key_data hInv hTkS hMktS hMktCap)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hNonRew : ∀ off sub : UInt64, off.toNat + sub.toNat ≤ 360 →
        ∀ x, UserSecurity.inSpan (AccountView.dataPtr m.base + off) sub x → w'.svm.mem x = w.svm.mem x := by
      intro off sub hfit x hx
      have h416 : MktOff.size.toNat = 416 := rfl
      have hfitM : off.toNat + sub.toNat ≤ MktOff.size.toNat := by omega
      have hInM : UserSecurity.inSpan (AccountView.dataPtr m.base) MktOff.size x :=
        inSpan_sub_offset hMD.2.2 hfitM hx
      refine hFrame x (hXLo x hInM) ?_
        (hNotMSub dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.totalRewards 8 hDexCap (by decide) x hInM)
        (hNotMSub dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size DexOff.vaultBalance 8 hDexCap (by decide) x hInM)
        (hNotMSub vaultPda hVpS (hSplNeM vaultPda hVpTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hVpCap (by decide) x hInM)
        (hNotMSub destTok hDtS (hSplNeM destTok hDtTok) SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF 8 hDtCap (by decide) x hInM)
      by_cases hEqM : mkt = m.base
      · subst hEqM
        have h360 : MktOff.rewardAccrued.toNat = 360 := rfl
        have hmOff := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr m.base) off (by omega)
        have hm360 := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr m.base) MktOff.rewardAccrued (by omega)
        intro hin; unfold UserSecurity.inSpan at hx hin; omega
      · exact hNotMSub mkt hMktS hEqM MktOff.size MktOff.rewardAccrued 8 hMktCap (by decide) x hInM
    exact hPresDone (by rw [hOpE]; decide) (mktThreeFields_to_mktInsPres hMBuf
      (hNonRew MktOff.maxFrontBps 2 (by decide))
      (hNonRew MktOff.insurance 8 (by decide))
      (hNonRew MktOff.totalInsShares 8 (by decide)))
  simp only [c21, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 22: SetPortfolioMatcher
  by_cases c22 : (w.svm.readU8 (ix.ptr + 0) == IxOp.setPortfolioMatcher) = true
  · simp only [c22, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.setPortfolioMatcher := beq_iff_eq.mp c22
    obtain ⟨n0, pfl, _owner, ix0, progId0, hP0', _, _, _, _, hPflLen, hPflMag, _, hBody⟩ :=
      compiled_op22_setPortfolioMatcher_spec k2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have hPflS := hInTxSlot pfl ⟨0, by omega, .zero⟩
    have hPflCap : PflOff.size.toNat ≤ (w.slotCap pfl).toNat := by have := hInTxLenLe pfl ⟨0, by omega, .zero⟩; rw [hPflLen] at this; exact this
    have hFrame := (hBody (hValidOf hPflS hPflCap)).2.2
    exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
      hFrame x (hNotMSub pfl hPflS (hMagNeM pfl MAGIC_PORTFOLIO hPflMag (by decide)) PflOff.size PflOff.matcherCtx 32 hPflCap (by decide) x hx)
  simp only [c22, Bool.false_eq_true, ↓reduceIte] at k2
  -- Op 23: TradeWithMatcher (`MultiMktRel.mktInsPres`!)
  by_cases c23 : (w.svm.readU8 (ix.ptr + 0) == IxOp.tradeWithMatcher) = true
  · simp only [c23, ↓reduceIte] at k2
    have hOpE : w.svm.mem (ix.ptr + 0) = IxOp.tradeWithMatcher := beq_iff_eq.mp c23
    obtain ⟨n0, k, dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, ix0, progId0, mkts,
      hP0', hN1, hN2, hN3, hN4, hN5, _hk1, _hk8, hnk, _hMLen, _, hTNeL,
      hDexOwn, hDexLen, hDexMag, hTpOwn, hTLen, hTMag, hLpOwn, hLLen, hLMag,
      _, _, _, _, hProgNe, hMcOwn, hMktReach, hMktValid, hBody23⟩ :=
      compiled_op23_tradeWithMatcher_spec_ext hTx.matcherCpiLaw hTx.stackFrameOk.1 hTx.stackFrameOk.2 k2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hInTxEq hP0'
    have r1 : CursorReachableN dex w.svm 1 takerPfl := .next .zero hN1
    have r2 : CursorReachableN dex w.svm 2 takerOwner := .next r1 hN2
    have r3 : CursorReachableN dex w.svm 3 lpPfl := .next r2 hN3
    have r4 : CursorReachableN dex w.svm 4 matcherProg := .next r3 hN4
    have r5 : CursorReachableN dex w.svm 5 matcherCtx := .next r4 hN5
    have hDexS := hInTxSlot dex ⟨0, by omega, .zero⟩
    have hTpS  := hInTxSlot takerPfl ⟨1, by omega, r1⟩
    have hLpS  := hInTxSlot lpPfl ⟨3, by omega, r3⟩
    have hMpS  := hInTxSlot matcherProg ⟨4, by omega, r4⟩
    have hMcS  := hInTxSlot matcherCtx ⟨5, by omega, r5⟩
    have hDexCap : DexOff.size.toNat ≤ (w.slotCap dex).toNat := by have := hInTxLenLe dex ⟨0, by omega, .zero⟩; rw [hDexLen] at this; exact this
    have hTpCap : PflOff.size.toNat ≤ (w.slotCap takerPfl).toNat := by have := hInTxLenLe takerPfl ⟨1, by omega, r1⟩; rw [hTLen] at this; exact this
    have hLpCap : PflOff.size.toNat ≤ (w.slotCap lpPfl).toNat := by have := hInTxLenLe lpPfl ⟨3, by omega, r3⟩; rw [hLLen] at this; exact this
    have hMcCap : (w.svm.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat ≤ (w.slotCap matcherCtx).toNat :=
      hInTxLenLe matcherCtx ⟨5, by omega, r5⟩
    have hReachFromMc : ∀ d a, d < k.toNat + 1 → CursorReachableN matcherCtx w.svm d a → AccInTx n0 dex w.svm a := by
      intro d a hd hr
      have hComb : ∀ d' a', CursorReachableN matcherCtx w.svm d' a' → CursorReachableN dex w.svm (5 + d') a' := by
        intro d' a' hr'
        induction hr' with
        | zero => exact r5
        | next _ hstep ih => exact .next ih hstep
      exact ⟨5 + d, by omega, hComb d a hr⟩
    have hMktR := hMktReach (fun d a hd hr => by
        have hS := hInTxSlot a (hReachFromMc d a hd hr)
        have hB := hInv.acctSlotValid a hS
        exact ⟨hB.1, by have := hB.2; omega⟩)
      (hValidOf hDexS hDexCap) hBufValid.1 hBufValid.2.1
    have hMktSlotCap : ∀ m0 ∈ mkts, w.isAcctSlot m0 ∧ MktOff.size.toNat ≤ (w.slotCap m0).toNat := fun m0 hm0 => by
      obtain ⟨d, hd, hrm, hmLen⟩ := hMktR m0 hm0
      have hIn := hReachFromMc (d + 1) m0 (by omega) hrm
      exact ⟨hInTxSlot m0 hIn, by have := hInTxLenLe m0 hIn; rw [hmLen] at this; exact this⟩
    have ⟨hMktMeta, _⟩ := hMktValid (hValidOf hDexS hDexCap) hBufValid.1 hBufValid.2.1
      (fun m0 hm0 => hValidOf (hMktSlotCap m0 hm0).1 (hMktSlotCap m0 hm0).2)
    have hMcNePerc : ∀ (a : AccountView), UserSecurity.readPubkey w.svm (AccountView.ownerPtr a) = w.percProg → matcherCtx ≠ a := by
      intro a ha hEq; subst hEq; rw [hMcOwn, ← hProgEq] at ha; exact hProgNe ha
    have hMpB := hInv.acctSlotValid matcherProg hMpS
    have hMpK := validAccBuf_keyPtr hMpB
    have hRel := hBody23 _ rfl (hValidOf hDexS hDexCap) (hValidOf hMcS hMcCap)
      (by have := hMpB.1; omega) (by have := hMpB.2; omega) hBufValid.1 hBufValid.2.1
      (fun m0 hm0 => hValidOf (hMktSlotCap m0 hm0).1 (hMktSlotCap m0 hm0).2)
      (fun m0 hm0 => by
        have ⟨hMS, hMC⟩ := hMktSlotCap m0 hm0
        have ⟨_, _, hMM, _⟩ := hMktMeta m0 hm0
        exact validLayout2_of_slots hInv hDexS hDexCap hMS hMC hTpS hTpCap hLpS hLpCap
          (fun hEq => by rw [hEq, hMM] at hDexMag; exact absurd hDexMag (by decide))
          (fun hEq => by rw [hEq, hTMag] at hDexMag; exact absurd hDexMag (by decide))
          (fun hEq => by rw [hEq, hLMag] at hDexMag; exact absurd hDexMag (by decide))
          (fun hEq => by rw [hEq, hTMag] at hMM; exact absurd hMM (by decide))
          (fun hEq => by rw [hEq, hLMag] at hMM; exact absurd hMM (by decide))
          (fun hEq => hTNeL (by rw [hEq])))
      (fun x hx y hy hxy => hDisjDataOfNe (hMktSlotCap x hx).1 (hMktSlotCap y hy).1 hxy (hMktSlotCap x hx).2 (hMktSlotCap y hy).2)
      (hDisjDataOfNe hMcS hDexS (hMcNePerc dex (by rw [← hProgEq]; exact hDexOwn)) hMcCap hDexCap)
      (hDisjDataOfNe hMcS hTpS (hMcNePerc takerPfl (by rw [← hProgEq]; exact hTpOwn)) hMcCap hTpCap)
      (hDisjDataOfNe hMcS hLpS (hMcNePerc lpPfl (by rw [← hProgEq]; exact hLpOwn)) hMcCap hLpCap)
      (fun m0 hm0 => by
        have ⟨hMS, hMC⟩ := hMktSlotCap m0 hm0
        have ⟨hMO, _, _, _⟩ := hMktMeta m0 hm0
        exact hDisjDataOfNe hMcS hMS (hMcNePerc m0 (by rw [← hProgEq]; exact hMO)) hMcCap hMC)
      (fun m0 hm0 => by
        have ⟨hMS, _⟩ := hMktSlotCap m0 hm0
        have ⟨hMO, hML, hMM, _⟩ := hMktMeta m0 hm0
        exact hInv.allMktRewBpsLe m0 hMS (by rw [← hProgEq]; exact hMO) hML hMM)
    have hFrame23 := hRel.2.1
    have hInsPres23 := hRel.2.2.2.2.2.2.2.2.2.2.2.2.2
    by_cases hInM : m.base ∈ mkts
    · exact hPresDone (by rw [hOpE]; decide) (hInsPres23 m.base hInM)
    · exact hUnchDone (by rw [hOpE]; decide) fun x hx =>
        hFrame23 x (hXLo x hx)
          (hNotM dex hDexS (hMagNeM dex MAGIC_DEX hDexMag (by decide)) DexOff.size hDexCap x hx)
          (hNotM takerPfl hTpS (hMagNeM takerPfl MAGIC_PORTFOLIO hTMag (by decide)) PflOff.size hTpCap x hx)
          (hNotM lpPfl hLpS (hMagNeM lpPfl MAGIC_PORTFOLIO hLMag (by decide)) PflOff.size hLpCap x hx)
          (fun m0 hm0 => hNotM m0 (hMktSlotCap m0 hm0).1 (fun hEq => hInM (hEq ▸ hm0)) MktOff.size (hMktSlotCap m0 hm0).2 x hx)
          (hNotM matcherCtx hMcS (hMcNePerc m.base hMOwn) (w.svm.readU64 (matcherCtx + ABI.accDataLenOffset)) hMcCap x hx)
  simp only [c23, Bool.false_eq_true, ↓reduceIte] at k2
  unfold SolanaM.fail at k2; cases k2

/-! ===========================================================================
    SECTION 4: LIFTING TO `WorldStep` & MULTI-TX `WorldTrace` (PRIZES 1 & 2)
    =========================================================================== -/

/-- Single `WorldStep` lifts `ins_pot_percTx_step` across ALL 4 world transition constructors
    (`percTx`, `otherProgTx`, `tick`, `oracleFeed`). -/
theorem ins_pot_worldStep {w w' : World} {m : MarketRec}
    (hInv : WorldInv w) (hm : m ∈ w.markets) (hIPos : 0 < worldMktInsurance w m.base)
    (hStep : UserSecurity.WorldStep w w') :
    MktInsStepRel m w w' ∧ (NotOp9OnMarket m.base hStep → MktInsRawStepRel m w w') := by
  have hM := hInv.mktsWellFormed m hm
  have hMSlot := hM.1; have hMCap := hM.2.1; have hMOwn := hM.2.2.2.2.2.1
  have hMBuf : ValidAccBuf m.base MktOff.size :=
    ⟨(hInv.acctSlotValid m.base hMSlot).1, by have := (hInv.acctSlotValid m.base hMSlot).2; omega⟩
  cases hStep with
  | percTx signers input hTx =>
      have ⟨hStep, hRaw⟩ := ins_pot_percTx_step hInv hm hIPos hTx
      exact ⟨hStep, fun hNo9 => hRaw (hNo9 signers input hTx)⟩
  | otherProgTx _ _ hExt =>
      have hMem := ((hExt.percOwnedUnch m.base hMSlot).1 hMOwn).2.2.2
      have hPres := mktMemEq_to_mktInsPres hMBuf fun x hx =>
        hMem x (by unfold UserSecurity.inSpan at hx ⊢; omega)
      have hRaw := mktInsPres_to_raw (by rw [hExt.sameTopology.2.2.2.2.2.2.2.1]; exact hm) hPres
      exact ⟨hRaw.1, fun _ => hRaw⟩
  | tick newSlot _ =>
      have hPres : MktInsPres (AccountView.dataPtr m.base) w.svm { w.svm with slot := newSlot } :=
        MktInsPres.refl _ _
      have hRaw := mktInsPres_to_raw hm hPres
      exact ⟨hRaw.1, fun _ => hRaw⟩
  | oracleFeed _ hExt =>
      have hMem := ((hExt.percOwnedUnch m.base hMSlot).1 hMOwn).2.2.2
      have hPres := mktMemEq_to_mktInsPres hMBuf fun x hx =>
        hMem x (by unfold UserSecurity.inSpan at hx ⊢; omega)
      have hRaw := mktInsPres_to_raw (by rw [hExt.sameTopology.2.2.2.2.2.2.2.1]; exact hm) hPres
      exact ⟨hRaw.1, fun _ => hRaw⟩

/-- Multi-tx trace predicate: every intermediate state along `WorldTrace w₀ wₙ` retains positive
    total insurance shares (`0 < totalInsShares`) on market `mBase` (guaranteed whenever ANY honest
    LP holds `> 0` shares on `mBase`!). -/
inductive PosSharesTrace (mBase : Ptr) : World → World → Prop where
  | refl (w : World) (hPos : 0 < worldMktTotalInsShares w mBase) : PosSharesTrace mBase w w
  | step {w₁ w₂ w₃ : World}
      (hPos₁ : 0 < worldMktTotalInsShares w₁ mBase)
      (hStep : UserSecurity.WorldStep w₁ w₂)
      (hRest : PosSharesTrace mBase w₂ w₃) :
      PosSharesTrace mBase w₁ w₃

/-- Multi-tx trace predicate: no `Op 9 (WithdrawInsurance)` targets market `mBase` along the trace. -/
inductive NoOp9Trace (mBase : Ptr) : World → World → Prop where
  | refl (w : World) : NoOp9Trace mBase w w
  | step {w₁ w₂ w₃ : World}
      (hStep : UserSecurity.WorldStep w₁ w₂)
      (hNo9  : NotOp9OnMarket mBase hStep)
      (hRest : NoOp9Trace mBase w₂ w₃) :
      NoOp9Trace mBase w₁ w₃

/-- **MASTER PRIZES 1 & 2 TRACE THEOREM (`ins_pot_trace_monotone`)**:
    For ANY market `m ∈ w₀.markets` with birth-immutable `maxFrontBps = 0`, positive initial
    insurance `0 < worldMktInsurance w₀ m.base`, and positive LP shares retained along ANY finite
    multi-tx trace `PosSharesTrace m.base w₀ wₙ` (ALL 24 compiled opcodes of `Program.dispatch`,
    including arbitrary moving prices, funding, ADL, liquidations, matcher trades, other-LP
    deposits & withdrawals, external programs, donations, and slot jumps!):
      1. `m ∈ wₙ.markets` (never closed / tombstoned),
      2. `worldMktMaxFrontBps wₙ m.base = 0` (birth-immutable),
      3. `0 < worldMktInsurance wₙ m.base ∧ 0 < worldMktTotalInsShares wₙ m.base`,
      4. **Per-share insurance NAV is non-decreasing**:
         `worldMktInsurance w₀ m.base * worldMktTotalInsShares wₙ m.base ≤
          worldMktInsurance wₙ m.base * worldMktTotalInsShares w₀ m.base`,
      5. **Exact on-chain LP redemption claim `⌊sh * I / S⌋` is non-decreasing** for EVERY `sh`! -/
theorem ins_pot_trace_monotone {w₀ wₙ : World} {m : MarketRec}
    (hInv₀  : WorldInv w₀)
    (hm₀    : m ∈ w₀.markets)
    (hMfb₀  : worldMktMaxFrontBps w₀ m.base = 0)
    (hIPos₀ : 0 < worldMktInsurance w₀ m.base)
    (hTr    : PosSharesTrace m.base w₀ wₙ) :
    m ∈ wₙ.markets ∧
    worldMktMaxFrontBps wₙ m.base = 0 ∧
    0 < worldMktInsurance wₙ m.base ∧
    0 < worldMktTotalInsShares wₙ m.base ∧
    worldMktInsurance w₀ m.base * worldMktTotalInsShares wₙ m.base ≤
      worldMktInsurance wₙ m.base * worldMktTotalInsShares w₀ m.base ∧
    (∀ sh : Nat,
      (sh * worldMktInsurance w₀ m.base) / worldMktTotalInsShares w₀ m.base ≤
      (sh * worldMktInsurance wₙ m.base) / worldMktTotalInsShares wₙ m.base) := by
  induction hTr with
  | refl w hPos =>
      exact ⟨hm₀, hMfb₀, hIPos₀, hPos, Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | @step w₁ w₂ w₃ hPos₁ hStep hRest ih =>
      have hInv₂ : WorldInv w₂ := T1.worldStep_preserves_Inv hInv₀ hStep
      have ⟨⟨hm₂, hMfb₂Eq, hNav₁₂⟩, _⟩ := ins_pot_worldStep hInv₀ hm₀ hIPos₀ hStep
      have hMfb₂ : worldMktMaxFrontBps w₂ m.base = 0 := hMfb₂Eq.trans hMfb₀
      have hPos₂ : 0 < worldMktTotalInsShares w₂ m.base := by
        cases hRest with
        | refl _ hp => exact hp
        | step hp _ _ => exact hp
      have hNavStep := hNav₁₂ hMfb₀ hPos₁
      have hIPos₂ : 0 < worldMktInsurance w₂ m.base := nav_ratio_pos_ins hIPos₀ hPos₂ hNavStep
      have ⟨hmₙ, hMfbₙ, hIPosₙ, hSPosₙ, hNav₂ₙ, _⟩ := ih hInv₂ hm₂ hMfb₂ hIPos₂
      have hNav₀ₙ := nav_ratio_trans hNavStep hNav₂ₙ hPos₂
      exact ⟨hmₙ, hMfbₙ, hIPosₙ, hSPosₙ, hNav₀ₙ,
        fun sh => nav_ratio_redemption_monotone sh hPos₁ hSPosₙ hNav₀ₙ⟩

/-- **PRIZES 1 & 2 RAW INSURANCE POT MONOTONICITY (`ins_pot_raw_trace_monotone`)**:
    Across ANY finite multi-tx `NoOp9Trace m.base w₀ wₙ` where no `Op 9` withdraws from `m`,
    raw `worldMktInsurance` AND `worldMktTotalInsShares` are BOTH strictly non-decreasing! -/
theorem ins_pot_raw_trace_monotone {w₀ wₙ : World} {m : MarketRec}
    (hInv₀  : WorldInv w₀)
    (hm₀    : m ∈ w₀.markets)
    (hMfb₀  : worldMktMaxFrontBps w₀ m.base = 0)
    (hIPos₀ : 0 < worldMktInsurance w₀ m.base)
    (hSPos₀ : 0 < worldMktTotalInsShares w₀ m.base)
    (hTr    : NoOp9Trace m.base w₀ wₙ) :
    m ∈ wₙ.markets ∧
    worldMktMaxFrontBps wₙ m.base = 0 ∧
    worldMktTotalInsShares w₀ m.base ≤ worldMktTotalInsShares wₙ m.base ∧
    worldMktInsurance w₀ m.base ≤ worldMktInsurance wₙ m.base := by
  induction hTr with
  | refl w =>
      exact ⟨hm₀, hMfb₀, Nat.le_refl _, Nat.le_refl _⟩
  | step hStep hNo9 hRest ih =>
      have hInv₂ : WorldInv _ := T1.worldStep_preserves_Inv hInv₀ hStep
      have ⟨_, hRawFn⟩ := ins_pot_worldStep hInv₀ hm₀ hIPos₀ hStep
      have ⟨⟨hm₂, hMfb₂Eq, _⟩, hRawStep⟩ := hRawFn hNo9
      have hMfb₂ : worldMktMaxFrontBps _ m.base = 0 := hMfb₂Eq.trans hMfb₀
      have ⟨hSh₁₂, hI₁₂⟩ := hRawStep hMfb₀ hSPos₀
      have ⟨hmₙ, hMfbₙ, hSh₂ₙ, hI₂ₙ⟩ :=
        ih hInv₂ hm₂ hMfb₂ (Nat.lt_of_lt_of_le hIPos₀ hI₁₂) (Nat.lt_of_lt_of_le hSPos₀ hSh₁₂)
      exact ⟨hmₙ, hMfbₙ, Nat.le_trans hSh₁₂ hSh₂ₙ, Nat.le_trans hI₁₂ hI₂ₙ⟩

/-! ===========================================================================
    SECTION 5: GENERAL `maxFrontBps > 0` FRONTING BOUND LINKED TO `DeploymentFacts`
    =========================================================================== -/

/-- **GENERAL `maxFrontBps > 0` T4 BOUND LINKED TO `DeploymentFacts` (`deployed_fronting_cap_bound`)**:
    Directly on compiled `Percolator.Program.realizeWinnerPnl`, linked to `df.maxFrontBpsBound`
    via `df.maxFrontBps_le`:
    Whenever a deployed market has `maxFrontBps ≤ df.maxFrontBpsBound`:
      1. If `df.maxFrontBpsBound = 0`, `insurance` NEVER decreases (`ins' = ins`),
      2. For general `df.maxFrontBpsBound ≥ 0`, whenever fronting occurs (`ins' < ins`),
         total insurance NAV `ins + insFronted` is conserved AND cumulative fronting obeys
         `insFronted' ≤ ⌊(ins + insFronted) * df.maxFrontBpsBound / BPS_DEN⌋`! -/
theorem deployed_fronting_cap_bound
    (df : DeploymentFacts)
    {d m f want curSlot : UInt64} {forceH : Bool} {s s' : SvmState} {paid : UInt64}
    (hL : T4.FrontingLayout d m f)
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMfbLe : (s.readU16 (m + MktOff.maxFrontBps)).toNat ≤ df.maxFrontBpsBound.toNat)
    (hok : Program.realizeWinnerPnl d m f want curSlot forceH s = .ok paid s') :
    let ins0 := (s.readU64 (m + MktOff.insurance)).toNat
    let ins1 := (s'.readU64 (m + MktOff.insurance)).toNat
    let fr0  := (s.readU64 (m + MktOff.insFronted)).toNat
    let fr1  := (s'.readU64 (m + MktOff.insFronted)).toNat
    (df.maxFrontBpsBound = 0 → ins1 = ins0) ∧
    (ins1 < ins0 →
      ins1 + fr1 = ins0 + fr0 ∧
      fr1 ≤ ((ins0 + fr0) * df.maxFrontBpsBound.toNat) / BPS_DEN.toNat) := by
  have hT4 := T4.fronting_bounded hL hSpLo hSpHi hok
  refine ⟨fun hB0 => ?_, fun hLt => ?_⟩
  · have hMfb0 : s.readU16 (m + MktOff.maxFrontBps) = 0 := by
      have : (s.readU16 (m + MktOff.maxFrontBps)).toNat = 0 := by
        rw [hB0] at hMfbLe; exact Nat.eq_zero_of_le_zero hMfbLe
      cases h : s.readU16 (m + MktOff.maxFrontBps) with
      | ofBitVec bv => congr 1; exact BitVec.eq_of_toNat_eq (by simpa [h] using this)
    exact (T4.zero_maxFrontBps_insurance_monotone hL hSpLo hSpHi hMfb0 hok).1
  · have hFr := hT4.2.2 hLt
    have hCap := hFr.2.2.2.2.2.2
    refine ⟨hT4.2.1, Nat.le_trans hCap ?_⟩
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ hMfbLe)

end Percolator.Verify.T4Ins
