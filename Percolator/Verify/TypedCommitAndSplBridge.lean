/-
  Percolator.Verify.TypedCommitAndSplBridge
  Shared chain / commit / SPL / stack bridge for the typed handler proofs (`TradeWire*`, `VaultWire`, …),
  built once on top of `LeanSVM.Verify.{CommitLift, TypedProgram, ChainExt, TypedStruct, SplTokenSpecs}` and
  `Percolator.Verify.{TypedChainComposition, TypedKernelSpecs, TypedKernelInvMkt}`.

  1. Stack room of `serializeTxWithCpi` (`stackSp = STACK_MEM_HI`) and the stack side-conditions of
     `TypedKernelInvMkt.settleAndRefreshLeg_preserves_inv`:
       * `hSF`  (`settleFirewallLoss` keeps `stackSp`): proved **unconditionally**, in the exact binder shape.
       * `hRW`  (`realizeWinnerPnl`: `StackStep sa sb 8`): proved only **under `StackRoom sa 8`**
         (`realizeWinnerPnl_stackStep`).  The universal binder of `settleAndRefreshLeg_preserves_inv`
         (`∀ pp' sa sb x, realizeWinnerPnl … = .ok x sb → StackStep sa sb 8`) is *not* dischargeable:
         `stackAlloc` wraps (`rawStackAlloc` never fails), so from `sa.stackSp < 8` the `mulDiv64` slow path
         ends with a larger `stackSp`.  Upstream fix (all use sites already have `StackRoom` in scope): change the
         binder to `∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8`
         in `TypedKernelSpecs.{tailK_spec, finK_spec, settleAndRefreshLeg_core, settleAndRefreshLeg_spec}` and
         `TypedKernelInvMkt.settleAndRefreshLeg_preserves_inv`, applying it at `StackStep.room_after hSp hst`.
  2. Typed `SvmState` ↔ `commitTx` readback (`Dex`, `Market`, portfolio header + legs) and the
     `PflMmExact` bridge from the `SvmState` guarded active-leg locked-MM sum.
  3. Generic PDA-signed vault SPL transfer under `CpiPolicyAgave`: debit branch, and the
     `seed ≠ w.dexKey` credit-or-untouched branch via `TypedWorld.vaultPdaTargetSeedUnique`.
-/
import LeanSVM
import Percolator.Layout
import Percolator.Core.Kernels
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedChainComposition

namespace Percolator.Verify.TypedCommitAndSplBridge

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels

/-! ### 1. Stack room of a freshly serialized transaction -/

theorem serializeTxWithCpi_stackSp (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) :
    (serializeTxWithCpi c metas signers ix pid hCpi).stackSp = STACK_MEM_HI := rfl

theorem serializeTxWithCpi_stackRoom (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) {k : Nat} (hk : k ≤ 2048) :
    StackRoom (serializeTxWithCpi c metas signers ix pid hCpi) k := by
  refine ⟨?_, Nat.le_refl _⟩
  show k ≤ STACK_MEM_HI.toNat
  have : STACK_MEM_HI.toNat = 0x300000000 := rfl
  omega

/-! ### 2. `hSF`: `settleFirewallLoss` never moves the stack pointer -/

/-- The monadic action never changes `stackSp` on success. -/
@[irreducible] def SpEq {α : Type} (m : SolanaM α) : Prop := ∀ s a s', m s = .ok a s' → s'.stackSp = s.stackSp

theorem SpEq.pure' {α : Type} (a : α) : SpEq (pure a : SolanaM α) := by
  unfold SpEq; intro s b s' h; obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h; rfl

theorem SpEq.bind' {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : SpEq m) (hf : ∀ a, SpEq (f a)) :
    SpEq (m >>= f) := by
  unfold SpEq at *
  intro s b s' h
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  exact (hf a _ _ _ h2).trans (hm _ _ _ h1)

theorem SpEq.ite' {α : Type} {c : Prop} [Decidable c] {m n : SolanaM α} (hm : SpEq m) (hn : SpEq n) :
    SpEq (if c then m else n) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

theorem SpEq.load64 (b o : UInt64) : SpEq (loadU64 b o) := by
  unfold SpEq; intro s a s' h; obtain ⟨-, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h; rfl

theorem SpEq.store64 (b o v : UInt64) : SpEq (storeU64 b o v) := by
  unfold SpEq; intro s a s' h; obtain rfl := (storeU64_ok_iff _ _ _ _ _ _).mp h
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]

theorem SpEq.add64 (b o d e : UInt64) : SpEq (addU64AtErr b o d e) := by
  unfold SpEq; intro s a s' h; obtain ⟨-, -, -, rfl⟩ := (addU64AtErr_ok_iff _ _ _ _ _ _ _).mp h
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]

theorem SpEq.sub64 (b o d e : UInt64) : SpEq (subU64At b o d e) := by
  unfold SpEq; intro s a s' h; obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff _ _ _ _ _ _ _).mp h
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]

theorem SpEq.fail' {α : Type} (e : UInt64) : SpEq (SolanaM.fail e : SolanaM α) := by
  unfold SpEq; intro s a s' h; simp [SolanaM.fail] at h

theorem SpEq.load8 (b o : UInt64) : SpEq (loadU8 b o) := by
  unfold SpEq; intro s a s' h; obtain ⟨-, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h; rfl

theorem SpEq.load16 (b o : UInt64) : SpEq (loadU16 b o) := by
  unfold SpEq; intro s a s' h; obtain ⟨-, rfl⟩ := (loadU16_ok_iff _ _ _ _ _).mp h; rfl

theorem SpEq.checkedAdd64 (a b : UInt64) : SpEq (checkedAdd64 a b) := by
  unfold SpEq; intro s r s' h
  obtain ⟨-, -, -, rfl⟩ := (checkedAdd64_ok_iff _ _ _ _ _).mp h
  rfl

theorem settleFirewallLoss_sp (d m p lp : Ptr) (pp ls : UInt64) (ab : Bool) {sa sb : SvmState}
    {x : UInt64 × UInt64}
    (h : settleFirewallLoss d m p lp pp ls ab sa = .ok x sb) : sb.stackSp = sa.stackSp := by
  have key : SpEq (settleFirewallLoss d m p lp pp ls ab) := by
    unfold settleFirewallLoss writeOffShortfall creditMarketFromLoser
    simp only [Market.get_insFronted, Market.sub_insFronted, Market.add_insurance, Dex.add_totalInsurance,
      Market.get_cumRepaid, Market.set_cumRepaid, Market.add_realizedPool, Dex.add_totalResidual,
      Market.sub_totalPosPnl, PortfolioHeader.get_capital, PortfolioHeader.set_capital, Leg.get_lockedMm,
      Leg.set_lockedMm, PortfolioHeader.sub_totalLockedMm, Market.get_buffer, Market.sub_buffer,
      Dex.sub_totalBuffer, Market.get_cumBadDebtPaid, Market.set_cumBadDebtPaid, Dex.sub_totalCapital]
    repeat first
      | exact SpEq.pure' _ | exact SpEq.load64 _ _ | exact SpEq.store64 _ _ _
      | exact SpEq.add64 _ _ _ _ | exact SpEq.sub64 _ _ _ _ | exact SpEq.fail' _
      | refine SpEq.bind' ?_ ?_ | refine SpEq.ite' ?_ ?_ | intro _
  unfold SpEq at key; exact key _ _ _ h

/-- **`hSF` discharge** in the exact binder shape of `settleAndRefreshLeg_preserves_inv`. -/
theorem settleAndRefreshLeg_hSF_discharge (d m p : Ptr) (slotIdx : UInt64) (ab : Bool) :
    ∀ pp ls sa sb x, settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb →
      sb.stackSp = sa.stackSp :=
  fun _ _ _ _ _ h => settleFirewallLoss_sp _ _ _ _ _ _ _ h

/-! ### 3. `hRW`: `realizeWinnerPnl` moves the stack pointer by at most one `mulDiv64` frame -/

/-- On success from a state with `k` bytes of room, the stack pointer drops by at most `k`. -/
@[irreducible] def StepOf {α : Type} (k : Nat) (m : SolanaM α) : Prop :=
  ∀ s a s', StackRoom s k → m s = .ok a s' → StackStep s s' k

theorem SpEq.toStep {α : Type} {k : Nat} {m : SolanaM α} (hm : SpEq m) : StepOf k m := by
  unfold StepOf; unfold SpEq at hm
  intro s a s' _ h
  have := hm _ _ _ h
  unfold StackStep; rw [this]; omega

theorem StepOf.bindA {α β : Type} {k : Nat} {m : SolanaM α} {f : α → SolanaM β} (hm : SpEq m)
    (hf : ∀ a, StepOf k (f a)) : StepOf k (m >>= f) := by
  unfold StepOf at *; unfold SpEq at hm
  intro s b s' hr h
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have e := hm _ _ _ h1
  have hr1 : StackRoom s1 k := by unfold StackRoom at *; rw [e]; exact hr
  have := hf a s1 b s' hr1 h2
  unfold StackStep at *; rw [e] at this; exact this

theorem StepOf.bindB {α β : Type} {k : Nat} {m : SolanaM α} {f : α → SolanaM β} (hm : StepOf k m)
    (hf : ∀ a, SpEq (f a)) : StepOf k (m >>= f) := by
  unfold StepOf at hm; unfold SpEq at hf; unfold StepOf
  intro s b s' hr h
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have e := hf a _ _ _ h2
  have := hm s a s1 hr h1
  unfold StackStep at *; rw [e]; exact this

theorem StepOf.ite' {α : Type} {k : Nat} {c : Prop} [Decidable c] {m n : SolanaM α}
    (hm : StepOf k m) (hn : StepOf k n) : StepOf k (if c then m else n) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

theorem StepOf.mulDiv64 (a b d : UInt64) : StepOf 8 (Math.mulDiv64 a b d) := by
  unfold StepOf
  intro s q s' hr h
  exact (mulDiv64_full_spec a b d q s s' hr h).2.2.2.2.1

/-- One peeling round of the `SpEq` solver over all open goals (flat: no macro recursion). -/
macro "sp_step" : tactic => `(tactic| all_goals try first
    | intro _
    | with_reducible exact SpEq.pure' _ | with_reducible exact SpEq.load64 _ _
    | with_reducible exact SpEq.store64 _ _ _ | with_reducible exact SpEq.add64 _ _ _ _
    | with_reducible exact SpEq.sub64 _ _ _ _ | with_reducible exact SpEq.checkedAdd64 _ _
    | with_reducible refine SpEq.bind' ?_ ?_ | with_reducible refine SpEq.ite' ?_ ?_)

theorem realizeFrontedPnl_sp (d m p : Ptr) (a b c e : UInt64) : SpEq (realizeFrontedPnl d m p a b c e) := by
  unfold realizeFrontedPnl
  simp only [Market.get_cumFronted, Market.set_cumFronted, Market.sub_realizedPool, Dex.sub_totalResidual,
    PortfolioHeader.add_capital, Dex.add_totalCapital, Market.sub_totalPosPnl, Market.sub_insurance,
    Dex.sub_totalInsurance, Market.add_insFronted]
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step
  sp_step

theorem realizeWinnerPnl_stackStep (d m p : Ptr) (pp : UInt64) {sa sb : SvmState} {x : UInt64}
    (hr : StackRoom sa 8) (h : realizeWinnerPnl d m p pp sa = .ok x sb) : StackStep sa sb 8 := by
  have key : StepOf 8 (realizeWinnerPnl d m p pp) := by
    unfold realizeWinnerPnl
    simp only [Market.get_realizedPool, Market.get_totalPosPnl, Market.get_status, Market.sub_realizedPool,
      Dex.sub_totalResidual, PortfolioHeader.add_capital, Dex.add_totalCapital, Market.sub_totalPosPnl,
      Market.get_maxFrontBps, Market.get_insurance, Market.get_insFronted]
    refine StepOf.ite' (SpEq.toStep (SpEq.pure' _)) ?_
    refine StepOf.bindA (SpEq.load64 _ _) fun _ => ?_
    refine StepOf.bindA (SpEq.load64 _ _) fun _ => ?_
    refine StepOf.bindA (SpEq.load8 _ _) fun _ => ?_
    refine StepOf.ite' (SpEq.toStep (SpEq.pure' _)) ?_
    refine StepOf.ite' (SpEq.toStep ?_) ?_
    · repeat first
        | exact SpEq.pure' _ | exact SpEq.sub64 _ _ _ _ | exact SpEq.add64 _ _ _ _
        | refine SpEq.bind' ?_ ?_ | intro _
    refine StepOf.bindA (SpEq.load16 _ _) fun _ => ?_
    refine StepOf.ite' ?_ (SpEq.toStep (SpEq.pure' _))
    refine StepOf.bindA (SpEq.load64 _ _) fun _ => ?_
    refine StepOf.bindA (SpEq.load64 _ _) fun _ => ?_
    refine StepOf.bindA (SpEq.checkedAdd64 _ _) fun _ => ?_
    refine StepOf.ite' (SpEq.toStep ?_) ?_
    · exact SpEq.bind' (SpEq.pure' _) fun _ => realizeFrontedPnl_sp _ _ _ _ _ _ _
    · exact StepOf.bindB (StepOf.mulDiv64 _ _ _) fun _ => realizeFrontedPnl_sp _ _ _ _ _ _ _
  unfold StepOf at key; exact key _ _ _ hr h

/-- **`hSF` / `hRW` discharge** for `settleAndRefreshLeg_preserves_inv`: `hSF` in its exact (universal) binder
    shape, and `hRW` in its `StackRoom`-guarded form (see the module header for why the unguarded binder cannot
    be discharged and for the one-line upstream fix). -/
theorem settleAndRefreshLeg_hSF_hRW_discharge (d m p : Ptr) (slotIdx : UInt64) (ab : Bool) :
    (∀ pp ls sa sb x, settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb →
      sb.stackSp = sa.stackSp) ∧
    (∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8) :=
  ⟨settleAndRefreshLeg_hSF_discharge d m p slotIdx ab,
   fun pp' _ _ _ hr h => realizeWinnerPnl_stackStep d m p pp' hr h⟩

/-- `hSF`/`hRW` side-conditions hold at the entry state of any `serializeTxWithCpi` transaction
    (whose `StackRoom` is `serializeTxWithCpi_stackRoom`). -/
theorem settleAndRefreshLeg_stackRoom_entry (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) :
    StackRoom (serializeTxWithCpi c metas signers ix pid hCpi) (40 + 8 + 8) :=
  serializeTxWithCpi_stackRoom c metas signers ix pid hCpi (by omega)

/-! ### 4. Typed `SvmState` ↔ `commitTx` readback bridge -/

section Readback

open Percolator.Verify.TypedChainComposition (dexOf mktOf pflOf legOf PflMmExact)

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
  {k : Nat} (b : TxSlotBundle c metas signers ix progId k) {s0 sPost : SvmState}
  (hs0 : s0.mem = b.sPre.mem) {dirty : List Nat}
  (hFrame : MemStackOr s0 sPost (b.inDirtyDataSlots dirty))
  {i : Fin k} (hnd : b.nonDup i = true) {old : ChainAcct} (hOld : c.accts (b.key i) = some old)
  (hWrt : metaIsWritable metas (b.key i) = true)

/-- A transaction started by `serializeTxWithCpi` has the same memory as `serializeTx` (`hs0` instance). -/
theorem serializeTxWithCpi_mem_bundle (hCpi : VerifyCpiHandler) :
    (serializeTxWithCpi c metas signers ix progId hCpi).mem = b.sPre.mem := rfl

include hs0 hFrame hnd hOld hWrt

/-- **`Dex` readback**: the committed writable `Dex` account decodes to `Dex.read sPost (dataPtr j)`. -/
theorem dexOf_commitTx_writable (hSz : Dex.size.toNat ≤ old.data.size) :
    ∃ a', (commitTx c metas signers sPost).accts (b.key i) = some a' ∧
      (commitTx c metas signers sPost).acctOrEmpty (b.key i) = a' ∧
      a'.owner = old.owner ∧ a'.data.size = old.data.size ∧
      dexOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) = Dex.read sPost (b.dataPtr i.val) := by
  obtain ⟨a', hC, hO, hS, -, hR⟩ := Dex.readBytes_commitTx b hs0 hFrame hnd hOld hSz hWrt
  have hE : (commitTx c metas signers sPost).acctOrEmpty (b.key i) = a' := by
    unfold Chain.acctOrEmpty; rw [hC]
  exact ⟨a', hC, hE, hO, hS, by rw [hE]; exact hR⟩

/-- **`Market` readback**: the committed writable `Market` account decodes to `Market.read sPost (dataPtr j)`. -/
theorem mktOf_commitTx_writable (hSz : Market.size.toNat ≤ old.data.size) :
    ∃ a', (commitTx c metas signers sPost).accts (b.key i) = some a' ∧
      (commitTx c metas signers sPost).acctOrEmpty (b.key i) = a' ∧
      a'.owner = old.owner ∧ a'.data.size = old.data.size ∧
      mktOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) = Market.read sPost (b.dataPtr i.val) := by
  obtain ⟨a', hC, hO, hS, -, hR⟩ := Market.readBytes_commitTx b hs0 hFrame hnd hOld hSz hWrt
  have hE : (commitTx c metas signers sPost).acctOrEmpty (b.key i) = a' := by
    unfold Chain.acctOrEmpty; rw [hC]
  exact ⟨a', hC, hE, hO, hS, by rw [hE]; exact hR⟩

/-- **Portfolio readback** (header + every leg slot `j < 8`) from one `commitTx_writable_slot_read`-based
    bundle step: `pflOf = PortfolioHeader.read` and `legOf j = Leg.read sPost (legPtrAt dataPtr j)`. -/
theorem pflLegs_commitTx_writable (hSz : portfolioLayout.totalSize.toNat ≤ old.data.size) :
    ∃ a', (commitTx c metas signers sPost).accts (b.key i) = some a' ∧
      (commitTx c metas signers sPost).acctOrEmpty (b.key i) = a' ∧
      a'.owner = old.owner ∧ a'.data.size = old.data.size ∧
      pflOf a' = PortfolioHeader.read sPost (b.dataPtr i.val) ∧
      ∀ j : Nat, j < 8 → legOf a' j = Leg.read sPost (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j)) := by
  obtain ⟨a', hC, hO, hS, -, hH, hL, -⟩ := portfolioLayout.readBytes_commitTx b hs0 hFrame hnd hOld hSz hWrt
  have hE : (commitTx c metas signers sPost).acctOrEmpty (b.key i) = a' := by
    unfold Chain.acctOrEmpty; rw [hC]
  refine ⟨a', hC, hE, hO, hS, hH, fun j hj => ?_⟩
  have := hL j (by show j < MAX_LEGS.toNat; unfold MAX_LEGS; simpa using hj)
  exact this

/-- `pflOf` half of `pflLegs_commitTx_writable`. -/
theorem pflOf_commitTx_writable (hSz : portfolioLayout.totalSize.toNat ≤ old.data.size) :
    pflOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) = PortfolioHeader.read sPost (b.dataPtr i.val) := by
  obtain ⟨a', -, hE, -, -, hH, -⟩ := pflLegs_commitTx_writable b hs0 hFrame hnd hOld hWrt hSz
  rw [hE]; exact hH

/-- `legOf` half of `pflLegs_commitTx_writable`, for every leg slot `j < 8`. -/
theorem legOf_commitTx_writable (hSz : portfolioLayout.totalSize.toNat ≤ old.data.size) {j : Nat} (hj : j < 8) :
    legOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) j =
      Leg.read sPost (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j)) := by
  obtain ⟨a', -, hE, -, -, -, hL⟩ := pflLegs_commitTx_writable b hs0 hFrame hnd hOld hWrt hSz
  rw [hE]; exact hL j hj

omit hs0 hFrame hnd hOld hWrt

/-- The `SvmState` guarded active-leg locked-MM sum used by the typed chain layer. -/
def svmActiveLegSum (s : SvmState) (p : Ptr) : Nat :=
  ((List.range 8).map fun j =>
    if (Leg.read s (legPtrAt p (UInt64.ofNat j))).active = 0 then 0
    else (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat).sum

/-- **`PflMmExact` bridge**: if the committed portfolio decodes to the `SvmState` header and legs at `p`, and the
    `SvmState` header's `totalLockedMm` equals the active-leg `lockedMm` sum, then `PflMmExact` holds on the
    committed `ChainAcct`. -/
theorem pflMmExact_of_svmActiveLegSum {a : ChainAcct} {s : SvmState} {p : Ptr}
    (hH : pflOf a = PortfolioHeader.read s p)
    (hL : ∀ j : Nat, j < 8 → legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j)))
    (hSum : (PortfolioHeader.read s p).totalLockedMm.toNat = svmActiveLegSum s p) :
    PflMmExact a := by
  unfold PflMmExact Percolator.Verify.TypedChainComposition.legSum
  rw [hH, hSum]; unfold svmActiveLegSum
  have hM : MAX_LEGS.toNat = 8 := by unfold MAX_LEGS; rfl
  rw [hM]
  exact congrArg List.sum (List.map_congr_left fun j hj => by rw [hL j (List.mem_range.mp hj)])

/-- Transfer of the kernel-side unguarded `Σ lockedMm` (`Specs.sumLockedMm`) to the guarded active-leg sum,
    whenever inactive legs carry `lockedMm = 0`. -/
theorem svmActiveLegSum_eq_sumLockedMm (s : SvmState) (p : Ptr)
    (hZ : ∀ j : Nat, j < 8 → (Leg.read s (legPtrAt p (UInt64.ofNat j))).active = 0 →
      (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm = 0) :
    svmActiveLegSum s p = Percolator.Core.Kernels.Specs.sumLockedMm s p := by
  unfold svmActiveLegSum Percolator.Core.Kernels.Specs.sumLockedMm Percolator.Core.Kernels.Specs.legSum
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  by_cases ha : (Leg.read s (legPtrAt p (UInt64.ofNat j))).active = 0
  · simp only [ha, ↓reduceIte, hZ j (List.mem_range.mp hj) ha]; rfl
  · simp only [ha, ↓reduceIte]

/-- One-shot `commitTx` form of `pflMmExact_of_svmActiveLegSum`. -/
theorem pflMmExact_of_commitTx_svmActiveLegSum
    (hs0 : s0.mem = b.sPre.mem) (hFrame : MemStackOr s0 sPost (b.inDirtyDataSlots dirty))
    (hnd : b.nonDup i = true) (hOld : c.accts (b.key i) = some old)
    (hWrt : metaIsWritable metas (b.key i) = true) (hSz : portfolioLayout.totalSize.toNat ≤ old.data.size)
    (hSum : (PortfolioHeader.read sPost (b.dataPtr i.val)).totalLockedMm.toNat =
      svmActiveLegSum sPost (b.dataPtr i.val)) :
    PflMmExact ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) :=
  pflMmExact_of_svmActiveLegSum (pflOf_commitTx_writable b hs0 hFrame hnd hOld hWrt hSz)
    (fun _ hj => legOf_commitTx_writable b hs0 hFrame hnd hOld hWrt hSz hj) hSum

end Readback

/-! ### 5. Generic PDA-signed vault SPL transfer under `CpiPolicyAgave` -/

section Spl

open LeanSVM.Verify.SplTokenSpecs
open Percolator.Verify.TypedChainComposition (TypedWorld)

/-- The mid-transaction state `sMid` still agrees with the serialized input on the `owner/dataLen/data` window
    `[+40, +88 + size)` of every non-duplicate slot of account `k` (it only wrote elsewhere). -/
def MidAgrees (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sMid : SvmState) (k : Pubkey) (a : ChainAcct) : Prop :=
  ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
    ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
    ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) (48 + a.data.size) x →
      sMid.mem x = (serializeTx c metas signers ix progId).mem x

variable (w : TypedWorld)

/-- **Seed uniqueness**: if the PDA signer of a `TAG_DEX_VAULT`-signed transfer is `w.vaultKey`, the CPI seeds are
    exactly `(w.dexKey, w.vaultBump)` (via `vaultPdaTargetSeedUnique`). -/
theorem vault_signed_transfer_seed_eq
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (hOnCurve : UserSignersOnCurve w.isOffCurve signers)
    {sMid sPost : SvmState} (S : SplTransferSlots c metas signers ix w.progId sMid)
    (hHand : sMid.cpiHandler = hCpi) (hCaller : sMid.callerProgramId = pubkeyToBytes w.progId)
    (hSpLo : 449 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {dec : UInt8} {keySeedPtr : Ptr} {bump : UInt8}
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth)
        amount dec TAG_DEX_VAULT keySeedPtr bump sMid = .ok () sPost)
    (hAuth : (metas[S.iAuth]'S.hiAuth).key = w.vaultKey) :
    readPubkey sMid keySeedPtr = w.dexKey ∧ bump = w.vaultBump := by
  have hOff : w.isOffCurve (metas[S.iAuth]'S.hiAuth).key := by rw [hAuth]; exact w.hVaultOff
  have hUniq : PdaTargetSeedUnique (metas[S.iAuth]'S.hiAuth).key
      (pda3SeedsBytes TAG_DEX_VAULT w.dexKey w.vaultBump) (pubkeyToBytes w.progId) := by
    rw [hAuth]; exact w.hVaultUnique
  obtain ⟨-, h2, h3⟩ := commitTx_tokenTransferCheckedSigned_pda_unique hB hPol w.isOffCurve hOnCurve S hHand
    hCaller hSpLo hSpHi hSeedLo hSeedNW hOff hUniq hOk
  exact ⟨h2, h3⟩

/-- Common hypotheses of the vault-transfer bridge, kept as one bundle so the debit and credit/untouched
    theorems share a single signature. -/
structure VaultXfer (w : TypedWorld) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (sMid sPost : SvmState) where
  hB : AgaveTxBounds c metas signers ix
  hPol : CpiPolicyAgave w.progId hCpi
  hOnCurve : UserSignersOnCurve w.isOffCurve signers
  hProgNeSpl : w.progId ≠ splTokenProgId
  S : SplTransferSlots c metas signers ix w.progId sMid
  hHand : sMid.cpiHandler = hCpi
  hCaller : sMid.callerProgramId = pubkeyToBytes w.progId
  hSpLo : 449 ≤ sMid.stackSp.toNat
  hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat
  amount : UInt64
  dec : UInt8
  keySeedPtr : Ptr
  bump : UInt8
  hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat
  hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64
  /-- `tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec TAG_DEX_VAULT dex.keyPtr bump` -/
  hOk : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth)
        amount dec TAG_DEX_VAULT keySeedPtr bump sMid = .ok () sPost
  /-- The signing PDA is the source token account (`source = authority = vaultPda`). -/
  hSrcAuth : (metas[S.iSrc]'S.hiSrc).key = (metas[S.iAuth]'S.hiAuth).key

namespace VaultXfer

variable {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {hCpi : VerifyCpiHandler} {sMid sPost : SvmState} (X : VaultXfer w c metas signers ix hCpi sMid sPost)

/-- Seed uniqueness for a bundled vault transfer. -/
theorem seed_eq (hAuth : (metas[X.S.iAuth]'X.S.hiAuth).key = w.vaultKey) :
    readPubkey sMid X.keySeedPtr = w.dexKey ∧ X.bump = w.vaultBump :=
  vault_signed_transfer_seed_eq w X.hB X.hPol X.hOnCurve X.S X.hHand X.hCaller X.hSpLo X.hSpHi
    X.hSeedLo X.hSeedNW X.hOk hAuth

/-- Contrapositive of `seed_eq`: a transfer seeded with a foreign dex can never be signed by `w.vaultKey`. -/
theorem auth_ne_vault_of_seed_ne (hSeed : readPubkey sMid X.keySeedPtr ≠ w.dexKey) :
    (metas[X.S.iAuth]'X.S.hiAuth).key ≠ w.vaultKey :=
  fun h => hSeed (X.seed_eq h).1

/-- `S.srcAcct` is the stored account at the source key. -/
theorem src_eq_of_get {k : Pubkey} {a : ChainAcct} (hk : (metas[X.S.iSrc]'X.S.hiSrc).key = k)
    (h : c.accts k = some a) : X.S.srcAcct = a := by
  have := X.S.hSrcGet; rw [hk, h] at this; exact Option.some.inj this.symm

theorem dst_eq_of_get {k : Pubkey} {a : ChainAcct} (hk : (metas[X.S.iDst]'X.S.hiDst).key = k)
    (h : c.accts k = some a) : X.S.dstAcct = a := by
  have := X.S.hDstGet; rw [hk, h] at this; exact Option.some.inj this.symm

/-- **Debit branch** (`seed = (w.dexKey, ·)` ⇒ the signing vault PDA is the source): when the signing authority /
    source is `w.vaultKey`, the vault is debited by exactly `amount`, stays an initialized non-delegated SPL
    account with the same mint/owner/delegate, and `w.splBal` drops by `amount`. -/
theorem debit (hInv : w.Inv c) (hAuth : (metas[X.S.iAuth]'X.S.hiAuth).key = w.vaultKey) :
    ∃ vA vA', c.accts w.vaultKey = some vA ∧ (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧
      vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
      vA'.splDelegateOpt = 0 ∧ X.amount.toNat ≤ vA.splAmount.toNat ∧
      vA'.splAmount.toNat = vA.splAmount.toNat - X.amount.toNat ∧
      w.splBal (commitTx c metas signers sPost) + X.amount.toNat = w.splBal c ∧
      readPubkey sMid X.keySeedPtr = w.dexKey ∧ X.bump = w.vaultBump := by
  obtain ⟨-, vA, -, -, -, -, hvA, -⟩ := hInv
  have hSrcKey : (metas[X.S.iSrc]'X.S.hiSrc).key = w.vaultKey := X.hSrcAuth.trans hAuth
  have hSA := X.src_eq_of_get hSrcKey hvA
  obtain ⟨-, ⟨src', hSrcC, hI, -, -, hM, hO, -, hD, -, hLe, hAmt⟩, -, -⟩ :=
    commitTx_tokenTransferCheckedSigned_ok X.hB X.hPol X.S X.hHand X.hCaller X.hSpLo X.hSpHi X.hSeedLo
      X.hSeedNW X.hOk
  rw [hSrcKey] at hSrcC
  rw [hSA] at hM hO hLe hAmt
  have hNat : src'.splAmount.toNat = vA.splAmount.toNat - X.amount.toNat := by
    rw [hAmt]; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe)
  refine ⟨vA, src', hvA, hSrcC, hI, hM, hO, hD, hLe, hNat, ?_, X.seed_eq hAuth⟩
  have e1 : (commitTx c metas signers sPost).acctOrEmpty w.vaultKey = src' := by
    unfold Chain.acctOrEmpty; rw [hSrcC]
  have e2 : c.acctOrEmpty w.vaultKey = vA := by unfold Chain.acctOrEmpty; rw [hvA]
  unfold TypedWorld.splBal; rw [e1, e2, hNat]; omega

/-- **Credit-or-untouched branch** (`seed ≠ w.dexKey`): the signing PDA can never be `w.vaultKey`
    (`vaultPdaTargetSeedUnique`), so the vault is either untouched or only credited as the destination; its
    SPL identity (`isInit`, mint, owner, `delegateOpt = 0`) is kept, `splBal` is monotone, and the `w.dexKey` account is
    untouched.  `hMid` states that `sMid` has not rewritten the vault / dex slots. -/
theorem credit_or_untouched (hInv : w.Inv c) (hSeed : readPubkey sMid X.keySeedPtr ≠ w.dexKey)
    (hMid : ∀ (k : Pubkey) (a : ChainAcct), (k = w.vaultKey ∨ k = w.dexKey) → c.accts k = some a →
      MidAgrees c metas signers ix w.progId sMid k a) :
    (metas[X.S.iAuth]'X.S.hiAuth).key ≠ w.vaultKey ∧ (metas[X.S.iSrc]'X.S.hiSrc).key ≠ w.vaultKey ∧
    ∃ vA vA', c.accts w.vaultKey = some vA ∧ (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧
      vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
      vA'.splDelegateOpt = 0 ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat ∧
      w.splBal c ≤ w.splBal (commitTx c metas signers sPost) ∧
      (commitTx c metas signers sPost).accts w.dexKey = c.accts w.dexKey := by
  obtain ⟨dA, vA, hdA, hDexA, -, -, hvA, hvInit, hvMint, hvOwn, hvDel, -, -, -⟩ := hInv
  have hAuthNe := X.auth_ne_vault_of_seed_ne hSeed
  have hSrcNe : (metas[X.S.iSrc]'X.S.hiSrc).key ≠ w.vaultKey := X.hSrcAuth ▸ hAuthNe
  obtain ⟨-, ⟨src', hSrcC, -⟩, ⟨dst', hDstC, hI, -, -, hM, hO, -, hD, -, hOv, hAmt⟩, hOther⟩ :=
    commitTx_tokenTransferCheckedSigned_ok X.hB X.hPol X.S X.hHand X.hCaller X.hSpLo X.hSpHi X.hSeedLo
      X.hSeedNW X.hOk
  -- the dex account is neither the source nor the destination (it is program-owned, they are SPL-owned)
  have hDexNeSrc : (metas[X.S.iSrc]'X.S.hiSrc).key ≠ w.dexKey := fun hk => by
    have := X.src_eq_of_get hk hdA
    exact X.hProgNeSpl (hDexA.1.symm.trans (this ▸ X.S.hSrcInit.1))
  have hDexNeDst : (metas[X.S.iDst]'X.S.hiDst).key ≠ w.dexKey := fun hk => by
    have := X.dst_eq_of_get hk hdA
    exact X.hProgNeSpl (hDexA.1.symm.trans (this ▸ X.S.hDstInit.1))
  have hDexKept : (commitTx c metas signers sPost).accts w.dexKey = some dA :=
    hOther w.dexKey dA (Ne.symm hDexNeSrc) (Ne.symm hDexNeDst) hdA (hMid _ _ (Or.inr rfl) hdA)
  have hDexEq : (commitTx c metas signers sPost).accts w.dexKey = c.accts w.dexKey := by rw [hDexKept, hdA]
  have e2 : c.acctOrEmpty w.vaultKey = vA := by unfold Chain.acctOrEmpty; rw [hvA]
  refine ⟨hAuthNe, hSrcNe, ?_⟩
  by_cases hd : (metas[X.S.iDst]'X.S.hiDst).key = w.vaultKey
  · -- credited destination
    have hDA := X.dst_eq_of_get hd hvA
    rw [hd] at hDstC
    rw [hDA] at hM hO hAmt
    have hD' : dst'.splDelegateOpt = 0 := by rw [hD, hDA]; exact hvDel
    rw [hDA] at hOv
    have hAdd : vA.splAmount.toNat ≤ dst'.splAmount.toNat := by
      rw [hAmt, UInt64.toNat_add, Nat.mod_eq_of_lt hOv]; omega
    refine ⟨vA, dst', hvA, hDstC, hI, hM, hO, hD', hAdd, ?_, hDexEq⟩
    have e1 : (commitTx c metas signers sPost).acctOrEmpty w.vaultKey = dst' := by
      unfold Chain.acctOrEmpty; rw [hDstC]
    unfold TypedWorld.splBal; rw [e1, e2]; exact hAdd
  · -- untouched
    have hKept : (commitTx c metas signers sPost).accts w.vaultKey = some vA :=
      hOther w.vaultKey vA (Ne.symm hSrcNe) (Ne.symm hd) hvA (hMid _ _ (Or.inl rfl) hvA)
    refine ⟨vA, vA, hvA, hKept, hvInit, rfl, rfl, hvDel, Nat.le_refl _, ?_, hDexEq⟩
    have e1 : (commitTx c metas signers sPost).acctOrEmpty w.vaultKey = vA := by
      unfold Chain.acctOrEmpty; rw [hKept]
    unfold TypedWorld.splBal; rw [e1, e2]; exact Nat.le_refl _

/-- **`spl_signed_transfer_debit_or_credit`** — combined dichotomy for a `TAG_DEX_VAULT` PDA-signed
    `tokenTransferCheckedSigned` with `source = authority` under `CpiPolicyAgave w.progId hCpi` and `w.Inv c`:
    if the signer is `w.vaultKey` the vault is debited by exactly `amount` (and the seed is `(w.dexKey, w.vaultBump)`);
    if the seed is a foreign dex the vault is never debited and the dex account is untouched. -/
theorem spl_signed_transfer_debit_or_credit (hInv : w.Inv c)
    (hMid : ∀ (k : Pubkey) (a : ChainAcct), (k = w.vaultKey ∨ k = w.dexKey) → c.accts k = some a →
      MidAgrees c metas signers ix w.progId sMid k a) :
    ((metas[X.S.iAuth]'X.S.hiAuth).key = w.vaultKey →
      ∃ vA vA', c.accts w.vaultKey = some vA ∧ (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
        vA'.splDelegateOpt = 0 ∧ X.amount.toNat ≤ vA.splAmount.toNat ∧
        vA'.splAmount.toNat = vA.splAmount.toNat - X.amount.toNat ∧
        w.splBal (commitTx c metas signers sPost) + X.amount.toNat = w.splBal c ∧
        readPubkey sMid X.keySeedPtr = w.dexKey ∧ X.bump = w.vaultBump) ∧
    (readPubkey sMid X.keySeedPtr ≠ w.dexKey →
      (metas[X.S.iAuth]'X.S.hiAuth).key ≠ w.vaultKey ∧ (metas[X.S.iSrc]'X.S.hiSrc).key ≠ w.vaultKey ∧
      ∃ vA vA', c.accts w.vaultKey = some vA ∧ (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
        vA'.splDelegateOpt = 0 ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat ∧
        w.splBal c ≤ w.splBal (commitTx c metas signers sPost) ∧
        (commitTx c metas signers sPost).accts w.dexKey = c.accts w.dexKey) :=
  ⟨X.debit hInv, fun hSeed => X.credit_or_untouched hInv hSeed hMid⟩

end VaultXfer

end Spl
