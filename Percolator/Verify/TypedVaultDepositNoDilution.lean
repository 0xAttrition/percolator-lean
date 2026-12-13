import Percolator.Verify.TypedVaultAmmRewards
import LeanSVM.Verify.HandlerAuto
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.CpiStaging
import LeanSVM.Verify.SplTransport
import Percolator.Core.Dispatch
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.TypedVaultSpecs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault

/-!
Deposit arithmetic, prefix preservation, and committed CPI supply and Core capital readback.

The dispatcher theorem retains the initial account cursors, receipt and clock prefix,
NAV and live-spot checks, and final transfer execution. Supply readback extends to the
actual final state under the forwarded-account write-window geometry. The linked Core
capital bridge derives committed readback from callee parsing and address geometry.
The capital bridge is composed through the transfer tail back to the initial capital word.
Final NAV reevaluation and the full crediting fixture remain unfinished.

The handler mints `floor(amount * S_before / navDep)` at the spot-aligned
deposit NAV. Issue #121 forces `navDep = totCap`. The post-credit pool NAV is
`navDep + amount`. The invariant products are:

* no-overmint at the mint NAV: `mintShares * navDep ≤ amount * S_before`
* incumbent cross-multiply: `S_before * (navDep + amount) ≥ S_after * navDep`
* depositor redemption: `mintShares * (navDep + amount) ≤ amount * S_after`

`mintShares * (navDep + amount) ≤ amount * S_before` is not an invariant.
`not_swapped_nav_product` is the counterexample at share price 1.
-/

namespace Percolator.Verify.TypedVaultDepositNoDilution

/-- Floor-mint bounds. `navBefore` is the spot-aligned mint NAV (`navDep`).
    `navBefore + amount` is the post-credit pool NAV. -/
theorem deposit_pool_bounds (amount sharesBefore navBefore minted : Nat)
    (hS : 0 < sharesBefore) (hN : 0 < navBefore)
    (hm : minted = amount * sharesBefore / navBefore) :
    minted * navBefore ≤ amount * sharesBefore ∧
    sharesBefore * (navBefore + amount) ≥ (sharesBefore + minted) * navBefore ∧
    minted * (navBefore + amount) ≤ amount * (sharesBefore + minted) ∧
    minted * (navBefore + amount) / (sharesBefore + minted) ≤ amount := by
  subst hm
  generalize hgen : amount * sharesBefore / navBefore = m
  have hFloor : m * navBefore ≤ amount * sharesBefore := by
    rw [← hgen]
    exact Nat.div_mul_le_self _ _
  have hCommAS : amount * sharesBefore = sharesBefore * amount := Nat.mul_comm _ _
  have hCommMA : m * amount = amount * m := Nat.mul_comm _ _
  have hIncL : sharesBefore * (navBefore + amount) =
      sharesBefore * navBefore + sharesBefore * amount := Nat.mul_add _ _ _
  have hIncR : (sharesBefore + m) * navBefore =
      sharesBefore * navBefore + m * navBefore := Nat.add_mul _ _ _
  have hRedL : m * (navBefore + amount) = m * navBefore + m * amount := Nat.mul_add _ _ _
  have hRedR : amount * (sharesBefore + m) =
      amount * sharesBefore + amount * m := Nat.mul_add _ _ _
  have hDen : 0 < sharesBefore + m := Nat.lt_of_lt_of_le hS (Nat.le_add_right _ _)
  have hRed : m * (navBefore + amount) ≤ amount * (sharesBefore + m) := by
    have _ := hN
    rw [hRedL, hRedR, hCommMA]
    omega
  refine ⟨hFloor, ?_, hRed, ?_⟩
  · rw [hIncL, hIncR]
    omega
  · have hdiv := Nat.div_le_div_right (c := sharesBefore + m) hRed
    rwa [Nat.mul_div_cancel _ hDen] at hdiv

/-- At share price 1 the swapped product `m * (N + A) ≤ A * S` fails. -/
theorem not_swapped_nav_product :
    ¬ ((1000 : Nat) * (1000 + 1000) ≤ 1000 * 1000) := by
  decide

private theorem toNat_add_lt (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

private theorem ne_zero_toNat {x : UInt64} (h : x ≠ 0) : 0 < x.toNat := by
  apply Nat.pos_of_ne_zero
  intro hz
  have hz0 : (0 : UInt64).toNat = 0 := rfl
  exact h (UInt64.toNat_inj.mp (hz.trans hz0.symm))

/-- Successful `dispatch` on opcode 2 is exactly `handleDepositVault`. -/
theorem dispatch_op2_is_handleDepositVault
    {input : Ptr} {s s1 : SvmState}
    {n : UInt64} {vault : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (hOp : s.readU8 (ix.ptr + 0) = 2)
    (h : PercolatorVault.dispatch input s = .ok () s1) :
    handleDepositVault input s = .ok () s1 := by
  unfold dispatch at h
  svm_symexec h
  cases (hParse.symm.trans hparse)
  have hb0 : ((2 : UInt8) == 0) = false := by decide
  have hb1 : ((2 : UInt8) == 1) = false := by decide
  have hb2 : ((2 : UInt8) == 2) = true := by decide
  simp only [hOp, hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h
  exact h

private theorem share_word (hr : SpanValid rData PvRecOff.size) (hv : SpanValid vData PvOff.size)
    (hd : spansDisjoint rData PvRecOff.size vData PvOff.size)
    {existing : Bool} {curSlot amount mintSh newTotSh : UInt64} {s s' : SvmState}
    (h : pvApplyDepositReceipt rData vData existing curSlot amount mintSh newTotSh s = .ok () s') :
    s'.readU64 (vData + PvOff.totalShares) = newTotSh :=
  (Percolator.Verify.TypedVaultAmmRewards.compiled_pv_applyDeposit_effects hr hv hd h).2.2.2.1

private theorem margin_frame {eff oi raw mark bps floor result : UInt64} {s t : SvmState}
    (room : 16 ≤ s.stackSp.toNat)
    (h : pvComputeMarginWithAdlFloor eff oi raw mark bps floor s = .ok result t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 16 := by
  unfold pvComputeMarginWithAdlFloor at h
  svm_symexec +split h
  all_goals
    refine ⟨by svm_frame_close, ?_⟩
    first
      | exact hstack.mono (by omega)
      | simpa only [hpost] using MathSpecs.StackStep.refl s 16

private theorem verify_leg_frame {m lp key slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (room : 24 ≤ s.stackSp.toNat)
    (h : verifyLegMarketEntryKLoop m lp key slot rem mode s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 24 := by
  generalize hn : rem.toNat = n at *
  induction n using Nat.strongRecOn generalizing rem m s t with
  | ind n ih =>
    rw [verifyLegMarketEntryKLoop] at h
    svm_symexec +split h using [PercolatorVault.requireNonDup, margin_frame]
    all_goals first
      | exact ⟨by svm_frame_close, hstack.mono (by omega)⟩
      | unfold SolanaM.fail at h
        cases h
      | have hp : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp ‹rem > 0›
        have le : (1 : UInt64) ≤ rem := UInt64.le_iff_toNat_le.mpr (by
          change 1 ≤ rem.toNat
          omega)
        have dec : (rem - 1).toNat < n := by
          rw [UInt64.toNat_sub_of_le _ _ le]
          change rem.toNat - 1 < n
          omega
        exact ih (rem - 1).toNat dec room h rfl

private theorem scan_frame {fData mCtx slot idx acc result : UInt64} {mode : UInt8} {s t : SvmState}
    (room : 24 * (8 - idx.toNat) ≤ s.stackSp.toNat)
    (h : scanPvPflPosPnlLoop fData mCtx slot idx acc mode s = .ok result t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t (24 * (8 - idx.toNat)) := by
  generalize hn : 8 - idx.toNat = n at *
  induction n using Nat.strongRecOn generalizing idx acc s t with
  | ind n ih =>
    rw [scanPvPflPosPnlLoop] at h
    svm_symexec +split h using [verify_leg_frame]
    all_goals first
      | exact ⟨by svm_frame_close, hstack.mono (by omega)⟩
      | exact ⟨by svm_frame_close, by simpa only [hpost] using MathSpecs.StackStep.refl s _⟩
      | have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp ‹idx < MAX_LEGS›
        have next : (idx + 1).toNat = idx.toNat + 1 := by
          rw [UInt64.toNat_add]
          change (idx.toNat + 1) % 2 ^ 64 = idx.toNat + 1
          exact Nat.mod_eq_of_lt (by omega)
        have dec : 8 - (idx + 1).toNat < n := by omega
        obtain ⟨hRF, hRS⟩ := ih _ dec h rfl (by
          first
            | have hs := hstack.1
              omega
            | omega)
        refine ⟨by svm_frame_close, ?_⟩
        first
          | exact (hstack.trans hRS).mono (by omega)
          | exact hRS.mono (by omega)

private theorem nav_frame {vData mCtx slot : UInt64} {pfl perc : AccountView}
    {mode : UInt8} {result : UInt64 × UInt64} {s t : SvmState}
    (room : 192 ≤ s.stackSp.toNat)
    (h : loadFreshPvNav vData pfl perc mCtx slot mode s = .ok result t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 192 := by
  unfold loadFreshPvNav at h
  svm_symexec h using [scan_frame]
  exact ⟨by svm_frame_close, hstack⟩

open Percolator.OracleAdapter

private theorem pure_scale64 (a b : UInt64) : PureM (scaleU64ToE6 a b) := by
  unfold scaleU64ToE6
  exact SvmPeel.PureOp.pureM
private theorem pure_scale64c (a b : UInt64) : PureM (scaleU64ToE6Ceil a b) := by
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6 a b) := fun a b => ⟨pure_scale64 a b⟩
  unfold scaleU64ToE6Ceil
  exact SvmPeel.PureOp.pureM
private theorem pure_div128 (a b c : UInt64) : PureM (divU128By64 a b c) := by
  unfold divU128By64
  exact SvmPeel.PureOp.pureM
private theorem pure_div128c (a b c : UInt64) : PureM (divU128By64Ceil a b c) := by
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64 a b c) := fun a b c => ⟨pure_div128 a b c⟩
  unfold divU128By64Ceil
  exact SvmPeel.PureOp.pureM
private theorem pure_scale128 (a b c : UInt64) : PureM (scaleU128ToE6 a b c) := by
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6 a b) := fun a b => ⟨pure_scale64 a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64 a b c) := fun a b c => ⟨pure_div128 a b c⟩
  unfold scaleU128ToE6
  exact SvmPeel.PureOp.pureM
private theorem oracle_pure (feed : AccountView) (a b c : Ptr) (ft : UInt8) (p q : Bool) (m cs ct : UInt64) :
  PureM (parseOracleFeed feed a b c ft p q m cs ct) := by
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6 a b) := fun a b => ⟨pure_scale64 a b⟩
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6Ceil a b) := fun a b => ⟨pure_scale64c a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64 a b c) := fun a b c => ⟨pure_div128 a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64Ceil a b c) := fun a b c => ⟨pure_div128c a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (scaleU128ToE6 a b c) := fun a b c => ⟨pure_scale128 a b c⟩
  unfold parseOracleFeed
  dsimp only
  repeat'
    first
    | exact SvmPeel.PureOp.pureM
    | refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_
    | refine PureM.ite _ (fun _ => ?_) fun _ => ?_

private theorem pair_frame {vData ammData : Ptr} {perc mkt feed : AccountView}
    {slot ts : UInt64} {s t : SvmState} (room : 8 ≤ s.stackSp.toNat)
    (h : pvDepositPairAligned vData ammData perc mkt feed slot ts false s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 8 := by
  haveI : ∀ feed key owner fid kind pin stale age slot ts,
      SvmPeel.PureOp (OracleAdapter.parseOracleFeed feed key owner fid kind pin stale age slot ts) :=
    fun f k o i t p st a sl ts => ⟨oracle_pure f k o i t p st a sl ts⟩
  haveI : ∀ d mid idx count,
      SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d mid idx count) :=
    fun d m i c => ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d m i c⟩
  unfold pvDepositPairAligned at h
  svm_symexec h using [PercolatorVault.requireNonDup]
  exact ⟨by svm_frame_close, hstack⟩

private theorem pairs_frame {vData ammData : Ptr} {perc : AccountView}
    {mc fc rem slot ts : UInt64} {s t : SvmState}
    (room : 8 * rem.toNat ≤ s.stackSp.toNat)
    (h : pvDepositPairsLoop vData ammData perc mc fc rem slot ts false s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t (8 * rem.toNat) := by
  generalize hn : rem.toNat = n at *
  induction n using Nat.strongRecOn generalizing rem mc fc s t with
  | ind n ih =>
    rw [pvDepositPairsLoop] at h
    svm_symexec +split h using [pair_frame]
    all_goals first
      | exact ⟨by svm_frame_close, by simpa only [hpost] using MathSpecs.StackStep.refl s _⟩
      | have hp : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp ‹rem > 0›
        have le : (1 : UInt64) ≤ rem := UInt64.le_iff_toNat_le.mpr (by
          change 1 ≤ rem.toNat
          omega)
        have next : (rem - 1).toNat = rem.toNat - 1 := by
          rw [UInt64.toNat_sub_of_le _ _ le]
          rfl
        obtain ⟨hRF, hRS⟩ := ih _ (by omega) h rfl (by
          have hs := hstack.1
          omega)
        exact ⟨by svm_frame_close, (hstack.trans hRS).mono (by omega)⟩

private theorem skip_pure (cur rem : UInt64) : PureM (pvSkipAccounts cur rem) := by
  intro s result t h
  induction cur, rem using pvSkipAccounts.induct generalizing s result t with
  | case1 cur rem hp ih =>
    rw [pvSkipAccounts] at h
    svm_symexec h
    exact ih nxt s result t h
  | case2 cur rem hp =>
    rw [pvSkipAccounts] at h
    svm_symexec h
    exact hpost

private theorem spot_frame {vData mCtx : Ptr} {pfl perc : AccountView} {s t : SvmState}
    (room : 40 + 8 * (s.readU64 (mCtx + 16)).toNat ≤ s.stackSp.toNat)
    (h : pvCheckDepositSpotAligned vData pfl perc mCtx false s = .ok () t) :
    SymFrame (fun _ => False) s t ∧
      MathSpecs.StackStep s t (40 + 8 * (s.readU64 (mCtx + 16)).toNat) := by
  haveI : ∀ cur rem, SvmPeel.PureOp (pvSkipAccounts cur rem) :=
    fun c r => ⟨skip_pure c r⟩
  unfold pvCheckDepositSpotAligned at h
  svm_symexec +split h using [PercolatorVault.requireNonDup, OracleAdapter.getClockSlotAndTs]
  all_goals first
    | exact ⟨by svm_frame_close, by simpa only [hpost] using MathSpecs.StackStep.refl s _⟩
    | obtain ⟨hRF, hRS⟩ := pairs_frame (by
        have hs := hstack.1
        omega) h
      exact ⟨by svm_frame_close, (hstack.trans hRS).mono (by omega)⟩

/-- Realized vault NAV, the symmetric NAV used for successful deposits. -/
def vaultNavNat (s : SvmState) (pfl : AccountView) : Nat :=
  (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
    (s.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat

/-- Classic SPL Core collateral deposits credit capital without wrapping and preserve locked margin. -/
theorem core_collateral_credit
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {handler : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave pid handler)
    (hNe22 : pid ≠ splToken2022ProgId)
    (classic : (metas[6]?).map TxAccMeta.key = some splTokenProgId)
    (run : Percolator.Core.VaultOps.handleDepositCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix pid handler) = .ok () post) :
    ∃ b : TxSlotBundle c metas signers ix pid 7,
      post.readU64 (b.dataPtr 1 + PflOff.capital) =
        b.sPre.readU64 (b.dataPtr 1 + PflOff.capital) + byteArrayReadU64 ix 1 ∧
      (post.readU64 (b.dataPtr 1 + PflOff.capital)).toNat =
        (b.sPre.readU64 (b.dataPtr 1 + PflOff.capital)).toNat + (byteArrayReadU64 ix 1).toNat ∧
      post.readU64 (b.dataPtr 1 + PflOff.totalLockedMm) =
        b.sPre.readU64 (b.dataPtr 1 + PflOff.totalLockedMm) ∧
      vaultNavNat post (b.slotPtr 1) = vaultNavNat b.sPre (b.slotPtr 1) + (byteArrayReadU64 ix 1).toNat := by
  obtain ⟨b, _, _, _, _, pre, result, _, room⟩ :=
    Percolator.Verify.TypedVaultSpecs.handleDepositCollateral_complete_noWrap bounds policy hNe22 run
  have token : b.key 6 = splTokenProgId := by
    have h6 : 6 < metas.length := Nat.lt_of_lt_of_le (by decide : 6 < 7) b.hLen
    rw [List.getElem?_eq_getElem h6] at classic
    exact Option.some.inj classic
  have cap := congrArg PortfolioHeader.capital (result.2 token).state
  have locked := congrArg PortfolioHeader.totalLockedMm (result.2 token).state
  change post.readU64 (b.dataPtr 1 + PflOff.capital) =
    b.sPre.readU64 (b.dataPtr 1 + PflOff.capital) + byteArrayReadU64 ix 1 at cap
  change post.readU64 (b.dataPtr 1 + PflOff.totalLockedMm) =
    b.sPre.readU64 (b.dataPtr 1 + PflOff.totalLockedMm) at locked
  have before := congrArg PortfolioHeader.capital pre.stRead
  change (PortfolioHeader.readBytes (b.acct 1).data).capital =
    b.sPre.readU64 (b.dataPtr 1 + PflOff.capital) at before
  rw [before] at room
  have capNat : (post.readU64 (b.dataPtr 1 + PflOff.capital)).toNat =
      (b.sPre.readU64 (b.dataPtr 1 + PflOff.capital)).toNat + (byteArrayReadU64 ix 1).toNat := by
    rw [cap]
    exact toNat_add_lt _ _ room
  refine ⟨b, cap, capNat, locked, ?_⟩
  unfold vaultNavNat
  change (post.readU64 (b.dataPtr 1 + PflOff.capital)).toNat +
      (post.readU64 (b.dataPtr 1 + PflOff.totalLockedMm)).toNat = _
  rw [capNat, locked]
  change _ = (b.sPre.readU64 (b.dataPtr 1 + PflOff.capital)).toNat +
    (b.sPre.readU64 (b.dataPtr 1 + PflOff.totalLockedMm)).toNat + (byteArrayReadU64 ix 1).toNat
  omega

/-- The Core credit calculation also holds on marshaled callee states with their CPI baseline metadata. -/
theorem core_collateral_credit_raw {input : Ptr} {s t : SvmState}
    {dex pfl owner token mint vault tokProg : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : Percolator.Core.VaultOps.VaultTransferAccs.unpack input s =
      .ok (dex, pfl, owner, token, mint, vault, tokProg, ix, pid) s)
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 376)
    (geo : LeanSVM.Verify.SplTransferAuto.TransferGeometry s tokProg token mint vault owner)
    (tokenDisj : accKey s token ≠ accKey s vault → spansDisjoint token 253 vault 253)
    (valid : SpanValid pfl.dataPtr PflOff.size)
    (dexValid : SpanValid dex.dataPtr Dex.size)
    (disj : spansDisjoint dex.dataPtr Dex.size pfl.dataPtr PflOff.size)
    (above : s.stackSp.toNat ≤ pfl.dataPtr.toNat)
    (avoid : WireAuto.CpiBufAuto.Avoids pfl.dataPtr PflOff.size (AgaveAuto.transferWrites token vault))
    (h : Percolator.Core.VaultOps.handleDepositCollateral input s = .ok () t) :
    t.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) +
      s.readU64 (ix.ptr + 1) ∧
    (t.readU64 (pfl.dataPtr + PflOff.capital)).toNat =
      (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat + (s.readU64 (ix.ptr + 1)).toNat ∧
    t.readU64 (pfl.dataPtr + PflOff.totalLockedMm) = s.readU64 (pfl.dataPtr + PflOff.totalLockedMm) := by
  unfold Percolator.Core.VaultOps.handleDepositCollateral at h
  obtain ⟨parsed, u, hp, rest⟩ := (bind_ok_iff ..).mp h
  rw [parse] at hp
  cases hp
  dsimp only at rest
  unfold LeanSVM.Verify.checkOwnedMagic Percolator.Core.Kernels.checkDexVaultAndMint
    Percolator.Core.Kernels.checkTokenProg at rest
  clear h
  svm_symexec rest
  have avoidCap : WireAuto.CpiBufAuto.Avoids (pfl.dataPtr + PflOff.capital) 8
      (AgaveAuto.transferWrites token vault) := by
    intro x hx
    exact avoid x (valid.inSpan_sub (by decide) hx)
  have preCap : s₃.readU64 (pfl.dataPtr + PflOff.capital) =
      s.readU64 (pfl.dataPtr + PflOff.capital) := by
    svm_frame_close
  have cap : t.readU64 (pfl.dataPtr + PflOff.capital) =
      s.readU64 (pfl.dataPtr + PflOff.capital) + s.readU64 (ix.ptr + 1) := by
    rw [hs₄, SvmState.readU64_writeU64_same, preCap]
  have avoidLocked : WireAuto.CpiBufAuto.Avoids (pfl.dataPtr + PflOff.totalLockedMm) 8
      (AgaveAuto.transferWrites token vault) := by
    intro x hx
    exact avoid x (valid.inSpan_sub (by decide) hx)
  refine ⟨cap, ?_, by svm_frame_close⟩
  rw [cap, UInt64.toNat_add, Nat.mod_eq_of_lt]
  rw [preCap] at hadd_2
  exact hadd_2
  all_goals
    exact ⟨geo.tokenLo, geo.tokenEnd, geo.tokenId, geo.srcLo, geo.srcEnd,
      geo.dstLo, geo.dstEnd, geo.mintLo, geo.mintEnd, geo.authorityLo, geo.authorityEnd,
      hkeyNe, tokenDisj hkeyNe⟩

/-- Pre-call geometry and parsing for Core's actual collateral handler. -/
structure CoreDepositInputs (s : SvmState) where
  dex : AccountView
  pfl : AccountView
  owner : AccountView
  token : AccountView
  mint : AccountView
  vault : AccountView
  tokProg : AccountView
  ix : LeanSVM.ByteSlice
  pid : Ptr
  n : UInt64
  first : AccountView
  parseIx : Input.parseIxOnly ACC_MEM_LO s = .ok (n, first, ix, pid) s
  opcode : s.readU8 (ix.ptr + 0) = IxOp.depositCollateral
  unpack : Percolator.Core.VaultOps.VaultTransferAccs.unpack ACC_MEM_LO s =
    .ok (dex, pfl, owner, token, mint, vault, tokProg, ix, pid) s
  room : MathSpecs.StackRoom s 376
  transfer : LeanSVM.Verify.SplTransferAuto.TransferGeometry s tokProg token mint vault owner
  tokenDisj : accKey s token ≠ accKey s vault → spansDisjoint token 253 vault 253
  valid : SpanValid pfl.dataPtr PflOff.size
  dexValid : SpanValid dex.dataPtr Dex.size
  disj : spansDisjoint dex.dataPtr Dex.size pfl.dataPtr PflOff.size
  above : s.stackSp.toNat ≤ pfl.dataPtr.toNat
  avoid : WireAuto.CpiBufAuto.Avoids pfl.dataPtr PflOff.size (AgaveAuto.transferWrites token vault)

/-- Successful real Core dispatch reaches the collateral opcode's handler. -/
theorem core_dispatch_deposit_is_handler
    {input : Ptr} {s t : SvmState}
    {n : UInt64} {vault : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : Input.parseIxOnly input s = .ok (n, vault, ix, pid) s)
    (op : s.readU8 (ix.ptr + 0) = IxOp.depositCollateral)
    (run : Percolator.Core.dispatch input s = .ok () t) :
    Percolator.Core.VaultOps.handleDepositCollateral input s = .ok () t := by
  unfold Percolator.Core.dispatch at run
  svm_symexec run
  cases (parse.symm.trans hparse)
  simp only [UInt64.add_zero] at op
  simp [op, IxOp.depositCollateral, IxOp.initDex, IxOp.createMarket,
    IxOp.updateOracle, IxOp.initPortfolio] at run
  exact run

/-- Core dispatch credits the marshaled account under the real nested SPL handler. -/
theorem core_dispatch_collateral_credit {s t : SvmState} (I : CoreDepositInputs s)
    (handler : s.cpiHandler = defaultCpiHandler)
    (run : Percolator.Core.dispatch ACC_MEM_LO s = .ok () t) :
    t.readU64 (I.pfl.dataPtr + PflOff.capital) =
      s.readU64 (I.pfl.dataPtr + PflOff.capital) + s.readU64 (I.ix.ptr + 1) ∧
    (t.readU64 (I.pfl.dataPtr + PflOff.capital)).toNat =
      (s.readU64 (I.pfl.dataPtr + PflOff.capital)).toNat + (s.readU64 (I.ix.ptr + 1)).toNat ∧
    t.readU64 (I.pfl.dataPtr + PflOff.totalLockedMm) =
      s.readU64 (I.pfl.dataPtr + PflOff.totalLockedMm) := by
  have policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler := by
    rw [handler]
    exact defaultCpiHandler_satisfies_cpiPolicyAgave _
  exact core_collateral_credit_raw I.unpack policy I.room I.transfer I.tokenDisj I.valid I.dexValid
    I.disj I.above I.avoid (core_dispatch_deposit_is_handler I.parseIx I.opcode run)

/-- Pure address geometry for copying callee slot one back to the caller's portfolio. -/
structure CollateralCommitGeometry (mem : Ptr → UInt8) (inv : CpiInvocation) (pfl : AccountView) where
  resolved : List CpiAccountInfo
  resolve : resolveCpiInfos mem inv = some resolved
  index : 1 < resolved.length
  dataPtr : (resolved[1]'index).dataPtr = pfl.dataPtr
  nonDup : ((cpiCalleeAccSpecs mem inv)[1]'(by
    rw [cpiCalleeAccSpecs_length resolve]
    exact index)).isDup = false
  writable : cpiMetaAllowsWrite mem inv (resolved[1]'index) = true
  owned : memEq32 mem (resolved[1]'index).ownerPtr inv.progKeyPtr = true
  sourceBound : (resolved[1]'index).dataPtr.toNat + (resolved[1]'index).dataLen.toNat ≤ 2 ^ 64
  slotBound : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)).toNat +
    PflOff.capital.toNat + 8 ≤ 2 ^ 64
  fit : PflOff.capital.toNat + 8 ≤ (resolved[1]'index).dataLen.toNat
  selfLam : ∀ k : Nat, k < 8 →
    ¬ inSpan (resolved[1]'index).lamportsPtr 8
      ((resolved[1]'index).dataPtr + UInt64.ofNat (PflOff.capital.toNat + k))
  later : ∀ (j : Nat) (hj : j < resolved.length), 1 < j →
    ((cpiCalleeAccSpecs mem inv)[j]'(by
      rw [cpiCalleeAccSpecs_length resolve]
      exact hj)).isDup = false →
    cpiMetaAllowsWrite mem inv (resolved[j]'hj) = true →
    ∀ k : Nat, k < 8 →
      ¬ inSpanNat (resolved[j]'hj).ownerPtr 32
        ((resolved[1]'index).dataPtr + UInt64.ofNat (PflOff.capital.toNat + k)) ∧
      ¬ inSpanNat ((resolved[j]'hj).infoPtr + 16) 8
        ((resolved[1]'index).dataPtr + UInt64.ofNat (PflOff.capital.toNat + k)) ∧
      ¬ inSpanNat ((resolved[j]'hj).lamportsPtr + 8) 8
        ((resolved[1]'index).dataPtr + UInt64.ofNat (PflOff.capital.toNat + k)) ∧
      ¬ inSpanNat (resolved[j]'hj).dataPtr (resolved[j]'hj).dataLen.toNat
        ((resolved[1]'index).dataPtr + UInt64.ofNat (PflOff.capital.toNat + k)) ∧
      ¬ inSpan (resolved[j]'hj).lamportsPtr 8
        ((resolved[1]'index).dataPtr + UInt64.ofNat (PflOff.capital.toNat + k))

/-- Exact portfolio-capital readback of the linked callee's committed proposal. -/
theorem CollateralCommitGeometry.read_capital
    {mem : Ptr → UInt8} {inv : CpiInvocation} {pfl : AccountView}
    (G : CollateralCommitGeometry mem inv pfl) (t : SvmState) :
    memReadU64 (commitCpiCalleeWritable mem inv t) (pfl.dataPtr + PflOff.capital) =
      t.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + PflOff.capital) := by
  have result := commitCpiCalleeWritable_data_u64 mem inv t G.resolve G.index PflOff.capital.toNat
    G.nonDup G.writable G.owned G.sourceBound G.slotBound G.fit G.selfLam G.later
  simpa only [G.dataPtr, UInt64.ofNat_toNat] using result

/-- A real linked Core call credits the caller's actual final state through committed writeback.
    The assumptions describe pre-call parsing and address geometry, without assuming callee effects. -/
theorem linked_core_committed_capital
    {s u s1 : SvmState} {call : CpiCallArgs} {perc pfl : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {reserve i : Nat}
    {w sg : UInt8} {infoPtr : Ptr} {amount : UInt64}
    (spec : CpiForwardSpec s u s1 call perc ix entries views reserve)
    (handler : u.cpiHandler = calleeLinkedProgramCpiHandler (accKey s perc) Core.dispatch defaultCpiHandler)
    (program : isProgInv (accKey s perc) u.mem (call.inv u))
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (window : AccWindow pfl)
    (windows : ∀ v ∈ views, AccWindow v)
    (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta pfl w sg))
    (found : resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s call.infosPtr views) (accKey s pfl) =
      some (expectedCpiInfo s infoPtr pfl))
    (wnz : w ≠ 0) (committed : cpiModeOf u (call.inv u) = .committed)
    (lenMax : s.readU64 (pfl + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (fit : PflOff.capital.toNat + 8 ≤ (s.readU64 (pfl + ABI.accDataLenOffset)).toNat)
    (capitalMem : WireAuto.CpiBufAuto.inAccMem (pfl.dataPtr + PflOff.capital) 8)
    (G : CollateralCommitGeometry u.mem (call.inv u) pfl)
    (inputs : ∀ cs, marshalCpiCalleeState (accKey s perc) u.mem (call.inv u) = some cs →
      ∃ I : CoreDepositInputs cs,
        I.pfl = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1 ∧
        cs.readU64 (I.ix.ptr + 1) = amount) :
    s1.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) + amount ∧
    (s1.readU64 (pfl.dataPtr + PflOff.capital)).toNat =
      (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat + amount.toNat := by
  have success := spec.ok.success
  rw [handler] at success
  obtain ⟨cs, t, marshal, _, run, proposalEq⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok (accKey s perc) Core.dispatch defaultCpiHandler
      u.mem (proposal call u) (call.inv u) program success
  obtain ⟨I, pflEq, amountEq⟩ := inputs cs marshal
  have fields := marshalCpiCalleeState_fields marshal
  obtain ⟨credit, creditNat, _⟩ := core_dispatch_collateral_credit I fields.2.2.2.2.2 run
  have readback := CpiCommitted.committed_view_u64 spec hi window windows idx found wnz committed lenMax fit
  rw [proposalEq, G.read_capital t, ← pflEq] at readback
  have before := marshalCpiCalleeState_data_u64 marshal G.resolve G.index G.nonDup G.fit
    (by have := G.sourceBound
        have := G.fit
        omega)
  simp only [G.dataPtr, UInt64.ofNat_toNat, ← pflEq, memReadU64_eq_readU64] at before
  rw [amountEq, before] at credit creditNat
  have staged : u.readU64 (pfl.dataPtr + PflOff.capital) =
      s.readU64 (pfl.dataPtr + PflOff.capital) := by
    refine readU64_eq_of_memEqRange (Nat.le_of_lt capitalMem.2) fun x hx => spec.wire.above x ?_
    have := capitalMem.1
    have := hx.1
    omega
  rw [staged] at credit creditNat
  exact ⟨readback.trans credit, (congrArg UInt64.toNat readback).trans creditNat⟩

/-- Pre-call facts consumed by the linked-Core capital bridge. No callee effects are assumed. -/
structure LinkedCoreDepositInputs (s u : SvmState) (L : CpiBufLayout)
    (perc pfl : AccountView) (amount : UInt64) where
  handler : u.cpiHandler = calleeLinkedProgramCpiHandler (accKey s perc) Core.dispatch defaultCpiHandler
  program : isProgInv (accKey s perc) u.mem (L.call.inv u)
  window : AccWindow pfl
  windows : ∀ v ∈ L.views, AccWindow v
  index : Nat
  w : UInt8
  sg : UInt8
  infoPtr : Ptr
  idx : (expectedCpiMetasList L.entries)[index]? = some (expectedCpiMeta pfl w sg)
  found : resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s L.call.infosPtr L.views) (accKey s pfl) =
    some (expectedCpiInfo s infoPtr pfl)
  wnz : w ≠ 0
  committed : cpiModeOf u (L.call.inv u) = .committed
  lenMax : s.readU64 (pfl + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  fit : PflOff.capital.toNat + 8 ≤ (s.readU64 (pfl + ABI.accDataLenOffset)).toNat
  capitalMem : WireAuto.CpiBufAuto.inAccMem (pfl.dataPtr + PflOff.capital) 8
  geometry : CollateralCommitGeometry u.mem (L.call.inv u) pfl
  inputs : ∀ cs, marshalCpiCalleeState (accKey s perc) u.mem (L.call.inv u) = some cs →
    ∃ I : CoreDepositInputs cs,
      I.pfl = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (L.call.inv u)) 1 ∧
      cs.readU64 (I.ix.ptr + 1) = amount

theorem LinkedCoreDepositInputs.credit
    {s u t : SvmState} {L : CpiBufLayout} {perc pfl : AccountView} {amount : UInt64}
    {ix : LeanSVM.ByteSlice} {reserve : Nat}
    (I : LinkedCoreDepositInputs s u L perc pfl amount)
    (spec : CpiForwardSpec s u t L.call perc ix L.entries L.views reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    t.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) + amount ∧
    (t.readU64 (pfl.dataPtr + PflOff.capital)).toNat =
      (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat + amount.toNat := by
  exact linked_core_committed_capital spec I.handler I.program hi I.window I.windows I.idx I.found
    I.wnz I.committed I.lenMax I.fit I.capitalMem I.geometry I.inputs

/-- Receipt validation or initialization as executed before the clock and NAV reads. -/
def depositReceiptBranch (vault receipt depositor : AccountView) (magic : UInt32) : SolanaM Unit := do
  if magic == 0 then
    Percolator.Verify.TypedVaultAmmRewards.pvInitDepositReceipt vault receipt depositor
  else
    SolanaM.require (magic == MAGIC_PVREC) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (dataPtr receipt + PvRecOff.vault) (keyPtr vault)) VErr.vaultMismatch
    SolanaM.require (← pubkeyEq (dataPtr receipt + PvRecOff.owner) (keyPtr depositor)) PErr.ownerMismatch

private theorem receipt_frame {vault receipt depositor : AccountView} {magic : UInt32}
    {s t : SvmState} (valid : SpanValid (dataPtr receipt) PvRecOff.size)
    (h : depositReceiptBranch vault receipt depositor magic s = .ok () t) :
    SymFrame (inSpan (dataPtr receipt) PvRecOff.size) s t ∧ MathSpecs.StackStep s t 0 := by
  unfold depositReceiptBranch at h
  svm_symexec +split h using [Percolator.Verify.TypedVaultAmmRewards.pvInitDepositReceipt]
  all_goals
    refine ⟨by svm_frame_close, ?_⟩
    first
      | exact hstack
      | simpa only [hpost] using MathSpecs.StackStep.refl s 0

private theorem clock_frame {s t : SvmState} {slot : UInt64} (room : 40 ≤ s.stackSp.toNat)
    (h : PercolatorVault.getClockSlot s = .ok slot t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 40 := by
  unfold PercolatorVault.getClockSlot at h
  svm_symexec h
  exact ⟨by svm_frame_close, hstack⟩

private theorem count_pure (vData : Ptr) (pfl : AccountView) (n : UInt64) :
    PureM (pvDepositMktCount vData pfl n) := by
  unfold pvDepositMktCount
  exact SvmPeel.PureOp.pureM

private theorem context_frame {s t : SvmState} {n ctx : UInt64} {perc : AccountView}
    (room : 24 ≤ s.stackSp.toNat)
    (h : Percolator.Verify.TypedVaultAmmRewards.pvNavCtx n perc s = .ok ctx t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 24 ∧
      ctx = s.stackSp - 24 ∧ t.stackSp = ctx ∧
      t.readU64 (ctx + 8) = keyPtr perc ∧ t.readU64 (ctx + 16) = n := by
  unfold Percolator.Verify.TypedVaultAmmRewards.pvNavCtx
    Percolator.Verify.TypedVaultAmmRewards.withNavCtx at h
  svm_symexec +split h
  all_goals
    subst ctx
    refine ⟨by svm_frame_close, hstack, hctx_1, ?_, ?_, ?_⟩
    · rw [hs₄, hs₃, hs₂, hs₁]
      rfl
    · svm_frame_close
    · svm_frame_close

/-- Geometry needed to keep receipt initialization away from the priced vault and portfolio. -/
structure DepositReadLayout (s : SvmState) (vault receipt pfl : AccountView) : Prop where
  receiptValid : SpanValid (dataPtr receipt) PvRecOff.size
  vaultValid : SpanValid vault.dataPtr PvOff.size
  portfolioValid : SpanValid pfl.dataPtr PflOff.size
  receiptVault : spansDisjoint (dataPtr receipt) PvRecOff.size vault.dataPtr PvOff.size
  receiptPortfolio : spansDisjoint (dataPtr receipt) PvRecOff.size pfl.dataPtr PflOff.size
  vaultPortfolio : spansDisjoint vault.dataPtr PvOff.size pfl.dataPtr PflOff.size
  vaultAbove : s.stackSp.toNat ≤ vault.dataPtr.toNat
  portfolioAbove : s.stackSp.toNat ≤ pfl.dataPtr.toNat
  room : 512 ≤ s.stackSp.toNat

private theorem read_field_frame {s t : SvmState} {r sz p len off : Ptr}
    (frame : SymFrame (inSpan r sz) s t) (valid : SpanValid p len)
    (above : s.stackSp.toNat ≤ p.toNat) (fit : off.toNat + 8 ≤ len.toNat)
    (disj : spansDisjoint r sz p len) : t.readU64 (p + off) = s.readU64 (p + off) := by
  obtain ⟨addr, nowrap, _⟩ := valid.field_noWrap fit
  refine frame.readU64_preserved (by omega) (by omega) ?_
  intro x hx hr
  exact not_inSpan_of_spansDisjoint disj (by
    unfold inSpan at hx ⊢
    have eight : (8 : Ptr).toNat = 8 := rfl
    omega) hr

private theorem apply_deposit_capital
    {s0 s t : SvmState} {vault receipt pfl : AccountView} {existing : Bool}
    {slot amount minted total : UInt64}
    (layout : DepositReadLayout s0 vault receipt pfl)
    (below : s.stackSp.toNat ≤ s0.stackSp.toNat)
    (run : pvApplyDepositReceipt receipt.dataPtr vault.dataPtr existing slot amount minted total s =
      .ok () t) :
    t.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) := by
  have hr := layout.receiptValid
  have hv := layout.vaultValid
  have frame : SymFrame
      (fun x => inSpan receipt.dataPtr PvRecOff.size x ∨ inSpan vault.dataPtr PvOff.size x) s t := by
    unfold pvApplyDepositReceipt at run
    svm_symexec +split run using [accruePvReceipt]
    all_goals svm_frame_close
  have field := layout.portfolioValid.field_noWrap (off := PflOff.capital) (w := 8) (by decide)
  refine frame.readU64_preserved ?_ field.2.1 ?_
  · rw [field.1]
    exact Nat.le_trans below (Nat.le_trans layout.portfolioAbove (Nat.le_add_right _ _))
  intro x hx h
  have inside := layout.portfolioValid.inSpan_sub (off := PflOff.capital) (by decide) hx
  exact h.elim (not_inSpan_of_spansDisjoint layout.receiptPortfolio inside)
    (not_inSpan_of_spansDisjoint layout.vaultPortfolio inside)

/-- Initial-state readback used by the pricing and live-oracle branches. -/
def DepositInitialReads (s sC pre navOut aligned : SvmState) (vault pfl perc : AccountView)
    (mCtx nMkts : UInt64) : Prop :=
  navOut.readU64 (pfl.dataPtr + PflOff.totalIm) = s.readU64 (pfl.dataPtr + PflOff.totalIm) ∧
  aligned.readU64 (vault.dataPtr + PvOff.totalShares) =
    s.readU64 (vault.dataPtr + PvOff.totalShares) ∧
  navOut.readU64 (mCtx + 0) = pre.readU64 (mCtx + 0) ∧
  navOut.readU64 (mCtx + 8) = keyPtr perc ∧ navOut.readU64 (mCtx + 16) = nMkts ∧
  sC.readU64 (pfl.dataPtr + PflOff.totalIm) = s.readU64 (pfl.dataPtr + PflOff.totalIm) ∧
  aligned.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) ∧
  aligned.stackSp.toNat ≤ s.stackSp.toNat

/-- The compiled prefix preserves the initially open inventory, supply, and allocated market context. -/
theorem deposit_prefix_preservation
    {s ready sC sM pre navOut aligned : SvmState}
    {vault receipt depositor pfl perc : AccountView} {n nMkts mCtx slot nav : UInt64}
    (layout : DepositReadLayout s vault receipt pfl) (count : nMkts.toNat ≤ 8)
    (hReceipt : depositReceiptBranch vault receipt depositor
      (s.readU32 (dataPtr receipt + PvRecOff.magic)) s = .ok () ready)
    (hClock : PercolatorVault.getClockSlot ready = .ok slot sC)
    (hCount : pvDepositMktCount vault.dataPtr pfl n sC = .ok nMkts sM)
    (hCtx : Percolator.Verify.TypedVaultAmmRewards.pvNavCtx nMkts perc sM = .ok mCtx pre)
    (hNav : loadFreshPvNav vault.dataPtr pfl perc mCtx slot 1 pre = .ok (nav, nav) navOut)
    (hSpot : pvCheckDepositSpotAligned vault.dataPtr pfl perc mCtx false navOut = .ok () aligned) :
    DepositInitialReads s sC pre navOut aligned vault pfl perc mCtx nMkts := by
  obtain ⟨rF, rS⟩ := receipt_frame layout.receiptValid hReceipt
  obtain ⟨cF, cS⟩ := clock_frame (by
    have := rS.1
    have := layout.room
    omega) hClock
  have same : sM = sC := count_pure vault.dataPtr pfl n sC nMkts sM hCount
  subst sM
  obtain ⟨xF, xS, xAddr, xSp, xKey, xCount⟩ := context_frame (by
    have := rS.1
    have := cS.1
    have := layout.room
    omega) hCtx
  obtain ⟨nF, nS⟩ := nav_frame (by
    have := rS.1
    have := cS.1
    have := xS.1
    have := layout.room
    omega) hNav
  have ctxNat : mCtx.toNat + 24 = sC.stackSp.toNat := by
    rw [xAddr, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      have := rS.1
      have := cS.1
      have := layout.room
      change 24 ≤ sC.stackSp.toNat
      omega))]
    have := rS.1
    have := cS.1
    have := layout.room
    change sC.stackSp.toNat - 24 + 24 = sC.stackSp.toNat
    omega
  have word (off : Ptr) (fit : off.toNat + 8 ≤ 24) :
      navOut.readU64 (mCtx + off) = pre.readU64 (mCtx + off) := by
    have limit := UInt64.toNat_lt sC.stackSp
    have add : (mCtx + off).toNat = mCtx.toNat + off.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact nF.readU64_preserved (by
      rw [xSp, add]
      omega) (by omega) (fun _ _ h => h.elim)
  have navCount : navOut.readU64 (mCtx + 16) = nMkts := (word 16 (by decide)).trans xCount
  obtain ⟨aF, aS⟩ := spot_frame (by
    rw [navCount]
    have := rS.1
    have := cS.1
    have := xS.1
    have := nS.1
    have := layout.room
    omega) hSpot
  have before := ((rF.trans_false_right cF).trans_false_right xF).trans_false_right nF
  have after := before.trans_false_right aF
  exact ⟨read_field_frame before layout.portfolioValid layout.portfolioAbove
      (by decide) layout.receiptPortfolio,
    read_field_frame after layout.vaultValid layout.vaultAbove (by decide) layout.receiptVault,
    word 0 (by decide), (word 8 (by decide)).trans xKey, navCount,
    read_field_frame (rF.trans_false_right cF) layout.portfolioValid layout.portfolioAbove
      (by decide) layout.receiptPortfolio,
    read_field_frame after layout.portfolioValid layout.portfolioAbove (by decide) layout.receiptPortfolio,
    after.spLe⟩

private theorem deposit_mint_capital
    {s sC pre navOut aligned sPre sPost : SvmState}
    {vault receipt pfl perc : AccountView} {mCtx nMkts : UInt64}
    {amount shares nav minted total slot : UInt64} {existing : Bool}
    (layout : DepositReadLayout s vault receipt pfl)
    (reads : DepositInitialReads s sC pre navOut aligned vault pfl perc mCtx nMkts)
    (room : 8 ≤ aligned.stackSp.toNat)
    (mint : Math.mulDiv64 amount shares nav aligned = .ok minted sPre)
    (apply : pvApplyDepositReceipt receipt.dataPtr vault.dataPtr existing slot amount minted total sPre =
      .ok () sPost) :
    sPost.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) := by
  have frame := SymFrame.of_mulDiv64 room mint
  have field := layout.portfolioValid.field_noWrap (off := PflOff.capital) (w := 8) (by decide)
  have cap : sPre.readU64 (pfl.dataPtr + PflOff.capital) =
      aligned.readU64 (pfl.dataPtr + PflOff.capital) := by
    refine frame.readU64_preserved ?_ field.2.1 (fun _ _ h => h.elim)
    rw [field.1]
    exact Nat.le_trans reads.2.2.2.2.2.2.2
      (Nat.le_trans layout.portfolioAbove (Nat.le_add_right _ _))
  exact (apply_deposit_capital layout
    (Nat.le_trans frame.spLe reads.2.2.2.2.2.2.2) apply).trans
    (cap.trans reads.2.2.2.2.2.2.1)

/-- An initially open portfolio reaches a nonempty live feed check. -/
theorem initial_open_live_spot
    {s sC pre navOut aligned : SvmState} {vault pfl perc : AccountView} {mCtx nMkts n : UInt64}
    (reads : DepositInitialReads s sC pre navOut aligned vault pfl perc mCtx nMkts)
    (hCount : Percolator.Verify.TypedVaultAmmRewards.PvMktCountSpec pfl n nMkts sC)
    (hSpot : Percolator.Verify.TypedVaultAmmRewards.PvOpenSpotAlignedConcl vault.dataPtr pfl perc mCtx navOut)
    (hOpen : s.readU64 (pfl.dataPtr + PflOff.totalIm) ≠ 0) :
    0 < (navOut.readU64 (mCtx + 16)).toNat ∧
    ∃ (ammCtx feedStart curSlot curTs : UInt64) (sA sB : SvmState),
      pvSkipAccounts (navOut.readU64 (mCtx + 0)) (navOut.readU64 (mCtx + 16)) navOut = .ok ammCtx sA ∧
      readPubkey sA (keyPtr ammCtx) = readPubkey sA (pfl.dataPtr + PflOff.matcherCtx) ∧
      readPubkey sA (ownerPtr ammCtx) = readPubkey sA (vault.dataPtr + PvOff.allowedMatcherProg) ∧
      sA.readU64 (ammCtx + ABI.accDataLenOffset) = OracleAmmMatcher.AmmOff.size ∧
      sA.readU32 (dataPtr ammCtx + 0) = MAGIC_MRET ∧
      nextCursor ammCtx sA = .ok feedStart sA ∧ OracleAdapter.getClockSlotAndTs sA = .ok (curSlot, curTs) sB ∧
      curSlot = sA.slot ∧
      Percolator.Verify.TypedVaultAmmRewards.PvPairsAligned vault.dataPtr (dataPtr ammCtx) perc
        curSlot curTs (navOut.readU64 (mCtx + 16)).toNat
        (navOut.readU64 (mCtx + 0)) feedStart sB := by
  have openAtCount : sC.readU64 (pfl.dataPtr + PflOff.totalIm) ≠ 0 := by
    rw [reads.2.2.2.2.2.1]
    exact hOpen
  obtain ⟨hn, _, hk⟩ := hCount.2 openAtCount
  have positive : 0 < nMkts.toNat := by
    rw [hk]
    have hn' : 13 ≤ n.toNat := UInt64.le_iff_toNat_le.mp hn
    have le : (11 : UInt64) ≤ n := UInt64.le_iff_toNat_le.mpr (by
      change 11 ≤ n.toNat
      omega)
    rw [UInt64.toNat_shiftRight, UInt64.toNat_sub_of_le _ _ le]
    change 0 < (n.toNat - 11) >>> 1
    rw [Nat.shiftRight_eq_div_pow]
    omega
  refine ⟨?_, ?_⟩
  · rw [reads.2.2.2.2.1]
    exact positive
  · exact hSpot (by
      rw [reads.1]
      exact hOpen)

/-- The actual final transfer, including its account table allocation. -/
def depositTransferTail (percProg dex vaultPfl depositor depositorTok mint dexVault tokProg : AccountView)
    (amount : UInt64) : SolanaM Unit := do
  let accs7 ← stackAlloc 56
  storeU64 accs7 0 dex
  storeU64 accs7 8 vaultPfl
  storeU64 accs7 16 depositor
  storeU64 accs7 24 depositorTok
  storeU64 accs7 32 mint
  storeU64 accs7 40 dexVault
  storeU64 accs7 48 tokProg
  cpiVaultTransfer7 percProg accs7 IxOp.depositCollateral amount 0 0 0

section DepositCpiBridge
open LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

private theorem deposit_bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]


def depositEntries (dex pfl owner token mint vault tp : AccountView) : List MetaEntry :=
  [(dex, 1, 0), (pfl, 1, 0), (owner, 0, 1), (token, 1, 0), (mint, 0, 0), (vault, 1, 0), (tp, 0, 0)]

def depositLayout (buf : Ptr) (dex pfl owner token mint vault tp : AccountView) : CpiBufLayout :=
  ⟨buf, buf + 40, buf + 280, depositEntries dex pfl owner token mint vault tp,
    [dex, pfl, owner, token, mint, vault, tp], 0, 0⟩

def depositCpiBody (pp dex pfl owner token mint vault tp : AccountView) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 1208
  (do
    storeU8 (buf + 1120) 0 IxOp.depositCollateral
    storeU64 (buf + 1120) 1 amount)
  writeMetasList (buf + 40) (depositEntries dex pfl owner token mint vault tp)
  writeInfosList (buf + 280) [dex, pfl, owner, token, mint, vault, tp]
  writeInstruction buf pp.keyPtr (buf + 40) 7 (buf + 1120) 9
  let rc ← sysInvokeSignedC buf (buf + 280) 7 0 0
  SolanaM.require (rc == 0) rc

theorem deposit_cpi_body_shape (pp : AccountView) (accs : Ptr) (amount : UInt64) (s : SvmState) :
    cpiVaultTransfer7 pp accs IxOp.depositCollateral amount 0 0 0 0 0 s =
      depositCpiBody pp (s.readU64 (accs + 0)) (s.readU64 (accs + 8)) (s.readU64 (accs + 16))
        (s.readU64 (accs + 24)) (s.readU64 (accs + 32)) (s.readU64 (accs + 40))
        (s.readU64 (accs + 48)) amount s := by
  unfold cpiVaultTransfer7 depositCpiBody
  have load {α : Type} (p off : Ptr) (f : UInt64 → SolanaM α) (s : SvmState) :
      (loadU64 p off >>= f) s = f (s.readU64 (p + off)) s := rfl
  have req (f : Unit → SolanaM Unit) (s : SvmState) :
      (SolanaM.require ((0 : UInt64) ≤ MAX_LEGS) PErr.invalidParams >>= f) s = f () s := rfl
  rw [req, load, load, load, load, load, load, load]
  simp only [show ¬ ((0 : UInt64) > 0) from by decide,
    show ((0 : UInt8) != 0) = false from by decide, Bool.false_eq_true, ↓reduceIte,
    show (7 : UInt64) + 0 = 7 from rfl]
  simp only [depositEntries, writeMetasList, writeInfosList, bind_assoc, pure_bind,
    u64_add_assoc, UInt64.reduceAdd]

theorem deposit_fits {s : SvmState} {buf : Ptr} (bg : CpiScratchBudget s 1208 buf)
    (dex pfl owner token mint vault tp : AccountView) :
    (depositLayout buf dex pfl owner token mint vault tp).Fits buf s.stackSp := by
  have bn : buf.toNat + 1208 = s.stackSp.toNat := by
    have h1 := bg.bNat
    have h2 := bg.room.1
    change buf.toNat = s.stackSp.toNat - (1208 : UInt64).toNat at h1
    have : (1208 : UInt64).toNat = 1208 := rfl
    omega
  have hi := bg.room.2
  have m40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_toNat_noWrap (by
    have : (40 : UInt64).toNat = 40 := rfl
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    omega)
  have m280 : (buf + 280).toNat = buf.toNat + 280 := u64_add_toNat_noWrap (by
    have : (280 : UInt64).toNat = 280 := rfl
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    omega)
  refine ⟨⟨Nat.le_refl _, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hi, Or.inl ?_, Or.inl ?_, Or.inl ?_,
    by simp [depositLayout, depositEntries], by simp [depositLayout, depositEntries]⟩
  all_goals simp only [depositLayout, depositEntries, List.length_cons, List.length_nil, m40, m280]
  all_goals omega

/-- Successful unsigned seven-account CPI exposes its actual staged invocation and final writeback. -/
theorem deposit_body_spec {s t : SvmState}
    {pp dex pfl owner token mint vault tp : AccountView} {amount : UInt64}
    (room : StackRoom s 1208) (nz : (1208 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, pfl, owner, token, mint, vault, tp], inAccMem a 88)
    (run : depositCpiBody pp dex pfl owner token mint vault tp amount s = .ok () t) :
    let L := depositLayout (s.stackSp - 1208) dex pfl owner token mint vault tp
    ∃ u, CpiForwardSpec s u t L.call pp ⟨s.stackSp - 1208 + 1120, 9⟩ L.entries L.views 1208 ∧
      CpiStaging.CfgKept s u ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [IxOp.depositCollateral] ++ u64ToLeBytes amount := by
  intro L
  let buf := s.stackSp - 1208
  have bg : CpiScratchBudget s 1208 buf := CpiScratchBudget.of_room room nz
  obtain ⟨alloc, _, _⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 1208) rfl room nz (rfl : _ = buf)
  obtain ⟨s2, sM, sI, u, op, metas, infos, hdr, wire, scratch, cfg, _, _, _, bytes, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 280) (kd := 1120) pp IxOp.depositCollateral
      amount bg (deposit_fits bg dex pfl owner token mint vault tp) mems rfl rfl rfl
      (by decide) (by simp [L, depositLayout, depositEntries]) (by simp [L, depositLayout]) (by decide)
  change writeMetasList (buf + 40) (depositEntries dex pfl owner token mint vault tp) s2 = .ok () sM at metas
  change writeInfosList (buf + 280) [dex, pfl, owner, token, mint, vault, tp] sM = .ok () sI at infos
  change writeInstruction buf pp.keyPtr (buf + 40) 7 (buf + 1120) 9 sI = .ok () u at hdr
  unfold depositCpiBody at run
  rw [deposit_bind_ok alloc, deposit_bind_ok op, deposit_bind_ok metas,
    deposit_bind_ok infos, deposit_bind_ok hdr] at run
  have sys : CpiStep L.call 0 u t := cpi_require_rc0_elim (err := id) run
  have result := signedCall_of_run sys
  have hSub : buf.toNat = s.stackSp.toNat - 1208 := u64_sub_toNat_noWrap room.1
  have hr := room.1
  refine ⟨u, ⟨wire, result, ?_⟩, cfg, wire.bytes_of_ready_len bytes rfl⟩
  refine ⟨?_, ?_, result.frame.slotEq.trans scratch.slot⟩
  · intro x outside
    have above : s.stackSp.toNat ≤ x.toNat := Nat.le_of_not_gt fun h => outside (Or.inl h)
    have sp : u.stackSp = buf := scratch.sp
    exact (result.frame.mem x fun h => h.elim (fun h => by
      rw [sp] at h
      omega) (fun hw => outside (Or.inr hw))).trans (wire.above x above)
  · have hs := result.frame.stack
    unfold StackStep at hs ⊢
    rw [scratch.sp] at hs
    omega
/-- The compiled transfer tail, including its stack table, supplies the actual committed-call interface. -/
theorem deposit_tail_spec {s t : SvmState}
    {pp dex pfl owner token mint vault tp : AccountView} {amount : UInt64}
    (room : StackRoom s 1264) (nz : (1264 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, pfl, owner, token, mint, vault, tp], inAccMem a 88)
    (run : depositTransferTail pp dex pfl owner token mint vault tp amount s = .ok () t) :
    ∃ table u,
      SymFrame (fun _ => False) s table ∧ StackStep s table 56 ∧
      SplTransport.TailMeta s table ∧ CpiStaging.CfgKept s table ∧
      let L := depositLayout (table.stackSp - 1208) dex pfl owner token mint vault tp
      CpiForwardSpec table u t L.call pp ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views 1208 ∧
      CpiStaging.CfgKept table u ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [IxOp.depositCollateral] ++ u64ToLeBytes amount := by
  unfold depositTransferTail at run
  svm_symexec run
  have t0 : s₈.readU64 (accs7 + 0) = dex := by svm_frame_close
  have t1 : s₈.readU64 (accs7 + 8) = pfl := by svm_frame_close
  have t2 : s₈.readU64 (accs7 + 16) = owner := by svm_frame_close
  have t3 : s₈.readU64 (accs7 + 24) = token := by svm_frame_close
  have t4 : s₈.readU64 (accs7 + 32) = mint := by svm_frame_close
  have t5 : s₈.readU64 (accs7 + 40) = vault := by svm_frame_close
  have t6 : s₈.readU64 (accs7 + 48) = tp := by svm_frame_close
  rw [deposit_cpi_body_shape, t0, t1, t2, t3, t4, t5, t6] at run
  have sp : s₈.stackSp.toNat + 56 = s.stackSp.toNat := by
    have actual : s₈.stackSp = accs7 := by
      simp only [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
      rfl
    rw [actual]
    exact halloc
  have tableRoom : StackRoom s₈ 1208 := by
    have r1 := room.1
    have r2 := room.2
    have hs := hstack.2
    constructor
    · omega
    · omega
  have tableNz : (1208 : UInt64) < s₈.stackSp := by
    apply UInt64.lt_iff_toNat_lt.mpr
    have h := UInt64.lt_iff_toNat_lt.mp nz
    change 1208 < s₈.stackSp.toNat
    change 1264 < s.stackSp.toNat at h
    omega
  obtain ⟨u, spec, cfg, bytes⟩ := deposit_body_spec tableRoom tableNz mems run
  refine ⟨s₈, u, by svm_frame_close, hstack, ?_, ?_, spec, cfg, bytes⟩
  · apply SplTransport.TailMeta.of_plain
    simp only [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    exact ⟨_, _, rfl⟩
  · simp only [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    exact ⟨rfl, rfl, rfl⟩
/-- Address geometry keeping the vault supply outside every forwarded account write window. -/
structure DepositSupplyLayout (s : SvmState) (vData : Ptr) (views : List AccountView) : Prop where
  room : StackRoom s 1264
  nonzero : (1264 : UInt64) < s.stackSp
  headers : ∀ a ∈ views, inAccMem a 88
  word : inAccMem (vData + PvOff.totalShares) 8
  nowrap : ∀ a ∈ views, a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
    MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  outside : ∀ x, inSpan (vData + PvOff.totalShares) 8 x → ¬ CpiCommitted.CpiFoot s views x

/-- A vault supply word outside the forwarded account footprints survives the actual final CPI state. -/
theorem deposit_tail_supply {s t : SvmState}
    {pp dex pfl owner token mint vault tp : AccountView} {amount : UInt64} {vData : Ptr}
    (layout : DepositSupplyLayout s vData [dex, pfl, owner, token, mint, vault, tp])
    (run : depositTransferTail pp dex pfl owner token mint vault tp amount s = .ok () t) :
    t.readU64 (vData + PvOff.totalShares) = s.readU64 (vData + PvOff.totalShares) := by
  obtain ⟨table, u, frame, step, _, _, spec, _, _⟩ :=
    deposit_tail_spec layout.room layout.nonzero layout.headers run
  have hi : table.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans step.2 layout.room.2
  have lengths (a : AccountView) (ha : a ∈ [dex, pfl, owner, token, mint, vault, tp]) :
      table.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := by
    have hdr := WireAuto.CpiBufAuto.inAccMem_hdr_dataLen (layout.headers a ha)
    exact frame.readU64_preserved (Nat.le_trans layout.room.2 hdr.1) (Nat.le_of_lt hdr.2)
      (fun _ _ h => h.elim)
  have finalRead : t.readU64 (vData + PvOff.totalShares) = table.readU64 (vData + PvOff.totalShares) := by
    refine readU64_eq_of_memEqRange (Nat.le_of_lt layout.word.2) fun x hx => ?_
    refine CpiCommitted.preserve_outside_cpiFoot spec.wire spec.frame hi
      (Nat.le_trans layout.word.1 hx.1) layout.headers (fun a ha => ?_) ?_
    · rw [lengths a ha]
      exact layout.nowrap a ha
    · intro ⟨a, ha, low, high⟩
      apply layout.outside x hx
      refine ⟨a, ha, low, ?_⟩
      rwa [lengths a ha] at high
  refine finalRead.trans (frame.readU64_preserved ?_ (Nat.le_of_lt layout.word.2) (fun _ _ h => h.elim))
  exact Nat.le_trans layout.room.2 layout.word.1
/-- Capital credit composed through the real table allocation and committed linked call. -/
theorem deposit_tail_capital {s0 s t : SvmState} {H K : Prop}
    {pp dex pfl owner token mint vault tp : AccountView} {amount : UInt64} {vData : Ptr}
    (layout : DepositSupplyLayout s vData [dex, pfl, owner, token, mint, vault, tp])
    (run : depositTransferTail pp dex pfl owner token mint vault tp amount s = .ok () t)
    (preserved : H → K → s.readU64 (pfl.dataPtr + PflOff.capital) =
      s0.readU64 (pfl.dataPtr + PflOff.capital)) :
    ∃ table u,
      let L := depositLayout (table.stackSp - 1208) dex pfl owner token mint vault tp
      CpiForwardSpec table u t L.call pp ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views 1208 ∧
      (LinkedCoreDepositInputs table u L pp pfl amount → H → K →
        t.readU64 (pfl.dataPtr + PflOff.capital) = s0.readU64 (pfl.dataPtr + PflOff.capital) + amount ∧
        (t.readU64 (pfl.dataPtr + PflOff.capital)).toNat =
          (s0.readU64 (pfl.dataPtr + PflOff.capital)).toNat + amount.toNat) := by
  obtain ⟨table, u, frame, step, _, _, spec, _, _⟩ :=
    deposit_tail_spec layout.room layout.nonzero layout.headers run
  refine ⟨table, u, spec, fun I hH hK => ?_⟩
  have credit := I.credit spec (Nat.le_trans step.2 layout.room.2)
  have before : table.readU64 (pfl.dataPtr + PflOff.capital) =
      s.readU64 (pfl.dataPtr + PflOff.capital) :=
    frame.readU64_preserved (Nat.le_trans layout.room.2 I.capitalMem.1)
      (Nat.le_of_lt I.capitalMem.2) (fun _ _ h => h.elim)
  rw [before, preserved hH hK] at credit
  exact credit

end DepositCpiBridge

/-- Composed spot-aligned no-dilution bounds for a successful compiled deposit.
    `amount` and `totSh` are the words the handler loads. On the pre-existing
    share arm, `mintSh` is the `mulDiv64` result and `newTotSh = totSh + mintSh`.
    `sPost.readU64 totalShares = newTotSh` after `pvApplyDepositReceipt` when the
    receipt and vault spans are valid and disjoint. The same supply reads back from `s1`
    when `DepositSupplyLayout` excludes the vault word from the CPI write windows.
    The actual staged linked-Core inputs additionally yield capital credit from `s` to `s1`. -/
theorem handleDepositVault_spot_no_dilution
    {input : Ptr} {s s1 : SvmState}
    (h : handleDepositVault input s = .ok () s1) :
    handleDepositVault input s = .ok () s1 ∧
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId receipt : Ptr)
      (vaultPfl percProg depositor depositorTok dex mint dexVault tokProg : AccountView)
      (mCtx : Ptr) (nMkts curSlot navDep : UInt64)
      (ready sC sM pre navOut aligned : SvmState) (amount totSh : UInt64),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
      vault.nextCursor s = .ok receipt s ∧
      nextCursor receipt s = .ok depositor s ∧
      nextCursor depositor s = .ok depositorTok s ∧
      nextCursor depositorTok s = .ok dex s ∧
      nextCursor dex s = .ok vaultPfl s ∧
      nextCursor vaultPfl s = .ok mint s ∧
      nextCursor mint s = .ok dexVault s ∧
      nextCursor dexVault s = .ok tokProg s ∧
      nextCursor tokProg s = .ok percProg s ∧
      depositReceiptBranch vault receipt depositor
        (s.readU32 (dataPtr receipt + PvRecOff.magic)) s = .ok () ready ∧
      PercolatorVault.getClockSlot ready = .ok curSlot sC ∧
      pvDepositMktCount vault.dataPtr vaultPfl n sC = .ok nMkts sM ∧
      Percolator.Verify.TypedVaultAmmRewards.PvMktCountSpec vaultPfl n nMkts sC ∧
      Percolator.Verify.TypedVaultAmmRewards.pvNavCtx nMkts percProg sM = .ok mCtx pre ∧
      loadFreshPvNav vault.dataPtr vaultPfl percProg mCtx curSlot 1 pre =
        .ok (navDep, navDep) navOut ∧
      pvCheckDepositSpotAligned vault.dataPtr vaultPfl percProg mCtx false navOut =
        .ok () aligned ∧
      Percolator.Verify.TypedVaultAmmRewards.PvOpenSpotAlignedConcl
        vault.dataPtr vaultPfl percProg mCtx navOut ∧
      (DepositReadLayout s vault receipt vaultPfl → nMkts.toNat ≤ 8 →
        DepositInitialReads s sC pre navOut aligned vault vaultPfl percProg mCtx nMkts) ∧
      amount = s.readU64 (ix.ptr + 1) ∧
      totSh = aligned.readU64 (vault.dataPtr + PvOff.totalShares) ∧
      (8 ≤ aligned.stackSp.toNat →
        ∃ (mintSh newTotSh : UInt64) (sPre sPost : SvmState),
          pvApplyDepositReceipt (dataPtr receipt) vault.dataPtr
            (s.readU32 (dataPtr receipt + PvRecOff.magic) != 0) curSlot amount
            mintSh newTotSh sPre = .ok () sPost ∧
          depositTransferTail percProg dex vaultPfl depositor depositorTok mint dexVault tokProg
            amount sPost = .ok () s1 ∧
          (DepositReadLayout s vault receipt vaultPfl → nMkts.toNat ≤ 8 →
            sPost.readU64 (vaultPfl.dataPtr + PflOff.capital) =
              s.readU64 (vaultPfl.dataPtr + PflOff.capital)) ∧
          (SpanValid (dataPtr receipt) PvRecOff.size →
            SpanValid vault.dataPtr PvOff.size →
            spansDisjoint (dataPtr receipt) PvRecOff.size vault.dataPtr PvOff.size →
            sPost.readU64 (vault.dataPtr + PvOff.totalShares) = newTotSh ∧
            (DepositSupplyLayout sPost vault.dataPtr
              [dex, vaultPfl, depositor, depositorTok, mint, dexVault, tokProg] →
              s1.readU64 (vault.dataPtr + PvOff.totalShares) = newTotSh ∧
              ∃ table u,
                let L := depositLayout (table.stackSp - 1208)
                  dex vaultPfl depositor depositorTok mint dexVault tokProg
                CpiForwardSpec table u s1 L.call percProg
                  ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views 1208 ∧
                (LinkedCoreDepositInputs table u L percProg vaultPfl amount →
                  DepositReadLayout s vault receipt vaultPfl → nMkts.toNat ≤ 8 →
                  s1.readU64 (vaultPfl.dataPtr + PflOff.capital) =
                    s.readU64 (vaultPfl.dataPtr + PflOff.capital) + amount ∧
                  (s1.readU64 (vaultPfl.dataPtr + PflOff.capital)).toNat =
                    (s.readU64 (vaultPfl.dataPtr + PflOff.capital)).toNat + amount.toNat))) ∧
          (totSh ≠ 0 →
            Math.mulDiv64 amount totSh navDep aligned = .ok mintSh sPre ∧
            mintSh.toNat = amount.toNat * totSh.toNat / navDep.toNat ∧
            newTotSh.toNat = totSh.toNat + mintSh.toNat ∧
            mintSh.toNat * navDep.toNat ≤ amount.toNat * totSh.toNat ∧
            totSh.toNat * (navDep.toNat + amount.toNat) ≥
              (totSh.toNat + mintSh.toNat) * navDep.toNat ∧
            mintSh.toNat * (navDep.toNat + amount.toNat) ≤
              amount.toNat * (totSh.toNat + mintSh.toNat) ∧
            mintSh.toNat * (navDep.toNat + amount.toNat) /
              (totSh.toNat + mintSh.toNat) ≤ amount.toNat)) := by
  refine ⟨h, ?_⟩
  unfold handleDepositVault at h
  svm_symexec h using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  split at h
  all_goals rename_i existing
  all_goals first
    | have _fresh := beq_iff_eq.mp existing
      iterate 5 rw [← bind_assoc] at h
      obtain ⟨⟨⟩, ready, hInit, h⟩ := step_bind h
      have hReceipt : depositReceiptBranch vault receipt depositor
          (s.readU32 (dataPtr receipt + PvRecOff.magic)) s = .ok () ready := by
        simpa only [depositReceiptBranch, existing, ↓reduceIte,
          Percolator.Verify.TypedVaultAmmRewards.pvInitDepositReceipt, bind_assoc] using hInit
    | svm_symexec h
      have hReceipt : depositReceiptBranch vault receipt depositor
          (s.readU32 (dataPtr receipt + PvRecOff.magic)) s = .ok () s := by
        simp only [depositReceiptBranch, existing, Bool.false_eq_true, ↓reduceIte]
        simp [bind_ok_iff, require_ok_iff, pubkeyEq_ok_iff, hreq_22, hreq_23, hreq_24]
      let ready := s
  all_goals
    obtain ⟨minOut, hOpt, h⟩ := (do_bind_pure_ok_iff (by
      simp only [OracleAmmMatcher.ammOptIxU64, SvmPeel.PureOp.pureM]) ..).mp h
    obtain ⟨curSlot, sC, hClk, h⟩ := step_bind h
    obtain ⟨nMkts, sM, hCnt, h⟩ := step_bind h
    obtain ⟨mCtx, pre, hCtx, h⟩ :=
      Percolator.Verify.TypedVaultAmmRewards.navCtx_bind (n := nMkts) (perc := percProg) h
    obtain ⟨⟨totCap, navDep⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, aligned, hAl, h2⟩ := (bind_ok_iff ..).mp h
    replace h := h2
    clear h2
    svm_symexec h
    have hnav : navDep = totCap := by assumption
    subst hnav
    refine ⟨n, vault, ix, progId, receipt, vaultPfl, percProg, depositor, depositorTok,
      dex, mint, dexVault, tokProg,
      mCtx, nMkts, curSlot, navDep,
      ready, sC, sM, pre, navOut, aligned, s.readU64 (ix.ptr + 1),
      aligned.readU64 (vault.dataPtr + PvOff.totalShares),
      hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5,
      hcursor_6, hcursor_7, hcursor_8, hReceipt, hClk, hCnt,
      Percolator.Verify.TypedVaultAmmRewards.compiled_pvDepositMktCount_spec hCnt, hCtx, hNav, hAl,
      Percolator.Verify.TypedVaultAmmRewards.compiled_pvCheckDepositSpotAligned_spec hAl,
      fun lay count => deposit_prefix_preservation lay count hReceipt hClk hCnt hCtx hNav hAl,
      rfl, rfl, ?_⟩
    intro hroom
    svm_symexec +split h
  all_goals
    obtain ⟨_, sPost, hApp, hTail⟩ := (bind_ok_iff ..).mp h
    first
      | have keep : DepositReadLayout s vault receipt vaultPfl → nMkts.toNat ≤ 8 →
            sPost.readU64 (dataPtr vaultPfl + PflOff.capital) =
              s.readU64 (dataPtr vaultPfl + PflOff.capital) := by
          intro lay count
          have reads := deposit_prefix_preservation lay count hReceipt hClk hCnt hCtx hNav hAl
          exact (apply_deposit_capital lay reads.2.2.2.2.2.2.2 hApp).trans reads.2.2.2.2.2.2.1
        refine ⟨s.readU64 (ix.ptr + 1) - DEAD_PV_SHARES,
          navDep + s.readU64 (ix.ptr + 1), aligned, sPost, hApp, hTail, keep,
          fun hr hv hd => ⟨share_word hr hv hd hApp,
            fun layout => ⟨(deposit_tail_supply (pp := percProg) (t := s1)
              (amount := s.readU64 (ix.ptr + 1)) layout hTail).trans (share_word hr hv hd hApp),
              deposit_tail_capital layout hTail keep⟩⟩, ?_⟩
        intro hne
        first
          | exact absurd hc hne
          | exact absurd hc_1 hne
          | exact absurd (beq_iff_eq.mp hc) hne
          | exact absurd (beq_iff_eq.mp hc_1) hne
      | have keep : DepositReadLayout s vault receipt vaultPfl → nMkts.toNat ≤ 8 →
            sPost.readU64 (dataPtr vaultPfl + PflOff.capital) =
              s.readU64 (dataPtr vaultPfl + PflOff.capital) := by
          intro lay count
          have reads := deposit_prefix_preservation lay count hReceipt hClk hCnt hCtx hNav hAl
          exact deposit_mint_capital lay reads hroom hmulDiv hApp
        refine ⟨m, aligned.readU64 (vault.dataPtr + PvOff.totalShares) + m, aligned₁, sPost,
          hApp, hTail, keep, fun hr hv hd => ⟨share_word hr hv hd hApp,
            fun layout => ⟨(deposit_tail_supply (pp := percProg) (t := s1)
              (amount := s.readU64 (ix.ptr + 1)) layout hTail).trans (share_word hr hv hd hApp),
              deposit_tail_capital layout hTail keep⟩⟩, ?_⟩
        intro hne
        have hquot := hmulDiv_2
        have hS := ne_zero_toNat hne
        have hN := hmulDiv_1
        have hSum := toNat_add_lt _ _ hadd_1
        have hb := deposit_pool_bounds (s.readU64 (ix.ptr + 1)).toNat
          (aligned.readU64 (vault.dataPtr + PvOff.totalShares)).toNat navDep.toNat m.toNat hS hN hquot
        exact ⟨hmulDiv, hquot, hSum, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩

/-- Opcode 2 of the compiled dispatcher inherits the deposit no-dilution bounds. -/
theorem dispatch_spot_no_dilution
    {input : Ptr} {s s1 : SvmState}
    {n : UInt64} {vault : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (hOp : s.readU8 (ix.ptr + 0) = 2)
    (h : PercolatorVault.dispatch input s = .ok () s1) :
    handleDepositVault input s = .ok () s1 ∧
    ∃ (n' : UInt64) (vault' : AccountView) (ix' : LeanSVM.ByteSlice) (progId' receipt : Ptr)
      (vaultPfl percProg depositor depositorTok dex mint dexVault tokProg : AccountView)
      (mCtx : Ptr) (nMkts curSlot navDep : UInt64)
      (ready sC sM pre navOut aligned : SvmState) (amount totSh : UInt64),
      Input.parseIxOnly input s = .ok (n', vault', ix', progId') s ∧
      vault'.nextCursor s = .ok receipt s ∧
      nextCursor receipt s = .ok depositor s ∧
      nextCursor depositor s = .ok depositorTok s ∧
      nextCursor depositorTok s = .ok dex s ∧
      nextCursor dex s = .ok vaultPfl s ∧
      nextCursor vaultPfl s = .ok mint s ∧
      nextCursor mint s = .ok dexVault s ∧
      nextCursor dexVault s = .ok tokProg s ∧
      nextCursor tokProg s = .ok percProg s ∧
      (depositReceiptBranch vault' receipt depositor
        (s.readU32 (dataPtr receipt + PvRecOff.magic)) s = .ok () ready ∧
        PercolatorVault.getClockSlot ready = .ok curSlot sC ∧
        pvDepositMktCount vault'.dataPtr vaultPfl n' sC = .ok nMkts sM ∧
        Percolator.Verify.TypedVaultAmmRewards.PvMktCountSpec vaultPfl n' nMkts sC ∧
        Percolator.Verify.TypedVaultAmmRewards.pvNavCtx nMkts percProg sM = .ok mCtx pre ∧
        loadFreshPvNav vault'.dataPtr vaultPfl percProg mCtx curSlot 1 pre =
          .ok (navDep, navDep) navOut ∧
        pvCheckDepositSpotAligned vault'.dataPtr vaultPfl percProg mCtx false navOut =
          .ok () aligned ∧
        Percolator.Verify.TypedVaultAmmRewards.PvOpenSpotAlignedConcl
          vault'.dataPtr vaultPfl percProg mCtx navOut ∧
        (DepositReadLayout s vault' receipt vaultPfl → nMkts.toNat ≤ 8 →
          DepositInitialReads s sC pre navOut aligned vault' vaultPfl percProg mCtx nMkts) ∧
        amount = s.readU64 (ix'.ptr + 1) ∧
        totSh = aligned.readU64 (vault'.dataPtr + PvOff.totalShares) ∧
        (8 ≤ aligned.stackSp.toNat →
          ∃ (mintSh newTotSh : UInt64) (sPre sPost : SvmState),
            pvApplyDepositReceipt (dataPtr receipt) vault'.dataPtr
              (s.readU32 (dataPtr receipt + PvRecOff.magic) != 0) curSlot amount
              mintSh newTotSh sPre = .ok () sPost ∧
          depositTransferTail percProg dex vaultPfl depositor depositorTok mint dexVault tokProg
            amount sPost = .ok () s1 ∧
            (DepositReadLayout s vault' receipt vaultPfl → nMkts.toNat ≤ 8 →
              sPost.readU64 (vaultPfl.dataPtr + PflOff.capital) =
                s.readU64 (vaultPfl.dataPtr + PflOff.capital)) ∧
            (SpanValid (dataPtr receipt) PvRecOff.size →
              SpanValid vault'.dataPtr PvOff.size →
              spansDisjoint (dataPtr receipt) PvRecOff.size vault'.dataPtr PvOff.size →
              sPost.readU64 (vault'.dataPtr + PvOff.totalShares) = newTotSh ∧
              (DepositSupplyLayout sPost vault'.dataPtr
                [dex, vaultPfl, depositor, depositorTok, mint, dexVault, tokProg] →
                s1.readU64 (vault'.dataPtr + PvOff.totalShares) = newTotSh ∧
                ∃ table u,
                  let L := depositLayout (table.stackSp - 1208)
                    dex vaultPfl depositor depositorTok mint dexVault tokProg
                  CpiForwardSpec table u s1 L.call percProg
                    ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views 1208 ∧
                  (LinkedCoreDepositInputs table u L percProg vaultPfl amount →
                    DepositReadLayout s vault' receipt vaultPfl → nMkts.toNat ≤ 8 →
                    s1.readU64 (vaultPfl.dataPtr + PflOff.capital) =
                      s.readU64 (vaultPfl.dataPtr + PflOff.capital) + amount ∧
                    (s1.readU64 (vaultPfl.dataPtr + PflOff.capital)).toNat =
                      (s.readU64 (vaultPfl.dataPtr + PflOff.capital)).toNat + amount.toNat))) ∧
            (totSh ≠ 0 →
              Math.mulDiv64 amount totSh navDep aligned = .ok mintSh sPre ∧
              mintSh.toNat = amount.toNat * totSh.toNat / navDep.toNat ∧
              newTotSh.toNat = totSh.toNat + mintSh.toNat ∧
              mintSh.toNat * navDep.toNat ≤ amount.toNat * totSh.toNat ∧
              totSh.toNat * (navDep.toNat + amount.toNat) ≥
                (totSh.toNat + mintSh.toNat) * navDep.toNat ∧
              mintSh.toNat * (navDep.toNat + amount.toNat) ≤
                amount.toNat * (totSh.toNat + mintSh.toNat) ∧
              mintSh.toNat * (navDep.toNat + amount.toNat) /
                (totSh.toNat + mintSh.toNat) ≤ amount.toNat))) := by
  have hRun := dispatch_op2_is_handleDepositVault hParse hOp h
  obtain ⟨hOk, n', vault', ix', progId', receipt, vaultPfl, percProg, depositor, depositorTok,
      dex, mint, dexVault, tokProg,
      mCtx, nMkts, curSlot, navDep,
      ready, sC, sM, pre, navOut, aligned, amount, totSh, hparse, hcursor,
      h1, h2, h3, h4, h5, h6, h7, h8, hReceipt, hClk, hCnt, hSpec, hCtx, hNav, hAl,
      hSpot, hPres, hAmt, hSh, hMint⟩ := handleDepositVault_spot_no_dilution hRun
  exact ⟨hOk, n', vault', ix', progId', receipt, vaultPfl, percProg, depositor, depositorTok,
    dex, mint, dexVault, tokProg,
    mCtx, nMkts, curSlot, navDep,
    ready, sC, sM, pre, navOut, aligned, amount, totSh, hparse, hcursor,
    h1, h2, h3, h4, h5, h6, h7, h8, hReceipt, hClk, hCnt, hSpec, hCtx, hNav, hAl,
    hSpot, hPres, hAmt, hSh, hMint⟩

private def witU32cells (off : Nat) (v : UInt32) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8),
   (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8)]

private def witU64cells (off : Nat) (v : UInt64) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8),
   (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8),
   (off + 4, (v >>> 32).toUInt8), (off + 5, (v >>> 40).toUInt8),
   (off + 6, (v >>> 48).toUInt8), (off + 7, (v >>> 56).toUInt8)]

private def witPubkeyCells (off : Nat) (k : Pubkey) : List (Nat × UInt8) :=
  witU64cells off k.w0 ++ witU64cells (off + 8) k.w1 ++
    witU64cells (off + 16) k.w2 ++ witU64cells (off + 24) k.w3

private def witBytes (n : Nat) (cells : List (Nat × UInt8)) : ByteArray :=
  ⟨((List.range n).map fun k => (cells.lookup k).getD 0).toArray⟩

private def witProgId : Pubkey := ⟨200, 0, 0, 0⟩

private def witVaultKey : Pubkey := ⟨1, 0, 0, 0⟩

private def witRecKey : Pubkey := ⟨2, 0, 0, 0⟩

private def witDepKey : Pubkey := ⟨3, 0, 0, 0⟩

private def witDepTokKey : Pubkey := ⟨4, 0, 0, 0⟩

private def witDexKey : Pubkey := ⟨5, 0, 0, 0⟩

private def witPflKey : Pubkey := ⟨6, 0, 0, 0⟩

private def witMintKey : Pubkey := ⟨7, 0, 0, 0⟩

private def witDexVaultKey : Pubkey := ⟨8, 0, 0, 0⟩

private def witPercKey : Pubkey := ⟨201, 0, 0, 0⟩

private def witMktKey : Pubkey := ⟨9, 0, 0, 0⟩

private def witAmmKey : Pubkey := ⟨10, 0, 0, 0⟩

private def witFeedKey : Pubkey := ⟨11, 0, 0, 0⟩

private def witMatcherKey : Pubkey := ⟨202, 0, 0, 0⟩

private def witFeedOwner : Pubkey := ⟨203, 0, 0, 0⟩

private def witFeedId : Pubkey := ⟨12, 0, 0, 0⟩

private def witVaultData : ByteArray :=
  witBytes 304 (
    witU32cells PvOff.magic.toNat MAGIC_PVAULT ++
    witPubkeyCells PvOff.percProg.toNat witPercKey ++
    witPubkeyCells PvOff.dex.toNat witDexKey ++
    witPubkeyCells PvOff.allowedMatcherProg.toNat witMatcherKey ++
    witPubkeyCells PvOff.vaultPortfolio.toNat witPflKey ++
    witU64cells PvOff.totalShares.toNat 1000 ++
    witU64cells PvOff.totalDeposited.toNat 1000)

private def witRecData : ByteArray :=
  witBytes 152 (
    witU32cells PvRecOff.magic.toNat MAGIC_PVREC ++
    witPubkeyCells PvRecOff.vault.toNat witVaultKey ++
    witPubkeyCells PvRecOff.owner.toNat witDepKey ++
    witU64cells PvRecOff.shares.toNat 1000 ++
    witU64cells PvRecOff.lastDepositSlot.toNat 100 ++
    witU64cells PvRecOff.startSlot.toNat 100 ++
    witU64cells PvRecOff.minShares.toNat 1000 ++
    witU64cells PvRecOff.lastAccrualSlot.toNat 100)

private def witPflData : ByteArray :=
  witBytes 976 (
    witU32cells PflOff.magic.toNat MAGIC_PORTFOLIO ++
    witU64cells PflOff.capital.toNat 1000 ++
    witPubkeyCells PflOff.dex.toNat witDexKey ++
    witPubkeyCells PflOff.matcherCtx.toNat witAmmKey ++
    witU64cells PflOff.totalIm.toNat 1 ++
    [(4, 1), (144, 1), (145, SIDE_LONG), (147, 1)] ++
    witPubkeyCells 160 witMktKey ++
    witU64cells 192 1_000_000 ++
    witU64cells 200 K_ZERO ++
    witU64cells 224 1 ++
    witU64cells 232 100)

private def witMktData : ByteArray :=
  witBytes 464 (
    witU32cells MktOff.magic.toNat MAGIC_MARKET ++
    [(MktOff.status.toNat, STATUS_ACTIVE)] ++
    witPubkeyCells MktOff.dex.toNat witDexKey ++
    witU64cells MktOff.kLong.toNat K_ZERO ++
    witU64cells MktOff.oiLong.toNat 1_000_000 ++
    witU64cells MktOff.rawBasisLong.toNat 1_000_000 ++
    witU64cells MktOff.markPrice.toNat 1_000_000 ++
    witU64cells MktOff.lastOracleSlot.toNat 100)

private def witAmmData : ByteArray :=
  witBytes 1856 (
    witU32cells 0 MAGIC_MRET ++
    [(169, 1), (384, OracleAdapter.FEED_PYTH_V2), (385, 1)] ++
    witPubkeyCells 80 witPflKey ++
    witPubkeyCells 112 witDexKey ++
    witPubkeyCells 272 witPercKey ++
    witPubkeyCells 424 witFeedKey ++
    witPubkeyCells 456 witFeedOwner ++
    witPubkeyCells 488 witFeedId)

private def witFeedData : ByteArray :=
  witBytes 133 (
    witU64cells 0 OracleAdapter.DISC_PYTH_V2 ++ [(40, 1)] ++
    witPubkeyCells 41 witFeedId ++
    witU64cells 73 1_000_000 ++
    witU32cells 89 (0 - 6) ++
    witU64cells 125 100)

private def witDexData : ByteArray :=
  witBytes 136 (
    witU32cells 0 MAGIC_DEX ++
    witPubkeyCells 8 witMintKey ++
    witPubkeyCells 40 witDexVaultKey ++
    witU64cells 88 1000 ++ witU64cells 96 1000)

private def witTokenData (owner : Pubkey) : ByteArray :=
  witBytes 165 (
    witPubkeyCells 0 witMintKey ++ witPubkeyCells 32 owner ++
    witU64cells 64 1000 ++ [(108, 1)])

private def witMintData : ByteArray := witBytes 82 [(45, 1)]

private def witIxData : ByteArray :=
  witBytes 9 ([(0, 2)] ++ witU64cells 1 1000)

private def witAcct (k owner : Pubkey) (data : ByteArray) : ChainAcct :=
  { key := k, owner := owner, lamports := 1, data := data, executable := false }

private def witEmptyAcct (k owner : Pubkey) : ChainAcct :=
  witAcct k owner ByteArray.empty

private def witAccounts : List ChainAcct :=
  [witAcct witVaultKey witProgId witVaultData,
   witAcct witRecKey witProgId witRecData,
   witEmptyAcct witDepKey systemProgId,
   witAcct witDepTokKey splTokenProgId (witTokenData witDepKey),
   witAcct witDexKey witPercKey witDexData,
   witAcct witPflKey witPercKey witPflData,
   witAcct witMintKey splTokenProgId witMintData,
   witAcct witDexVaultKey splTokenProgId (witTokenData witDexVaultKey),
   witEmptyAcct splTokenProgId systemProgId,
   witEmptyAcct witPercKey systemProgId,
   witAcct witMktKey witPercKey witMktData,
   witAcct witAmmKey witMatcherKey witAmmData,
   witAcct witFeedKey witFeedOwner witFeedData]

private def witChain : Chain :=
  { slot := 100
    accts := fun k => witAccounts.find? (fun a => a.key == k)
    keysConsistent := fun k a h => by
      have hk : (a.key == k) = true := List.find?_some (p := fun b : ChainAcct => b.key == k) h
      exact beq_iff_eq.mp hk }

private def witMetas : List TxAccMeta :=
  [⟨witVaultKey, true⟩, ⟨witRecKey, true⟩, ⟨witDepKey, false⟩, ⟨witDepTokKey, true⟩,
   ⟨witDexKey, true⟩, ⟨witPflKey, true⟩, ⟨witMintKey, false⟩, ⟨witDexVaultKey, true⟩,
   ⟨splTokenProgId, false⟩, ⟨witPercKey, false⟩,
   ⟨witMktKey, false⟩, ⟨witAmmKey, false⟩, ⟨witFeedKey, false⟩]

private def witSigners : List Pubkey := [witDepKey]

private def witCpiHandler : VerifyCpiHandler :=
  calleeLinkedProgramCpiHandler witPercKey Percolator.Core.dispatch defaultCpiHandler

private def witState : SvmState :=
  { serializeTxWithCpi witChain witMetas witSigners witIxData witProgId witCpiHandler with
    linkedCalleeProgs := [pubkeyToBytes witPercKey] }

private def witSpecs : List SerializedAccSpec :=
  txAccSpecs witChain witMetas witSigners

private def witPflDataPtr : Ptr :=
  accPtr ACC_MEM_LO witSpecs 5 + ABI.accDataOffset

/-- The open fixture reaches the live spot check with one market and a pinned Pyth feed.
    This checks the pricing prefix. Final linked-Core credit requires a separate CPI composition proof. -/
theorem open_vault_live_spot_witness :
    witState.readU64 (witPflDataPtr + PflOff.totalIm) = 1 ∧
    (match (do
      let perc : AccountView := accPtr ACC_MEM_LO witSpecs 9
      let pfl : AccountView := accPtr ACC_MEM_LO witSpecs 5
      let vault : AccountView := accPtr ACC_MEM_LO witSpecs 0
      let ctx ← Percolator.Verify.TypedVaultAmmRewards.pvNavCtx 1 perc
      let nav ← loadFreshPvNav vault.dataPtr pfl perc ctx 100 1
      pvCheckDepositSpotAligned vault.dataPtr pfl perc ctx
      pure nav) witState with
     | .ok nav _ => decide (nav = (1000, 1000))
     | .err _ _ => false) = true := by
  decide +kernel

end Percolator.Verify.TypedVaultDepositNoDilution

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultDepositNoDilution."
