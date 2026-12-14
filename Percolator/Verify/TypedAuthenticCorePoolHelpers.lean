import Percolator.Verify.TypedAuthenticCorePoolFrame
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.TypedStruct

/-!
Helper lemmas for compiled Core pool handlers on any `ValidSerializedInput cs ACC_MEM_LO specs 9`:
`Core.dispatch` routing, `VaultTransferAccs.unpack` elimination, slot-0/slot-1 geometry,
three-write readback preservation, and common header peeling.
-/
namespace Percolator.Verify.TypedAuthenticCorePoolHelpers

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open LeanSVM.Verify.PeelFrameAuto Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedAuthenticCorePoolFrame

private theorem parseIxOnly_valid {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) :
    Input.parseIxOnly ACC_MEM_LO cs = .ok (UInt64.ofNat specs.length, accPtr ACC_MEM_LO specs 0,
      ⟨afterAccsPtr ACC_MEM_LO specs + 8, ixLen⟩, afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) cs := by
  unfold Input.parseIxOnly Input.numAccounts rawLoadU64
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
  have hSk := hv.skipAccounts_valid 0 (Nat.zero_le _)
  have hO0 : accOffsetNat specs 0 = 0 := by
    cases specs with
    | nil => rfl
    | cons _ _ => rfl
  have hP0 : accPtr ACC_MEM_LO specs 0 = Input.firstAccount ACC_MEM_LO := by
    simp [accPtr, hO0, Input.firstAccount]
  rw [Nat.sub_zero, hP0] at hSk
  rw [hv.numAccsEq, hSk]
  dsimp only
  rw [hv.ixLenEq, hP0]

/-- Route `Core.dispatch` on a 9-byte `ValidSerializedInput` to the matching pool handler. -/
theorem dispatch_pool_op {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hRun : Core.dispatch ACC_MEM_LO cs = .ok () cs') :
    (cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.depositInsurance →
      handleDepositInsurance ACC_MEM_LO cs = .ok () cs') ∧
    (cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.depositBuffer →
      handleDepositBuffer ACC_MEM_LO cs = .ok () cs') ∧
    (cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.withdrawInsurance →
      handleWithdrawInsurance ACC_MEM_LO cs = .ok () cs') ∧
    (cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.withdrawBuffer →
      handleWithdrawBuffer ACC_MEM_LO cs = .ok () cs') := by
  unfold Core.dispatch at hRun
  svm_symexec hRun
  cases (parseIxOnly_valid hv).symm.trans hparse
  simp only [u64_add_0] at hRun
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hEq : cs.readU8 (afterAccsPtr ACC_MEM_LO specs + 8) = 8 := h
    rw [hEq] at hRun
    simpa [IxOp.initDex, IxOp.createMarket, IxOp.updateOracle, IxOp.initPortfolio,
      IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance] using hRun
  · have hEq : cs.readU8 (afterAccsPtr ACC_MEM_LO specs + 8) = 24 := h
    rw [hEq] at hRun
    simpa [IxOp.initDex, IxOp.createMarket, IxOp.updateOracle, IxOp.initPortfolio,
      IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance, IxOp.withdrawInsurance,
      IxOp.refreshLeg, IxOp.trade, IxOp.liquidate, IxOp.clearDeadLeg, IxOp.startWindDown, IxOp.resolveMarket,
      IxOp.claimResolved, IxOp.closeAccount, IxOp.claimReward, IxOp.setPortfolioMatcher, IxOp.tradeWithMatcher,
      IxOp.depositBuffer] using hRun
  · have hEq : cs.readU8 (afterAccsPtr ACC_MEM_LO specs + 8) = 9 := h
    rw [hEq] at hRun
    simpa [IxOp.initDex, IxOp.createMarket, IxOp.updateOracle, IxOp.initPortfolio,
      IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance, IxOp.withdrawInsurance] using hRun
  · have hEq : cs.readU8 (afterAccsPtr ACC_MEM_LO specs + 8) = 25 := h
    rw [hEq] at hRun
    simpa [IxOp.initDex, IxOp.createMarket, IxOp.updateOracle, IxOp.initPortfolio,
      IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance, IxOp.withdrawInsurance,
      IxOp.refreshLeg, IxOp.trade, IxOp.liquidate, IxOp.clearDeadLeg, IxOp.startWindDown, IxOp.resolveMarket,
      IxOp.claimResolved, IxOp.closeAccount, IxOp.claimReward, IxOp.setPortfolioMatcher, IxOp.tradeWithMatcher,
      IxOp.depositBuffer, IxOp.withdrawBuffer] using hRun

/-- Eliminate `VaultTransferAccs.unpack` on any `ValidSerializedInput`. -/
theorem unpack7_valid {cs s' : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {r}
    (h : VaultTransferAccs.unpack ACC_MEM_LO cs = .ok r s') :
    s' = cs ∧ ∃ _ : 7 ≤ specs.length,
      r = (accPtr ACC_MEM_LO specs 0, accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 2,
        accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 5,
        accPtr ACC_MEM_LO specs 6, ⟨afterAccsPtr ACC_MEM_LO specs + 8, ixLen⟩,
        afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) ∧
      ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false := by
  unfold VaultTransferAccs.unpack unpack7 at h
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, ix, pid⟩, s1, hp, hrest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hLen, h0, h1, h2, h3, h4, h5, h6, hix, hpid, hNd⟩ := hv.parseStrict7_ok hp
  obtain ⟨hEq, rfl⟩ := (pure_ok_iff ..).mp hrest
  refine ⟨rfl, hLen, ?_, fun k => by
    match k with
    | ⟨0, _⟩ => exact hNd.1
    | ⟨1, _⟩ => exact hNd.2.1
    | ⟨2, _⟩ => exact hNd.2.2.1
    | ⟨3, _⟩ => exact hNd.2.2.2.1
    | ⟨4, _⟩ => exact hNd.2.2.2.2.1
    | ⟨5, _⟩ => exact hNd.2.2.2.2.2.1
    | ⟨6, _⟩ => exact hNd.2.2.2.2.2.2⟩
  subst hEq h0 h1 h2 h3 h4 h5 h6 hix hpid
  rfl

private theorem w64_ne {s : SvmState} {p v x : UInt64} (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hOut : x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) : (s.writeU64 p v).mem x = s.mem x :=
  mem_writeU64_outside_span s p x v hNW (fun hIn => by
    unfold inSpan at hIn
    have : (8 : UInt64).toNat = 8 := rfl
    omega)

private theorem w64_disj {s : SvmState} {p v q : UInt64} (hp : p.toNat + 8 ≤ 2 ^ 64)
    (hq : q.toNat + 8 ≤ 2 ^ 64) (hD : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
    (s.writeU64 p v).readU64 q = s.readU64 q :=
  readU64_eq_of_memEqRange hq fun x hx => w64_ne hp (by
    unfold inSpan at hx
    have : (8 : UInt64).toNat = 8 := rfl
    omega)

private theorem slot01_geom {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd0 : (specs[0]'(by omega)).isDup = false) (hNd1 : (specs[1]'(by omega)).isDup = false) :
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 ∧
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 88 ∧
    (accPtr ACC_MEM_LO specs 0).toNat + 88 + (specs[0]'(by omega)).dataLen.toNat ≤
      (accPtr ACC_MEM_LO specs 0).toNat + (specs[0]'(by omega)).stride.toNat ∧
    (accPtr ACC_MEM_LO specs 1).toNat + 88 + (specs[1]'(by omega)).dataLen.toNat ≤
      (accPtr ACC_MEM_LO specs 1).toNat + (specs[1]'(by omega)).stride.toNat ∧
    (accPtr ACC_MEM_LO specs 0).toNat + (specs[0]'(by omega)).stride.toNat < 2 ^ 64 ∧
    (accPtr ACC_MEM_LO specs 1).toNat + (specs[1]'(by omega)).stride.toNat < 2 ^ 64 ∧
    ((accPtr ACC_MEM_LO specs 0).toNat + (specs[0]'(by omega)).stride.toNat ≤ (accPtr ACC_MEM_LO specs 1).toNat ∨
     (accPtr ACC_MEM_LO specs 1).toNat + (specs[1]'(by omega)).stride.toNat ≤ (accPtr ACC_MEM_LO specs 0).toNat) := by
  have h0 := nonDup_slot_bounds hv (k := 0) (by omega) hNd0
  have h1 := nonDup_slot_bounds hv (k := 1) (by omega) hNd1
  dsimp only at h0 h1
  have hD := slot_disj_other hv (i := 0) (j := 1) (by omega) (by omega) (by decide)
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hDD : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hMD : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  rw [h0.2.2.1] at h0
  rw [h1.2.2.1] at h1
  exact ⟨hDD, hMD, by omega, by omega, h0.2.2.2.2.2, h1.2.2.2.2.2, hD⟩

/-- Lift byte equality across slot 1 to `readU64` at `off` and `status` byte readback. -/
theorem slot1_read_eq {cs s1 s2 : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd1 : (specs[1]'(by omega)).isDup = false)
    (hEq : ∀ x : Ptr, inSpanNat (accPtr ACC_MEM_LO specs 1) (specs[1]'(by omega)).stride.toNat x → s2.mem x = s1.mem x)
    {off : UInt64} (hOff : off.toNat + 8 ≤ (specs[1]'(by omega)).dataLen.toNat) :
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
    s2.readU64 (mData + off) = s1.readU64 (mData + off) ∧
    s2.mem (mData + MktOff.status) = s1.mem (mData + MktOff.status) := by
  have hb := nonDup_slot_bounds hv (k := 1) (by omega) hNd1
  dsimp only at hb
  rw [hb.2.2.1] at hb
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : MktOff.status.toNat = 4 := rfl
  have hMD : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hMO : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + off).toNat =
      (accPtr ACC_MEM_LO specs 1).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hMD]
  have hMS : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.status).toNat =
      (accPtr ACC_MEM_LO specs 1).toNat + 92 := by
    rw [u64_add_toNat_noWrap (by omega), hMD, h4]
  refine ⟨readU64_eq_of_memEqRange (by omega) fun x hx => ?_, hEq _ ⟨by omega, by omega⟩⟩
  unfold inSpan at hx
  exact hEq x ⟨by omega, by omega⟩

/-- Three sequential `writeU64`s (market field, dex pool total, dex vaultBalance) preserve
    `insFronted`, `status`, and all non-market `dataLen` words. -/
theorem trio_write_reads {cs t : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd0 : (specs[0]'(by omega)).isDup = false) (hNd1 : (specs[1]'(by omega)).isDup = false)
    (hSz0 : DexOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat)
    (hSz1 : MktOff.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat)
    {mOff dOff vM vD vV : UInt64} (hmB : mOff.toNat + 8 ≤ MktOff.size.toNat)
    (hmF : mOff.toNat + 8 ≤ MktOff.insFronted.toNat ∨ MktOff.insFronted.toNat + 8 ≤ mOff.toNat)
    (hmS : 5 ≤ mOff.toNat) (hdB : dOff.toNat + 8 ≤ DexOff.size.toNat) :
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
    let s3 := ((t.writeU64 (mData + mOff) vM).writeU64 (dData + dOff) vD).writeU64 (dData + DexOff.vaultBalance) vV
    s3.readU64 (mData + mOff) = vM ∧
    s3.readU64 (mData + MktOff.insFronted) = t.readU64 (mData + MktOff.insFronted) ∧
    s3.mem (mData + MktOff.status) = t.mem (mData + MktOff.status) ∧
    ∀ k : Fin 7, k.val ≠ 1 → (specs[k.val]'(by omega)).isDup = false →
      s3.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) =
        t.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) := by
  have g := slot01_geom hv hLen hNd0 hNd1
  have h4 : MktOff.status.toNat = 4 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hVbB : DexOff.vaultBalance.toNat + 8 ≤ DexOff.size.toNat := by decide
  have hIFB : MktOff.insFronted.toNat + 8 ≤ MktOff.size.toNat := by decide
  have hMO : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + mOff).toNat =
      (accPtr ACC_MEM_LO specs 1).toNat + 88 + mOff.toNat := by
    rw [u64_add_toNat_noWrap (by omega), g.2.1]
  have hMF : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insFronted).toNat =
      (accPtr ACC_MEM_LO specs 1).toNat + 88 + MktOff.insFronted.toNat := by
    rw [u64_add_toNat_noWrap (by omega), g.2.1]
  have hMS : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.status).toNat =
      (accPtr ACC_MEM_LO specs 1).toNat + 92 := by
    rw [u64_add_toNat_noWrap (by omega), g.2.1, h4]
  have hDO : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff).toNat =
      (accPtr ACC_MEM_LO specs 0).toNat + 88 + dOff.toNat := by
    rw [u64_add_toNat_noWrap (by omega), g.1]
  have hDV : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance).toNat =
      (accPtr ACC_MEM_LO specs 0).toNat + 88 + DexOff.vaultBalance.toNat := by
    rw [u64_add_toNat_noWrap (by omega), g.1]
  refine ⟨?_, ?_, ?_, fun k hk hNdk => ?_⟩
  · rw [w64_disj (by omega) (by omega) (by omega), w64_disj (by omega) (by omega) (by omega),
      readU64_writeU64_same']
  · rw [w64_disj (by omega) (by omega) (by omega), w64_disj (by omega) (by omega) (by omega),
      w64_disj (by omega) (by omega) (by omega)]
  · rw [w64_ne (by omega) (by omega), w64_ne (by omega) (by omega), w64_ne (by omega) (by omega)]
  · have hbk := nonDup_slot_bounds hv (k := k.val) (by omega) hNdk
    dsimp only at hbk
    have hK80 : (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO specs k.val).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h80]
    have hD1 := slot_disj_other hv (i := 1) (j := k.val) (by omega) (by omega) hk.symm
    by_cases hk0 : k.val = 0
    · have hDV0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance).toNat + 8 ≤
          (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset).toNat ∨
          (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset).toNat + 8 ≤
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance).toNat := by
        rw [hDV, hK80, hk0]
        omega
      have hDO0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff).toNat + 8 ≤
          (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset).toNat ∨
          (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset).toNat + 8 ≤
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff).toNat := by
        rw [hDO, hK80, hk0]
        omega
      rw [w64_disj (by omega) (by omega) hDV0, w64_disj (by omega) (by omega) hDO0,
        w64_disj (by omega) (by omega) (by omega)]
    · have hD0 := slot_disj_other hv (i := 0) (j := k.val) (by omega) (by omega) (fun h => hk0 h.symm)
      rw [w64_disj (by omega) (by omega) (by omega), w64_disj (by omega) (by omega) (by omega),
        w64_disj (by omega) (by omega) (by omega)]

/-- Peel the common prefix of all four Core pool handlers. -/
theorem peel_common_header {cs cs' : SvmState} {specs : List SerializedAccSpec} {f : Unit → SolanaM Unit}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hLen : 7 ≤ specs.length)
    (hNd0 : (specs[0]'(by omega)).isDup = false) (hNd1 : (specs[1]'(by omega)).isDup = false)
    (hRun : (SolanaM.require ((9 : UInt64) >= 9) Err.invalidInstructionData >>= fun _ =>
      AccountView.requireSigner (accPtr ACC_MEM_LO specs 2) >>= fun _ =>
      AccountView.requireWritable (accPtr ACC_MEM_LO specs 0) >>= fun _ =>
      AccountView.requireWritable (accPtr ACC_MEM_LO specs 1) >>= fun _ =>
      AccountView.requireWritable (accPtr ACC_MEM_LO specs 3) >>= fun _ =>
      AccountView.requireWritable (accPtr ACC_MEM_LO specs 5) >>= fun _ =>
      checkOwnedMagic (accPtr ACC_MEM_LO specs 0) (afterAccsPtr ACC_MEM_LO specs + 8 + 9)
        Dex.size MAGIC_DEX PErr.invalidMagic >>= fun _ =>
      checkOwnedMagic (accPtr ACC_MEM_LO specs 1) (afterAccsPtr ACC_MEM_LO specs + 8 + 9)
        Market.size MAGIC_MARKET PErr.invalidMagic >>= fun _ =>
      requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0))
        (Market.ptr_dex (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))) PErr.dexMismatch >>= f) cs = .ok () cs') :
    (specs[1]'(by omega)).isWritable ≠ 0 ∧
    (specs[1]'(by omega)).owner = readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) ∧
    DexOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat ∧
    MktOff.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat ∧
    f () cs = .ok () cs' := by
  obtain ⟨-, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨-, hRun⟩ := bind_checkSigner_ok hRun
  obtain ⟨-, hRun⟩ := bind_checkWritable_ok hRun
  obtain ⟨hW, hRun⟩ := bind_checkWritable_ok hRun
  obtain ⟨-, hRun⟩ := bind_checkWritable_ok hRun
  obtain ⟨-, hRun⟩ := bind_checkWritable_ok hRun
  obtain ⟨⟨-, hSz0, -⟩, hRun⟩ := bind_checkOwnedMagic_ok hRun
  obtain ⟨⟨hOwn1, hSz1, -⟩, hRun⟩ := bind_checkOwnedMagic_ok hRun
  obtain ⟨-, hRun⟩ := bind_requireKeyEq_ok hRun
  have hS0 := hv.slotsValid 0 (by omega)
  have hS1 := hv.slotsValid 1 (by omega)
  simp only [ValidAccSlot, hNd0, hNd1, Bool.false_eq_true, ↓reduceIte] at hS0 hS1
  have hW1 : (specs[1]'(by omega)).isWritable ≠ 0 := fun hz => by
    rw [← hS1.2.2.1] at hz
    exact hW hz
  have hDsz : DexOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat := by
    rw [← hS0.2.2.2.2.2.2.2.1, hSz0]
    exact Nat.le_refl _
  have hMsz : MktOff.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat := by
    rw [← hS1.2.2.2.2.2.2.2.1, hSz1]
    exact Nat.le_refl _
  exact ⟨hW1, hS1.2.2.2.2.2.1.symm.trans hOwn1, hDsz, hMsz, hRun⟩

#print axioms dispatch_pool_op
#print axioms trio_write_reads
#print axioms peel_common_header

end Percolator.Verify.TypedAuthenticCorePoolHelpers

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticCorePoolHelpers."
