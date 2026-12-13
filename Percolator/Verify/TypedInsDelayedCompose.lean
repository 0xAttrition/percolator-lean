import Percolator.Verify.TypedInsRequestCloseExists
import Percolator.Verify.TypedCoreCpiDischarge

/-!
# Cross-Transaction Request -> Wait -> Withdraw Composition for Insurance and Buffer Pools (Issue #136)

Composes `handleRequestWithdrawK_exists` (`TypedInsRequestCloseExists`) -> cross-tx account sync
and slot progression (`unlock ≤ slot`) -> `handleWithdraw_end_to_end` (`TypedCoreCpiDischarge`),
discharging `EndToEndPoolHyps.delayed` cleanly from the post-request receipt state for both
insurance (`kind = 0`) and buffer (`kind = 1`) pools.
-/

namespace Percolator.Verify.TypedInsDelayedCompose

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedInsRequestCloseExists
open Percolator.Verify.TypedInsWithdrawExists
open Percolator.Verify.TypedCoreCpiDischarge

/-- Cross-transaction account continuity between post-request state `s1` (`poolR`, `recR`) and
    freshly serialized post-wait withdrawal state `s1'` (`poolW`, `recW`). Other LPs may transact
    on `pool` during the delay window, so only `withdrawDelaySlots` is preserved on `pool`, while
    the owner's `receipt` (`136 B`) is preserved byte-for-byte. -/
structure InsCrossTxSync (poolR recR poolW recW : AccountView) (s1 s1' : SvmState) : Prop where
  poolKey : readPubkey s1' (AccountView.keyPtr poolW) = readPubkey s1 (AccountView.keyPtr poolR)
  recKey : readPubkey s1' (AccountView.keyPtr recW) = readPubkey s1 (AccountView.keyPtr recR)
  poolDelay : s1'.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) =
    s1.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)
  recBytes : ∀ off : UInt64, off.toNat < InsRecOff.size.toNat →
    s1'.readU8 (recW.dataPtr + off) = s1.readU8 (recR.dataPtr + off)

private theorem rec_byte_step {p : Ptr} {off : UInt64} {j : Nat}
    (hp : inAccMem p 136) (hj : off.toNat + j < 136) :
    p + off + UInt64.ofNat j = p + UInt64.ofNat (off.toNat + j) := by
  apply UInt64.toNat_inj.mp
  have h2 := hp.2
  have h1 : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  rw [u64_add_ofNat_toNat_noWrap (by omega), h1, u64_add_ofNat_toNat_noWrap (by omega)]
  omega

theorem InsCrossTxSync.recU64 {poolR recR poolW recW : AccountView} {s1 s1' : SvmState}
    (sync : InsCrossTxSync poolR recR poolW recW s1 s1')
    (mR : inAccMem recR.dataPtr 136) (mW : inAccMem recW.dataPtr 136)
    (off : UInt64) (ho : off.toNat + 8 ≤ 136) :
    s1'.readU64 (recW.dataPtr + off) = s1.readU64 (recR.dataPtr + off) := by
  have b (j : Nat) (hj : j < 8) :
      s1'.mem (recW.dataPtr + off + UInt64.ofNat j) =
        s1.mem (recR.dataPtr + off + UInt64.ofNat j) := by
    rw [rec_byte_step mW (by omega), rec_byte_step mR (by omega)]
    have hlt : (UInt64.ofNat (off.toNat + j)).toNat < InsRecOff.size.toNat := by
      have hsz : InsRecOff.size.toNat = 136 := rfl
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hsz]
      omega
    exact sync.recBytes (UInt64.ofNat (off.toNat + j)) hlt
  have h0 : s1'.mem (recW.dataPtr + off) = s1.mem (recR.dataPtr + off) := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using b 0 (by decide)
  have h1 : s1'.mem (recW.dataPtr + off + 1) = s1.mem (recR.dataPtr + off + 1) := b 1 (by decide)
  have h2 : s1'.mem (recW.dataPtr + off + 2) = s1.mem (recR.dataPtr + off + 2) := b 2 (by decide)
  have h3 : s1'.mem (recW.dataPtr + off + 3) = s1.mem (recR.dataPtr + off + 3) := b 3 (by decide)
  have h4 : s1'.mem (recW.dataPtr + off + 4) = s1.mem (recR.dataPtr + off + 4) := b 4 (by decide)
  have h5 : s1'.mem (recW.dataPtr + off + 4 + 1) = s1.mem (recR.dataPtr + off + 4 + 1) := by
    rw [u64_add_assoc _ 4 1, u64_add_assoc _ 4 1]
    exact b 5 (by decide)
  have h6 : s1'.mem (recW.dataPtr + off + 4 + 2) = s1.mem (recR.dataPtr + off + 4 + 2) := by
    rw [u64_add_assoc _ 4 2, u64_add_assoc _ 4 2]
    exact b 6 (by decide)
  have h7 : s1'.mem (recW.dataPtr + off + 4 + 3) = s1.mem (recR.dataPtr + off + 4 + 3) := by
    rw [u64_add_assoc _ 4 3, u64_add_assoc _ 4 3]
    exact b 7 (by decide)
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Delayed queue-readiness obligation required by `EndToEndPoolHyps.delayed`. -/
abbrev InsDelayedReady (s : SvmState) (pool rec : AccountView) (ix : LeanSVM.ByteSlice) : Prop :=
  s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) > 0 →
    0 < s.readU64 (AccountView.dataPtr rec + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (ix.ptr + 1) ≤
      s.readU64 (AccountView.dataPtr rec + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (AccountView.dataPtr rec + InsRecOff.withdrawUnlockSlot) ≤ s.slot

/-- Discharge `InsDelayedReady` and the exact capped payout formula from `ReqPost` and
    `InsCrossTxSync`. -/
theorem discharge_ins_delayed {kind : UInt8} {s0 s1 s1' : SvmState}
    {inputR : Ptr} {poolR recR ownerR mktR poolW recW : AccountView}
    {ixR ixW : LeanSVM.ByteSlice} {progIdR : Ptr} {ins : UInt64}
    (Hreq : ReqHyps s0 kind inputR poolR recR ownerR mktR ixR progIdR)
    (postR : ReqPost s0 s1 kind poolR recR mktR ixR)
    (sync : InsCrossTxSync poolR recR poolW recW s1 s1')
    (mRecW : inAccMem recW.dataPtr 136)
    (layDelay : inAccMem (poolR.dataPtr + InsPoolOff.withdrawDelaySlots) 8)
    (disjDelay : (poolR.dataPtr + InsPoolOff.withdrawDelaySlots).toNat + 8 ≤ recR.dataPtr.toNat ∨
      recR.dataPtr.toNat + 136 ≤ (poolR.dataPtr + InsPoolOff.withdrawDelaySlots).toNat)
    (hMatured : s0.slot + s0.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots) ≤ s1'.slot)
    (hBurnLeReq : s1'.readU64 (ixW.ptr + 1) ≤ s0.readU64 (ixR.ptr + 1)) :
    InsDelayedReady s1' poolW recW ixW ∧
    wdPayNat s1' ixW poolW.dataPtr recW.dataPtr ins =
      min (floorMulDiv (s1'.readU64 (ixW.ptr + 1)).toNat ins.toNat
            (s1'.readU64 (poolW.dataPtr + InsPoolOff.totalShares)).toNat)
          (floorMulDiv (s1'.readU64 (ixW.ptr + 1)).toNat (reqCap s0 kind poolR mktR ixR).toNat
            (s0.readU64 (ixR.ptr + 1)).toNat) ∧
    (s1'.readU64 (ixW.ptr + 1) = s0.readU64 (ixR.ptr + 1) →
      wdPayNat s1' ixW poolW.dataPtr recW.dataPtr ins =
        min (floorMulDiv (s0.readU64 (ixR.ptr + 1)).toNat ins.toNat
              (s1'.readU64 (poolW.dataPtr + InsPoolOff.totalShares)).toNat)
            (reqCap s0 kind poolR mktR ixR).toNat) := by
  have hPend : s1'.readU64 (recW.dataPtr + InsRecOff.pendingWithdrawShares) =
      s0.readU64 (ixR.ptr + 1) :=
    (sync.recU64 Hreq.layRec mRecW InsRecOff.pendingWithdrawShares (by decide)).trans postR.2.1
  have hUnlock : s1'.readU64 (recW.dataPtr + InsRecOff.withdrawUnlockSlot) =
      s0.slot + s0.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots) :=
    (sync.recU64 Hreq.layRec mRecW InsRecOff.withdrawUnlockSlot (by decide)).trans postR.2.2.2.1
  have hCap : s1'.readU64 (recW.dataPtr + InsRecOff.exitCapPayout) =
      reqCap s0 kind poolR mktR ixR :=
    (sync.recU64 Hreq.layRec mRecW InsRecOff.exitCapPayout (by decide)).trans postR.2.2.2.2.1
  have hDelayR : s1.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots) =
      s0.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots) := by
    refine readU64_outside_writes postR.1 layDelay fun x hx hw => ?_
    unfold inSpan at hx hw
    have e8 : (8 : UInt64).toNat = 8 := rfl
    have e136 : InsRecOff.size.toNat = 136 := rfl
    rcases disjDelay with h | h
    · omega
    · omega
  have hDelayW : s1'.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 := by
    rw [sync.poolDelay, hDelayR]
    simpa using Hreq.delayPos
  have hReqPos : 0 < s0.readU64 (ixR.ptr + 1) := by simpa using Hreq.reqPos
  have hPay : wdPayNat s1' ixW poolW.dataPtr recW.dataPtr ins =
      min (floorMulDiv (s1'.readU64 (ixW.ptr + 1)).toNat ins.toNat
            (s1'.readU64 (poolW.dataPtr + InsPoolOff.totalShares)).toNat)
          (floorMulDiv (s1'.readU64 (ixW.ptr + 1)).toNat (reqCap s0 kind poolR mktR ixR).toNat
            (s0.readU64 (ixR.ptr + 1)).toNat) := by
    unfold wdPayNat capNat
    rw [hPend, hCap, ite_eq_left hDelayW]
  refine ⟨fun _ => ⟨hPend.symm ▸ hReqPos, hPend.symm ▸ hBurnLeReq, hUnlock.symm ▸ hMatured⟩,
    hPay, ?_⟩
  intro hFull
  rw [hPay, hFull]
  have hpos : 0 < (s0.readU64 (ixR.ptr + 1)).toNat := UInt64.lt_iff_toNat_lt.mp hReqPos
  simp only [floorMulDiv, Nat.mul_div_cancel_left _ hpos]

/-- Cross-transaction request -> wait -> withdraw composition for any pool kind (`kind = 0`
    insurance, `kind = 1` buffer), discharging `EndToEndPoolHyps.delayed` from `ReqPost`. -/
theorem ins_delayed_request_and_withdraw_end_to_end {kind : UInt8}
    {s0 s1' : SvmState} {inputR inputW : Ptr} {n : UInt64}
    {poolR recR ownerR mktR poolW recW ownerW dexW mktW destW mintW vaultW tokW percW : AccountView}
    {ixR ixW : LeanSVM.ByteSlice} {progIdR progIdW : Ptr} {ins : UInt64}
    (Hreq : ReqHyps s0 kind inputR poolR recR ownerR mktR ixR progIdR)
    (mRecW : inAccMem recW.dataPtr 136)
    (layDelay : inAccMem (poolR.dataPtr + InsPoolOff.withdrawDelaySlots) 8)
    (disjDelay : (poolR.dataPtr + InsPoolOff.withdrawDelaySlots).toNat + 8 ≤ recR.dataPtr.toNat ∨
      recR.dataPtr.toNat + 136 ≤ (poolR.dataPtr + InsPoolOff.withdrawDelaySlots).toNat)
    (hMatured : s0.slot + s0.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots) ≤ s1'.slot)
    (hBurnLeReq : s1'.readU64 (ixW.ptr + 1) ≤ s0.readU64 (ixR.ptr + 1))
    (hSync : ∀ s1, handleRequestWithdrawK kind inputR s0 = .ok () s1 →
      ReqPost s0 s1 kind poolR recR mktR ixR → InsCrossTxSync poolR recR poolW recW s1 s1')
    (Hw : InsDelayedReady s1' poolW recW ixW →
      EndToEndPoolHyps kind s1' inputW n poolW recW ownerW dexW mktW destW mintW
        vaultW tokW percW progIdW ixW ins)
    (kindByte : s1'.readU8 (poolW.dataPtr + InsPoolOff.poolKind) = kind) :
    ∃ s1 sPost,
      handleRequestWithdrawK kind inputR s0 = .ok () s1 ∧
      ReqPost s0 s1 kind poolR recR mktR ixR ∧
      InsCrossTxSync poolR recR poolW recW s1 s1' ∧
      handleWithdraw inputW s1' = .ok () sPost ∧
      sPost.readU64 (poolW.dataPtr + InsPoolOff.totalShares) =
        s1'.readU64 (poolW.dataPtr + InsPoolOff.totalShares) - s1'.readU64 (ixW.ptr + 1) ∧
      sPost.readU64 (recW.dataPtr + InsRecOff.shares) =
        s1'.readU64 (recW.dataPtr + InsRecOff.shares) - s1'.readU64 (ixW.ptr + 1) ∧
      wdPayNat s1' ixW poolW.dataPtr recW.dataPtr ins =
        min (floorMulDiv (s1'.readU64 (ixW.ptr + 1)).toNat ins.toNat
              (s1'.readU64 (poolW.dataPtr + InsPoolOff.totalShares)).toNat)
            (floorMulDiv (s1'.readU64 (ixW.ptr + 1)).toNat (reqCap s0 kind poolR mktR ixR).toNat
              (s0.readU64 (ixR.ptr + 1)).toNat) ∧
      (0 < wdPayNat s1' ixW poolW.dataPtr recW.dataPtr ins → ∃ payout : UInt64,
        payout.toNat = wdPayNat s1' ixW poolW.dataPtr recW.dataPtr ins ∧
        splBalance sPost destW = splBalance s1' destW + payout ∧
        splBalance sPost vaultW = splBalance s1' vaultW - payout ∧
        sPost.readU64 (mktW.dataPtr + poolCashOff kind) =
          s1'.readU64 (mktW.dataPtr + poolCashOff kind) - payout) := by
  obtain ⟨s1, hReqRun, hPostR⟩ := handleRequestWithdrawK_exists Hreq
  have sync := hSync s1 hReqRun hPostR
  obtain ⟨hDel, hPay, _⟩ :=
    discharge_ins_delayed Hreq hPostR sync mRecW layDelay disjDelay hMatured hBurnLeReq
  obtain ⟨sPost, hWdRun, hTot, hSh, hPayout⟩ := handleWithdraw_end_to_end (Hw hDel) kindByte
  exact ⟨s1, sPost, hReqRun, hPostR, sync, hWdRun, hTot, hSh, hPay, hPayout⟩

/-- Cross-transaction request -> wait -> withdraw composition for Insurance pools (`kind = 0`). -/
theorem ins_delayed_request_and_withdraw_insurance
    {s0 s1' : SvmState} {inputR inputW : Ptr} {n : UInt64}
    {poolR recR ownerR mktR poolW recW ownerW dexW mktW destW mintW vaultW tokW percW : AccountView}
    {ixR ixW : LeanSVM.ByteSlice} {progIdR progIdW : Ptr} {ins : UInt64}
    (hpeekR : peekPoolKind inputR s0 = .ok 0 s0)
    (Hreq : ReqHyps s0 0 inputR poolR recR ownerR mktR ixR progIdR)
    (mRecW : inAccMem recW.dataPtr 136)
    (layDelay : inAccMem (poolR.dataPtr + InsPoolOff.withdrawDelaySlots) 8)
    (disjDelay : (poolR.dataPtr + InsPoolOff.withdrawDelaySlots).toNat + 8 ≤ recR.dataPtr.toNat ∨
      recR.dataPtr.toNat + 136 ≤ (poolR.dataPtr + InsPoolOff.withdrawDelaySlots).toNat)
    (hMatured : s0.slot + s0.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots) ≤ s1'.slot)
    (hBurnLeReq : s1'.readU64 (ixW.ptr + 1) ≤ s0.readU64 (ixR.ptr + 1))
    (hSync : ∀ s1, handleRequestWithdrawK 0 inputR s0 = .ok () s1 →
      ReqPost s0 s1 0 poolR recR mktR ixR → InsCrossTxSync poolR recR poolW recW s1 s1')
    (Hw : InsDelayedReady s1' poolW recW ixW →
      EndToEndPoolHyps 0 s1' inputW n poolW recW ownerW dexW mktW destW mintW
        vaultW tokW percW progIdW ixW ins)
    (kindByte : s1'.readU8 (poolW.dataPtr + InsPoolOff.poolKind) = 0) :
    ∃ s1 sPost,
      handleRequestWithdraw inputR s0 = .ok () s1 ∧
      ReqPost s0 s1 0 poolR recR mktR ixR ∧
      InsCrossTxSync poolR recR poolW recW s1 s1' ∧
      handleWithdraw inputW s1' = .ok () sPost ∧
      sPost.readU64 (poolW.dataPtr + InsPoolOff.totalShares) =
        s1'.readU64 (poolW.dataPtr + InsPoolOff.totalShares) - s1'.readU64 (ixW.ptr + 1) ∧
      sPost.readU64 (recW.dataPtr + InsRecOff.shares) =
        s1'.readU64 (recW.dataPtr + InsRecOff.shares) - s1'.readU64 (ixW.ptr + 1) ∧
      (0 < wdPayNat s1' ixW poolW.dataPtr recW.dataPtr ins → ∃ payout : UInt64,
        payout.toNat = wdPayNat s1' ixW poolW.dataPtr recW.dataPtr ins ∧
        splBalance sPost destW = splBalance s1' destW + payout ∧
        splBalance sPost vaultW = splBalance s1' vaultW - payout ∧
        sPost.readU64 (mktW.dataPtr + MktOff.insurance) =
          s1'.readU64 (mktW.dataPtr + MktOff.insurance) - payout) := by
  obtain ⟨s1, sPost, hReqK, hPostR, sync, hWd, hTot, hSh, _, hPay⟩ :=
    ins_delayed_request_and_withdraw_end_to_end Hreq mRecW layDelay disjDelay hMatured hBurnLeReq
      hSync Hw kindByte
  exact ⟨s1, sPost, bind_step hpeekR hReqK, hPostR, sync, hWd, hTot, hSh, hPay⟩

/-- Cross-transaction request -> wait -> withdraw composition for Buffer pools (`kind = 1`). -/
theorem ins_delayed_request_and_withdraw_buffer
    {s0 s1' : SvmState} {inputR inputW : Ptr} {n : UInt64}
    {poolR recR ownerR mktR poolW recW ownerW dexW mktW destW mintW vaultW tokW percW : AccountView}
    {ixR ixW : LeanSVM.ByteSlice} {progIdR progIdW : Ptr} {ins : UInt64}
    (hpeekR : peekPoolKind inputR s0 = .ok 1 s0)
    (Hreq : ReqHyps s0 1 inputR poolR recR ownerR mktR ixR progIdR)
    (mRecW : inAccMem recW.dataPtr 136)
    (layDelay : inAccMem (poolR.dataPtr + InsPoolOff.withdrawDelaySlots) 8)
    (disjDelay : (poolR.dataPtr + InsPoolOff.withdrawDelaySlots).toNat + 8 ≤ recR.dataPtr.toNat ∨
      recR.dataPtr.toNat + 136 ≤ (poolR.dataPtr + InsPoolOff.withdrawDelaySlots).toNat)
    (hMatured : s0.slot + s0.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots) ≤ s1'.slot)
    (hBurnLeReq : s1'.readU64 (ixW.ptr + 1) ≤ s0.readU64 (ixR.ptr + 1))
    (hSync : ∀ s1, handleRequestWithdrawK 1 inputR s0 = .ok () s1 →
      ReqPost s0 s1 1 poolR recR mktR ixR → InsCrossTxSync poolR recR poolW recW s1 s1')
    (Hw : InsDelayedReady s1' poolW recW ixW →
      EndToEndPoolHyps 1 s1' inputW n poolW recW ownerW dexW mktW destW mintW
        vaultW tokW percW progIdW ixW ins)
    (kindByte : s1'.readU8 (poolW.dataPtr + InsPoolOff.poolKind) = 1) :
    ∃ s1 sPost,
      handleRequestWithdraw inputR s0 = .ok () s1 ∧
      ReqPost s0 s1 1 poolR recR mktR ixR ∧
      InsCrossTxSync poolR recR poolW recW s1 s1' ∧
      handleWithdraw inputW s1' = .ok () sPost ∧
      sPost.readU64 (poolW.dataPtr + InsPoolOff.totalShares) =
        s1'.readU64 (poolW.dataPtr + InsPoolOff.totalShares) - s1'.readU64 (ixW.ptr + 1) ∧
      sPost.readU64 (recW.dataPtr + InsRecOff.shares) =
        s1'.readU64 (recW.dataPtr + InsRecOff.shares) - s1'.readU64 (ixW.ptr + 1) ∧
      (0 < wdPayNat s1' ixW poolW.dataPtr recW.dataPtr ins → ∃ payout : UInt64,
        payout.toNat = wdPayNat s1' ixW poolW.dataPtr recW.dataPtr ins ∧
        splBalance sPost destW = splBalance s1' destW + payout ∧
        splBalance sPost vaultW = splBalance s1' vaultW - payout ∧
        sPost.readU64 (mktW.dataPtr + MktOff.buffer) =
          s1'.readU64 (mktW.dataPtr + MktOff.buffer) - payout) := by
  obtain ⟨s1, sPost, hReqK, hPostR, sync, hWd, hTot, hSh, _, hPay⟩ :=
    ins_delayed_request_and_withdraw_end_to_end Hreq mRecW layDelay disjDelay hMatured hBurnLeReq
      hSync Hw kindByte
  exact ⟨s1, sPost, bind_step hpeekR hReqK, hPostR, sync, hWd, hTot, hSh, hPay⟩

#print axioms ins_delayed_request_and_withdraw_end_to_end
#print axioms ins_delayed_request_and_withdraw_insurance
#print axioms ins_delayed_request_and_withdraw_buffer

end Percolator.Verify.TypedInsDelayedCompose

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedCompose."
