import Percolator.Verify.TypedInsCancelExists
import Percolator.Verify.TypedVaultCancelExists
import Percolator.Verify.TypedVaultWithdrawFull

/-!
Cross-transaction cancel-and-requeue composition for `InsuranceModule` (Op 5 → Op 4,
kind 0 or 1) and `PercolatorVault` (Op 6 → Op 5), plus fresh-request cap/unlock
projection and NAV-monotonicity / strict-growth bounds.
-/

namespace Percolator.Verify.TypedCancelRequeue

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner
  requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxForward
  LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.InsuranceModule Percolator.PercolatorVault
open Percolator.Verify.TypedInsCancelExists Percolator.Verify.TypedVaultCancelExists
open Percolator.Verify.TypedInsRequestCloseExists (ReqHyps reqLive reqNav reqCap)
open Percolator.Verify.TypedVaultWithdrawFull (ReqAccs ReqHdr ReqLay ReqHyp FreshHypN)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

private theorem readU64_of_bytes {s s' : SvmState} {p1 p2 : Ptr} {sz off : UInt64}
    (m1 : inAccMem p1 sz.toNat) (ho : off.toNat + 8 ≤ sz.toNat)
    (hByte : ∀ o : UInt64, o.toNat < sz.toNat → s'.readU8 (p2 + o) = s.readU8 (p1 + o)) :
    s'.readU64 (p2 + off) = s.readU64 (p1 + off) := by
  have hm1a := m1.1
  have hm1b := m1.2
  have hlo : 0 < ACC_MEM_LO.toNat := by decide
  have hsz : sz.toNat < 2 ^ 64 := by omega
  have hb : ∀ k : UInt64, k.toNat < 8 → s'.mem (p2 + off + k) = s.mem (p1 + off + k) := fun k hk => by
    have hok : (off + k).toNat = off.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    have he := hByte (off + k) (hok ▸ by omega)
    unfold SvmState.readU8 at he
    rwa [u64_add_assoc, u64_add_assoc]
  have h0 : s'.mem (p2 + off) = s.mem (p1 + off) := by simpa only [u64_add_0] using hb 0 (by decide)
  have e4 : ∀ (p k : Ptr), p + 4 + k = p + (4 + k) := fun p k => u64_add_assoc p 4 k
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), hb 4 (by decide),
    e4 _ 1, e4 _ 1, show (4 : UInt64) + 1 = 5 from rfl, hb 5 (by decide),
    e4 _ 2, e4 _ 2, show (4 : UInt64) + 2 = 6 from rfl, hb 6 (by decide),
    e4 _ 3, e4 _ 3, show (4 : UInt64) + 3 = 7 from rfl, hb 7 (by decide)]

/-- Cross-transaction account continuity for Insurance cancel → re-request. -/
structure InsRequeueSync (rec1 own1 rec2 own2 : AccountView) (s1 s2 : SvmState) : Prop where
  receiptKey : readPubkey s2 rec2.keyPtr = readPubkey s1 rec1.keyPtr
  ownerKey : readPubkey s2 own2.keyPtr = readPubkey s1 own1.keyPtr
  receiptBytes : ∀ off : UInt64, off.toNat < InsRecOff.size.toNat →
    s2.readU8 (rec2.dataPtr + off) = s1.readU8 (rec1.dataPtr + off)
  slotLe : s1.slot.toNat ≤ s2.slot.toNat

/-- Cross-transaction account continuity for Vault cancel → re-request. -/
structure VaultRequeueSync (v1 rec1 own1 v2 rec2 own2 : AccountView) (s1 s2 : SvmState) : Prop where
  vaultKey : readPubkey s2 v2.keyPtr = readPubkey s1 v1.keyPtr
  receiptKey : readPubkey s2 rec2.keyPtr = readPubkey s1 rec1.keyPtr
  ownerKey : readPubkey s2 own2.keyPtr = readPubkey s1 own1.keyPtr
  vaultBytes : ∀ off : UInt64, off.toNat < PvOff.size.toNat →
    s2.readU8 (v2.dataPtr + off) = s1.readU8 (v1.dataPtr + off)
  receiptBytes : ∀ off : UInt64, off.toNat < PvRecOff.size.toNat →
    s2.readU8 (rec2.dataPtr + off) = s1.readU8 (rec1.dataPtr + off)
  slotLe : s1.slot.toNat ≤ s2.slot.toNat

/-- Transport cleared Insurance pending shares across transaction serialization. -/
theorem ins_sync_pending_zero {s0 s1 s2 : SvmState} {rec1 own1 rec2 own2 : AccountView}
    (hp : InsCancelPost s0 s1 rec1.dataPtr) (sync : InsRequeueSync rec1 own1 rec2 own2 s1 s2)
    (m1 : inAccMem rec1.dataPtr 136) :
    s2.readU64 (rec2.dataPtr + InsRecOff.pendingWithdrawShares) = 0 :=
  (readU64_of_bytes (sz := InsRecOff.size) m1 (by decide) sync.receiptBytes).trans hp.pend0

/-- Transport cleared Vault pending shares across transaction serialization. -/
theorem vault_sync_pending_zero {s0 s1 s2 : SvmState} {v1 rec1 own1 v2 rec2 own2 : AccountView}
    (hp : VaultCancelPost s0 s1 v1 rec1)
    (sync : VaultRequeueSync v1 rec1 own1 v2 rec2 own2 s1 s2) (m1 : inAccMem rec1.dataPtr 152) :
    s2.readU64 (rec2.dataPtr + PvRecOff.pendingWithdrawShares) = 0 :=
  (readU64_of_bytes (sz := PvRecOff.size) m1 (by decide) sync.receiptBytes).trans hp.pend0

/-- Transport decremented Vault aggregate pending shares across transaction serialization. -/
theorem vault_sync_total_pending {s0 s1 s2 : SvmState} {v1 rec1 own1 v2 rec2 own2 : AccountView}
    (hp : VaultCancelPost s0 s1 v1 rec1)
    (sync : VaultRequeueSync v1 rec1 own1 v2 rec2 own2 s1 s2) (mv1 : inAccMem v1.dataPtr 304) :
    s2.readU64 (v2.dataPtr + PvOff.totalPendingShares) =
      s0.readU64 (v1.dataPtr + PvOff.totalPendingShares) -
        s0.readU64 (rec1.dataPtr + PvRecOff.pendingWithdrawShares) :=
  (readU64_of_bytes (sz := PvOff.size) mv1 (by decide) sync.vaultBytes).trans hp.totalPending

/-- Insurance `ReqHyps` without `pend0`, which is reconstructed from cancellation. -/
structure InsReqPrep (s : SvmState) (kind : UInt8) (input : Ptr)
    (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) : Prop where
  parsed : Input.parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s
  ixLen : (ix.len >= 9) = true
  wRec : (s.readU8 (receipt + ABI.accIsWritableOffset) != 0) = true
  signer : (s.readU8 (owner + ABI.accIsSignerOffset) != 0) = true
  ownPool : decide (readPubkey s pool.ownerPtr = readPubkey s progId) = true
  lenPool : (s.readU64 (pool + ABI.accDataLenOffset) >= InsPoolOff.size) = true
  magPool : (s.readU32 (pool.dataPtr + InsPoolOff.magic) == MAGIC_INS_POOL) = true
  ownRec : decide (readPubkey s receipt.ownerPtr = readPubkey s progId) = true
  lenRec : (s.readU64 (receipt + ABI.accDataLenOffset) == InsRecOff.size) = true
  magRec : (s.readU32 (receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT) = true
  poolKey : decide (readPubkey s (receipt.dataPtr + InsRecOff.pool) = readPubkey s pool.keyPtr) = true
  ownKey : decide (readPubkey s (receipt.dataPtr + InsRecOff.owner) = readPubkey s owner.keyPtr) = true
  reqPos : (s.readU64 (ix.ptr + 1) > 0) = true
  delayPos : (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots) > 0) = true
  mktKey : decide (readPubkey s mkt.keyPtr = readPubkey s (pool.dataPtr + InsPoolOff.market)) = true
  totPos : (s.readU64 (pool.dataPtr + InsPoolOff.totalShares) > 0) = true
  reqLe : (s.readU64 (ix.ptr + 1) <= s.readU64 (receipt.dataPtr + InsRecOff.shares)) = true
  fitNav : reqLive s pool mkt = true → kind = 0 →
    (s.readU64 (mkt.dataPtr + MktOff.insurance)).toNat +
      (s.readU64 (mkt.dataPtr + MktOff.insFronted)).toNat < 2 ^ 64
  fitCap : (s.readU64 (ix.ptr + 1)).toNat * (reqNav s kind pool mkt).toNat /
    (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat < 2 ^ 64
  fitUnlock : s.slot.toNat + (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat < 2 ^ 64
  room : StackRoom s 49
  align : s.stackSp.toNat % 8 = 0
  layRec : inAccMem receipt.dataPtr 136
  layTot : inAccMem (pool.dataPtr + InsPoolOff.totalShares) 8
  disjTot : (pool.dataPtr + InsPoolOff.totalShares).toNat + 8 ≤ receipt.dataPtr.toNat ∨
    receipt.dataPtr.toNat + 136 ≤ (pool.dataPtr + InsPoolOff.totalShares).toNat

/-- Reconstruct full `ReqHyps` from `InsReqPrep` and transported `pending = 0`. -/
theorem InsReqPrep.toReqHyps {s : SvmState} {kind : UInt8} {input : Ptr}
    {pool receipt owner mkt : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (P : InsReqPrep s kind input pool receipt owner mkt ix progId)
    (hp0 : s.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) = 0) :
    ReqHyps s kind input pool receipt owner mkt ix progId :=
  ⟨P.parsed, P.ixLen, P.wRec, P.signer, P.ownPool, P.lenPool, P.magPool, P.ownRec,
    P.lenRec, P.magRec, P.poolKey, P.ownKey, P.reqPos, P.delayPos, P.mktKey, P.totPos,
    P.reqLe, by simp [hp0], P.fitNav, P.fitCap, P.fitUnlock, P.room, P.align,
    P.layRec, P.layTot, P.disjTot⟩

/-- Vault `ReqHdr` without `g18` (`pendingWithdrawShares == 0`). -/
structure VaultReqPrep (n : UInt64) (input : Ptr) (r : ReqAccs)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState) : Prop where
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
    decide (s.readU64 (r.receipt.dataPtr + PvRecOff.shares) ≤
      s.readU64 (r.vault.dataPtr + PvOff.totalShares)) &&
    decide (s.readU64 (r.vault.dataPtr + PvOff.totalShares) -
      s.readU64 (ix.ptr + 1) ≥ DEAD_PV_SHARES)) = true

/-- Reconstruct full `ReqHdr` from `VaultReqPrep` and transported `pending = 0`. -/
theorem VaultReqPrep.toReqHdr {n : UInt64} {input : Ptr} {r : ReqAccs}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (P : VaultReqPrep n input r ix progId s)
    (hp0 : s.readU64 (r.receipt.dataPtr + PvRecOff.pendingWithdrawShares) = 0) :
    ReqHdr n input r ix progId s :=
  ⟨P.hp, P.c1, P.c2, P.c3, P.c4, P.g0, P.g1, P.g2, P.g3, P.g4, P.g5, P.g6, P.g7,
    P.g8, P.g9, P.g10, P.g11, P.g12, P.g13, P.g14, P.g15, P.g16, P.g17, by simp [hp0]⟩

/-- Forward `PercolatorVault.dispatch` wrapper for opcode `5` (`RequestWithdrawVault`). -/
theorem vault_request_dispatch_exists {s : SvmState} {input : Ptr} {r : ReqAccs}
    {mkts : List AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hdr : ReqHdr (11 - 6 + UInt64.ofNat mkts.length) input r ix progId s)
    (room : StackRoom s 400) (align : s.stackSp.toNat % 8 = 0)
    (lay : ReqLay r ix mkts) (rh : ReqHyp r ix s)
    (fh : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mkts s.slot 2 s)
    (hop : s.readU8 (ix.ptr + 0) = 5) :
    ∃ t, PercolatorVault.dispatch input s = .ok () t ∧
      TypedVaultWithdrawFull.ReqPost r ix s t := by
  obtain ⟨t, hrun, hpost⟩ := TypedVaultWithdrawFull.handleRequestWithdrawVault_exists
    input r mkts ix progId s hdr room align lay rh fh
  have hLen : decide (ix.len ≥ 1) = true := by
    have hg := hdr.g0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    exact decide_eq_true (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp hg.2)))
  refine ⟨t, ?_, hpost⟩
  unfold PercolatorVault.dispatch
  simp only [bind_ok_iff, require_ok_iff, loadU8_ok_iff, beq_iff_eq]
  refine ⟨(11 - 6 + UInt64.ofNat mkts.length, r.vault, ix, progId), s, hdr.hp, (), s,
    ⟨hLen, rfl⟩, 5, s, ⟨hop.symm, rfl⟩, ?_⟩
  simpa only [show ((5 : UInt8) = 0) ↔ False from by decide, show ((5 : UInt8) = 1) ↔ False from by decide,
    show ((5 : UInt8) = 2) ↔ False from by decide, show ((5 : UInt8) = 3) ↔ False from by decide,
    show ((5 : UInt8) = 4) ↔ False from by decide, ↓reduceIte] using hrun

/-- Insurance cancel (Op 5) → cross-tx sync → re-request (Op 4), for any pool `kind`. -/
theorem ins_cancel_request_exists {s0 s2 : SvmState} {kind : UInt8} {inputC inputR : Ptr}
    {rec1 own1 pool rec2 own2 mkt : AccountView} {ixC ixR : LeanSVM.ByteSlice}
    {pidC pidR : Ptr} {nC nR : UInt64}
    (Hc : InsCancelHyps s0 inputC rec1 own1 ixC pidC)
    (hIxC : Input.parseIxOnly inputC s0 = .ok (nC, rec1, ixC, pidC) s0)
    (hLenC : decide (ixC.len ≥ 1) = true) (hopC : s0.readU8 (ixC.ptr + 0) = 5)
    (hSync : ∀ s1, InsuranceModule.dispatch inputC s0 = .ok () s1 →
      InsCancelPost s0 s1 rec1.dataPtr → InsRequeueSync rec1 own1 rec2 own2 s1 s2)
    (Hr : InsReqPrep s2 kind inputR pool rec2 own2 mkt ixR pidR)
    (hpeek : InsuranceModule.peekPoolKind inputR s2 = .ok kind s2)
    (hIxR : Input.parseIxOnly inputR s2 = .ok (nR, pool, ixR, pidR) s2)
    (hLenR : decide (ixR.len ≥ 1) = true) (hopR : s2.readU8 (ixR.ptr + 0) = 4) :
    ∃ s1 s3,
      InsuranceModule.dispatch inputC s0 = .ok () s1 ∧ InsCancelPost s0 s1 rec1.dataPtr ∧
      InsRequeueSync rec1 own1 rec2 own2 s1 s2 ∧
      InsuranceModule.dispatch inputR s2 = .ok () s3 ∧
      TypedInsRequestCloseExists.ReqPost s2 s3 kind pool rec2 mkt ixR := by
  obtain ⟨s1, hC, cp⟩ := ins_cancel_dispatch_exists Hc hIxC hLenC hopC
  have sync := hSync s1 hC cp
  obtain ⟨s3, hR, rp⟩ := TypedInsRequestCloseExists.ins_requestWithdraw_dispatch_exists
    (Hr.toReqHyps (ins_sync_pending_zero cp sync Hc.layRec)) hpeek hIxR hLenR hopR
  exact ⟨s1, s3, hC, cp, sync, hR, rp⟩

/-- Vault cancel (Op 6) → cross-tx sync → re-request (Op 5), deriving exact
    aggregate pending `oldTotal - oldPending + requested`. -/
theorem vault_cancel_request_exists {s0 s2 : SvmState} {inputC inputR : Ptr}
    {v1 rec1 own1 : AccountView} {r : ReqAccs} {mkts : List AccountView}
    {ixC ixR : LeanSVM.ByteSlice} {pidC pidR : Ptr} {nC : UInt64}
    (Hc : VaultCancelHyps s0 inputC v1 rec1 own1 ixC pidC)
    (hIxC : Input.parseIxOnly inputC s0 = .ok (nC, v1, ixC, pidC) s0)
    (hLenC : decide (ixC.len ≥ 1) = true) (hopC : s0.readU8 (ixC.ptr + 0) = 6)
    (hSync : ∀ s1, PercolatorVault.dispatch inputC s0 = .ok () s1 →
      VaultCancelPost s0 s1 v1 rec1 →
      VaultRequeueSync v1 rec1 own1 r.vault r.receipt r.owner s1 s2)
    (Hr : VaultReqPrep (11 - 6 + UInt64.ofNat mkts.length) inputR r ixR pidR s2)
    (roomR : StackRoom s2 400) (alignR : s2.stackSp.toNat % 8 = 0)
    (layR : ReqLay r ixR mkts) (rhR : ReqHyp r ixR s2)
    (fhR : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mkts s2.slot 2 s2)
    (hopR : s2.readU8 (ixR.ptr + 0) = 5) :
    ∃ s1 s3,
      PercolatorVault.dispatch inputC s0 = .ok () s1 ∧ VaultCancelPost s0 s1 v1 rec1 ∧
      VaultRequeueSync v1 rec1 own1 r.vault r.receipt r.owner s1 s2 ∧
      PercolatorVault.dispatch inputR s2 = .ok () s3 ∧
      TypedVaultWithdrawFull.ReqPost r ixR s2 s3 ∧
      s3.readU64 (r.vault.dataPtr + PvOff.totalPendingShares) =
        s0.readU64 (v1.dataPtr + PvOff.totalPendingShares) -
          s0.readU64 (rec1.dataPtr + PvRecOff.pendingWithdrawShares) +
          s2.readU64 (ixR.ptr + 1) := by
  obtain ⟨s1, hC, cp⟩ := vault_cancel_dispatch_exists Hc hIxC hLenC hopC
  have sync := hSync s1 hC cp
  have hTot := vault_sync_total_pending cp sync Hc.layVault
  obtain ⟨s3, hR, rp⟩ := vault_request_dispatch_exists
    (Hr.toReqHdr (vault_sync_pending_zero cp sync Hc.layRec)) roomR alignR layR rhR fhR hopR
  exact ⟨s1, s3, hC, cp, sync, hR, rp, rp.2.2.2.2.2.2.trans (by rw [hTot])⟩

/-- Project the fresh Insurance requeue cap and unlock slot from `ReqPost`
    (permitting changed market NAV between transactions). -/
theorem requeue_cap_exact {s2 s3 : SvmState} {kind : UInt8}
    {pool receipt mkt : AccountView} {ix : LeanSVM.ByteSlice}
    (rp : TypedInsRequestCloseExists.ReqPost s2 s3 kind pool receipt mkt ix) :
    s3.readU64 (receipt.dataPtr + InsRecOff.exitCapPayout) = reqCap s2 kind pool mkt ix ∧
    s3.readU64 (receipt.dataPtr + InsRecOff.withdrawUnlockSlot) =
      s2.slot + s2.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots) :=
  ⟨rp.2.2.2.2.1, rp.2.2.2.1⟩

/-- Project the fresh Vault requeue cap and unlock slot from `ReqPost`. -/
theorem vault_requeue_cap_exact {s2 s3 : SvmState} {r : ReqAccs} {ix : LeanSVM.ByteSlice}
    (rp : TypedVaultWithdrawFull.ReqPost r ix s2 s3) :
    s3.readU64 (r.receipt.dataPtr + PvRecOff.exitCapPayout) =
      UInt64.ofNat (floorMulDiv (s2.readU64 (ix.ptr + 1)).toNat
        (s2.readU64 (r.vaultPfl.dataPtr + PflOff.capital) +
          s2.readU64 (r.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat
        (s2.readU64 (r.vault.dataPtr + PvOff.totalShares)).toNat) ∧
    s3.readU64 (r.receipt.dataPtr + PvRecOff.withdrawUnlockSlot) =
      s2.slot + s2.readU64 (r.vault.dataPtr + PvOff.withdrawDelaySlots) :=
  ⟨rp.2.2.2.2.2.1, rp.2.2.2.1⟩

/-- Floor-payout monotonicity under NAV growth, plus exact strict-growth characterization. -/
theorem requeue_cap_growth {shares total nav1 nav2 : Nat} (hle : nav1 ≤ nav2) :
    shares * nav1 / total ≤ shares * nav2 / total ∧
    (shares * nav1 / total < shares * nav2 / total ↔ shares * nav1 / total ≠ shares * nav2 / total) ∧
    (0 < total → shares * nav1 + total ≤ shares * nav2 →
      shares * nav1 / total < shares * nav2 / total) := by
  have hmono := Nat.div_le_div_right (c := total) (Nat.mul_le_mul_left shares hle)
  refine ⟨hmono, ⟨Nat.ne_of_lt, fun hne => Nat.lt_of_le_of_ne hmono hne⟩, fun ht hstep => ?_⟩
  have h1 : shares * nav1 / total + 1 = (shares * nav1 + total) / total := (Nat.add_div_right _ ht).symm
  have h2 := Nat.div_le_div_right (c := total) hstep
  omega

/-- End-to-end Insurance/Buffer cancel (Op 5) → re-request (Op 4) stored cap growth:
    connects the original stored `exitCapPayout` on `rec1` in `s0` directly to the
    requeued `exitCapPayout` on `rec2` in post-state `s3` under NAV growth without u64 wrap. -/
theorem ins_cancel_requeue_cap_growth {s0 s2 : SvmState} {kind : UInt8} {inputC inputR : Ptr}
    {rec1 own1 pool rec2 own2 mkt : AccountView}
    {ixC ixR : LeanSVM.ByteSlice} {pidC pidR : Ptr} {nC nR : UInt64} {nav1 : Nat}
    (Hc : InsCancelHyps s0 inputC rec1 own1 ixC pidC)
    (hIxC : Input.parseIxOnly inputC s0 = .ok (nC, rec1, ixC, pidC) s0)
    (hLenC : decide (ixC.len ≥ 1) = true) (hopC : s0.readU8 (ixC.ptr + 0) = 5)
    (hSync : ∀ s1, InsuranceModule.dispatch inputC s0 = .ok () s1 →
      InsCancelPost s0 s1 rec1.dataPtr → InsRequeueSync rec1 own1 rec2 own2 s1 s2)
    (Hr : InsReqPrep s2 kind inputR pool rec2 own2 mkt ixR pidR)
    (hpeek : InsuranceModule.peekPoolKind inputR s2 = .ok kind s2)
    (hIxR : Input.parseIxOnly inputR s2 = .ok (nR, pool, ixR, pidR) s2)
    (hLenR : decide (ixR.len ≥ 1) = true) (hopR : s2.readU8 (ixR.ptr + 0) = 4)
    (hOldCap : (s0.readU64 (rec1.dataPtr + InsRecOff.exitCapPayout)).toNat =
      (s2.readU64 (ixR.ptr + 1)).toNat * nav1 /
        (s2.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat)
    (hNavLe : nav1 ≤ (reqNav s2 kind pool mkt).toNat)
    (hNoWrap : (s2.readU64 (ixR.ptr + 1)).toNat * (reqNav s2 kind pool mkt).toNat /
        (s2.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat < 2 ^ 64) :
    ∃ s1 s3,
      InsuranceModule.dispatch inputC s0 = .ok () s1 ∧
      InsuranceModule.dispatch inputR s2 = .ok () s3 ∧
      (s0.readU64 (rec1.dataPtr + InsRecOff.exitCapPayout)).toNat ≤
        (s3.readU64 (rec2.dataPtr + InsRecOff.exitCapPayout)).toNat ∧
      (0 < (s2.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat →
        (s2.readU64 (ixR.ptr + 1)).toNat * nav1 +
          (s2.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat ≤
          (s2.readU64 (ixR.ptr + 1)).toNat * (reqNav s2 kind pool mkt).toNat →
        (s0.readU64 (rec1.dataPtr + InsRecOff.exitCapPayout)).toNat <
          (s3.readU64 (rec2.dataPtr + InsRecOff.exitCapPayout)).toNat) := by
  obtain ⟨s1, s3, hC, _, _, hR, rp⟩ :=
    ins_cancel_request_exists Hc hIxC hLenC hopC hSync Hr hpeek hIxR hLenR hopR
  have hCap := (requeue_cap_exact rp).1
  have hNewToNat : (s3.readU64 (rec2.dataPtr + InsRecOff.exitCapPayout)).toNat =
      (s2.readU64 (ixR.ptr + 1)).toNat * (reqNav s2 kind pool mkt).toNat /
        (s2.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat := by
    rw [hCap]
    unfold reqCap
    exact UInt64.toNat_ofNat_of_lt hNoWrap
  have hg := requeue_cap_growth
    (shares := (s2.readU64 (ixR.ptr + 1)).toNat)
    (total := (s2.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat) hNavLe
  refine ⟨s1, s3, hC, hR, ?_, ?_⟩
  · rw [hOldCap, hNewToNat]
    exact hg.1
  · intro ht hstep
    rw [hOldCap, hNewToNat]
    exact hg.2.2 ht hstep

/-- End-to-end Vault cancel (Op 6) → re-request (Op 5) stored cap growth:
    connects the original stored `exitCapPayout` on `rec1` in `s0` directly to the
    requeued `exitCapPayout` on `r.receipt` in post-state `s3` under NAV growth without u64 wrap. -/
theorem vault_cancel_requeue_cap_growth {s0 s2 : SvmState} {inputC inputR : Ptr}
    {v1 rec1 own1 : AccountView} {r : ReqAccs} {mkts : List AccountView}
    {ixC ixR : LeanSVM.ByteSlice} {pidC pidR : Ptr} {nC : UInt64} {nav1 : Nat}
    (Hc : VaultCancelHyps s0 inputC v1 rec1 own1 ixC pidC)
    (hIxC : Input.parseIxOnly inputC s0 = .ok (nC, v1, ixC, pidC) s0)
    (hLenC : decide (ixC.len ≥ 1) = true) (hopC : s0.readU8 (ixC.ptr + 0) = 6)
    (hSync : ∀ s1, PercolatorVault.dispatch inputC s0 = .ok () s1 →
      VaultCancelPost s0 s1 v1 rec1 →
      VaultRequeueSync v1 rec1 own1 r.vault r.receipt r.owner s1 s2)
    (Hr : VaultReqPrep (11 - 6 + UInt64.ofNat mkts.length) inputR r ixR pidR s2)
    (roomR : StackRoom s2 400) (alignR : s2.stackSp.toNat % 8 = 0)
    (layR : ReqLay r ixR mkts) (rhR : ReqHyp r ixR s2)
    (fhR : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mkts s2.slot 2 s2)
    (hopR : s2.readU8 (ixR.ptr + 0) = 5)
    (hOldCap : (s0.readU64 (rec1.dataPtr + PvRecOff.exitCapPayout)).toNat =
      (s2.readU64 (ixR.ptr + 1)).toNat * nav1 /
        (s2.readU64 (r.vault.dataPtr + PvOff.totalShares)).toNat)
    (hNavLe : nav1 ≤
      (s2.readU64 (r.vaultPfl.dataPtr + PflOff.capital) +
        s2.readU64 (r.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat)
    (hNoWrap : (s2.readU64 (ixR.ptr + 1)).toNat *
        (s2.readU64 (r.vaultPfl.dataPtr + PflOff.capital) +
          s2.readU64 (r.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat /
        (s2.readU64 (r.vault.dataPtr + PvOff.totalShares)).toNat < 2 ^ 64) :
    ∃ s1 s3,
      PercolatorVault.dispatch inputC s0 = .ok () s1 ∧
      PercolatorVault.dispatch inputR s2 = .ok () s3 ∧
      (s0.readU64 (rec1.dataPtr + PvRecOff.exitCapPayout)).toNat ≤
        (s3.readU64 (r.receipt.dataPtr + PvRecOff.exitCapPayout)).toNat ∧
      (0 < (s2.readU64 (r.vault.dataPtr + PvOff.totalShares)).toNat →
        (s2.readU64 (ixR.ptr + 1)).toNat * nav1 +
          (s2.readU64 (r.vault.dataPtr + PvOff.totalShares)).toNat ≤
          (s2.readU64 (ixR.ptr + 1)).toNat *
            (s2.readU64 (r.vaultPfl.dataPtr + PflOff.capital) +
              s2.readU64 (r.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat →
        (s0.readU64 (rec1.dataPtr + PvRecOff.exitCapPayout)).toNat <
          (s3.readU64 (r.receipt.dataPtr + PvRecOff.exitCapPayout)).toNat) := by
  obtain ⟨s1, s3, hC, _, _, hR, rp, _⟩ :=
    vault_cancel_request_exists Hc hIxC hLenC hopC hSync Hr roomR alignR layR rhR fhR hopR
  have hCap := (vault_requeue_cap_exact rp).1
  have hNewToNat : (s3.readU64 (r.receipt.dataPtr + PvRecOff.exitCapPayout)).toNat =
      (s2.readU64 (ixR.ptr + 1)).toNat *
        (s2.readU64 (r.vaultPfl.dataPtr + PflOff.capital) +
          s2.readU64 (r.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat /
        (s2.readU64 (r.vault.dataPtr + PvOff.totalShares)).toNat := by
    rw [hCap]
    unfold floorMulDiv
    exact UInt64.toNat_ofNat_of_lt hNoWrap
  have hg := requeue_cap_growth
    (shares := (s2.readU64 (ixR.ptr + 1)).toNat)
    (total := (s2.readU64 (r.vault.dataPtr + PvOff.totalShares)).toNat) hNavLe
  refine ⟨s1, s3, hC, hR, ?_, ?_⟩
  · rw [hOldCap, hNewToNat]
    exact hg.1
  · intro ht hstep
    rw [hOldCap, hNewToNat]
    exact hg.2.2 ht hstep

end Percolator.Verify.TypedCancelRequeue

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCancelRequeue."
#print axioms Percolator.Verify.TypedCancelRequeue.ins_cancel_request_exists
#print axioms Percolator.Verify.TypedCancelRequeue.vault_cancel_request_exists
#print axioms Percolator.Verify.TypedCancelRequeue.requeue_cap_exact
#print axioms Percolator.Verify.TypedCancelRequeue.requeue_cap_growth
#print axioms Percolator.Verify.TypedCancelRequeue.ins_cancel_requeue_cap_growth
#print axioms Percolator.Verify.TypedCancelRequeue.vault_cancel_requeue_cap_growth
