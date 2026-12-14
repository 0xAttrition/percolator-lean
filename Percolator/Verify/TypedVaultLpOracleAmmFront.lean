import Percolator.Verify.TypedVaultLpOracleAmmWire

/-!
Compiled `matcherFront` wire, ownership, length, and memory-frame facts for Core Op 23
(Issue #131, Astra 6.3 Finding #5).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpOracleAmmFront

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedVaultLpDeferredCpi Percolator.Verify.TypedVaultLpOracleAmmWire

private theorem memEq32_of_readPubkey_eq {s : SvmState} {p q : Ptr}
    (hEq : readPubkey s p = readPubkey s q) : memEq32 s.mem p q = true := by
  unfold memEq32
  unfold readPubkey at hEq
  obtain ⟨h0, h1, h2, h3⟩ := Pubkey.mk.inj hEq
  simp only [memReadU64_eq_readU64, h0, h1, h2, h3, beq_self_eq_true, Bool.and_self]

private theorem packed_tag (sz tag : UInt64) (ht : tag &&& 3 = tag) :
    (((sz <<< 8) ||| tag) &&& 3) = tag := by
  have h3 (x : UInt64) : (x &&& 3).toNat = x.toNat % 2 ^ 2 := by
    rw [UInt64.toNat_and, show (3 : UInt64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  apply UInt64.toNat_inj.mp
  rw [h3, UInt64.toNat_or, Nat.or_mod_two_pow, ← h3 tag, ht, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (8 : UInt64).toNat % 64 = 8 from rfl, show sz.toNat * 2 ^ 8 % 2 ^ 64 % 2 ^ 2 = 0 by omega,
    Nat.zero_or]

/-- Decoded CPI wire, ownership, length, and memory-frame facts of compiled `matcherFront`. -/
theorem matcherFront_wire {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler} {f : MatcherFront} {sM : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hLen : 6 ≤ metas.length)
    (hFront : matcherFront ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok f sM) :
    let bC := mkCanonBundle (progId := pid) hB hLen
    sM.cpiHandler = cpi ∧
    80 ≤ sM.stackSp.toNat ∧ sM.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    f.ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat ∧
    f.dData = bC.dataPtr 0 ∧ f.takerData = bC.dataPtr 1 ∧
    f.lpData = bC.dataPtr 3 ∧ f.mcData = bC.dataPtr 5 ∧
    f.k = (TxBuilderAuto.byteArrayReadU8 ix 1).toUInt64 ∧
    1 ≤ f.k.toNat ∧ f.k.toNat ≤ 8 ∧
    (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      sM.mem x = (serializeTxWithCpi c metas signers ix pid cpi).mem x) ∧
    f.wire.1 = sM.stackSp ∧ f.wire.2.1 = sM.stackSp + 88 ∧
    (f.wire.2.2 = 1 ∨ f.wire.2.2 = 3) ∧
    sM.readU64 f.wire.1 = AccountView.keyPtr (bC.slotPtr 4) ∧
    sM.readU64 (f.wire.1 + 8) = f.wire.1 + 40 ∧
    sM.readU64 (f.wire.1 + 16) = f.wire.2.2 ∧
    sM.readU64 (f.wire.1 + 40) = AccountView.keyPtr (bC.slotPtr 5) ∧
    sM.mem (f.wire.1 + 40 + 8) = 1 ∧
    sM.readU64 f.wire.2.1 = AccountView.keyPtr (bC.slotPtr 5) ∧
    sM.readU64 (f.wire.2.1 + 16) = UInt64.ofNat (bC.acct 5).data.size ∧
    sM.readU64 (f.wire.2.1 + 24) = bC.dataPtr 5 ∧
    sM.readU64 (f.wire.2.1 + 32) = AccountView.ownerPtr (bC.slotPtr 5) ∧
    32 ≤ (bC.acct 5).data.size ∧
    memEq32 sM.mem (AccountView.ownerPtr (bC.slotPtr 5)) (AccountView.keyPtr (bC.slotPtr 4)) = true ∧
    (bC.dataPtr 5).toNat + 32 ≤ 2 ^ 64 ∧
    STACK_MEM_HI.toNat ≤ (bC.dataPtr 5).toNat := by
  let bF := fullBundle hB pid
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix pid cpi) ACC_MEM_LO
      (fullBundle hB pid).specs (UInt64.ofNat ix.size) := (fullBundle hB pid).validInputWithCpi cpi
  have hSpLen : (fullBundle hB pid).specs.length = metas.length := txAccSpecs_length c metas signers
  unfold matcherFront at hFront
  svm_symexec hFront
  cases valid.parseIxOnly_valid.symm.trans hparse
  unfold TradeWithMatcherPrefixAccs.unpack unpack6 at hFront
  rw [bind_assoc] at hFront
  svm_peel_prefix hFront with valid
  dsimp only at hFront hreq_1 hreq_2
  svm_symexec hFront 32 using [pubkeyIsZero]
  cases (valid.nextCursor_at (by omega)).symm.trans hcursor
  generalize hK8 : (serializeTxWithCpi c metas signers ix pid cpi).readU8
    (afterAccsPtr ACC_MEM_LO bF.specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_6 hFront
  have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hreq_1.1
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hkByte : k8 = TxBuilderAuto.byteArrayReadU8 ix 1 := by
    have fit : 1 < ix.size := by
      have enough := UInt64.le_iff_toNat_le.mp hreq.2
      u64_arith
    have hRead : (serializeTxWithCpi c metas signers ix pid cpi).readU8
        (afterAccsPtr ACC_MEM_LO bF.specs + 8 + 1) =
        (serializeTx c metas signers ix pid).readU8
          (afterAccsPtr ACC_MEM_LO bF.specs + 8 + 1) := serializeTxWithCpi_readU8 ..
    exact (hK8.symm.trans hRead).trans
      (ChainLiveness.serializeTx_ix_readU8 c metas signers ix pid hB 1 fit)
  have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
  simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
  rw [serializeTxWithCpi_mem] at h_nd_5 h_nd_4
  have hNd5 := nonDup_of_marker_above hB pid (j := 5) (by omega)
    (s := bF.sPre) (fun _ _ => rfl) h_nd_5
  have hNd4 := nonDup_of_marker_above hB pid (j := 4) (by omega)
    (s := bF.sPre) (fun _ _ => rfl) h_nd_4
  obtain ⟨h5Ge, h5NW, hI5⟩ := bF.slot_info hNd5
  obtain ⟨h4Ge, h4NW, _⟩ := bF.slot_info hNd4
  dsimp only at h5Ge h5NW h4Ge h4NW
  have h5LenEq : (serializeTxWithCpi c metas signers ix pid cpi).readU64
      (bF.slotPtr 5 + ABI.accDataLenOffset) = UInt64.ofNat (bF.acct ⟨5, by omega⟩).data.size := by
    rw [serializeTxWithCpi_readU64]
    exact hI5.2.2.2.2.1
  have h5Sz : 32 ≤ (bF.acct ⟨5, by omega⟩).data.size := by
    have fit := UInt64.le_iff_toNat_le.mp (h5LenEq ▸ hreq_6)
    u64_arith
  obtain ⟨curSlot, s, hClk, hFront⟩ := (bind_ok_iff ..).mp hFront
  have hSp0 : (serializeTxWithCpi c metas signers ix pid cpi).stackSp = STACK_MEM_HI := rfl
  have hClkW := getClockSlot_wire (by rw [hSp0]
                                      decide) (by rw [hSp0]
                                                  exact Nat.le_refl _) hClk
  rw [hSp0] at hClkW
  have hHiBig : 1000 ≤ STACK_MEM_HI.toNat := by decide
  have hRm536 : StackRoom s 536 := ⟨by omega, hClkW.2.1⟩
  svm_symexec hFront
  have hSpBef : s₁₅.stackSp = ctxBuf ∧ ctxBuf.toNat + 56 = reqBuf.toNat ∧
      reqBuf.toNat + 416 = mktArr.toNat ∧ mktArr.toNat + 64 = s.stackSp.toNat := by
    have hSp1 : s₁₅.stackSp = ctxBuf := by
      rw [hs₁₅, hs₁₄, hs₁₃, hs₁₂, hs₁₁, hs₁₀, hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃]
      rfl
    have hAl1 : s₁.stackSp = mktArr := by
      rw [hs₁]
      rfl
    have hAl2 : s₂.stackSp = reqBuf := by
      rw [hs₂]
      rfl
    rw [hAl1] at halloc_1
    rw [hAl2] at halloc_2
    exact ⟨hSp1, halloc_2, halloc_1, halloc⟩
  have hAbv15 : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      s₁₅.mem x = (serializeTxWithCpi c metas signers ix pid cpi).mem x := fun x hx => by
    have h1 : s₁₅.mem x = s.mem x := by
      apply hframe.mem x
      intro hBad
      rcases hBad with hStk | hW
      · omega
      · rcases hW with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
        all_goals
          have hLt := wspan_lt_hi (by
            simp only [UInt64.reduceToNat] at *
            omega) h
          omega
    exact h1.trans (hClkW.2.2.2 x hx)
  have hCpi15 : s₁₅.cpiHandler = cpi := by
    rw [hs₁₅, hs₁₄, hs₁₃, hs₁₂, hs₁₁, hs₁₀, hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    exact hClkW.2.2.1
  have hCtxReads : s₁₅.readU64 (ctxBuf + 8) = bF.progIdPtr ∧
      s₁₅.readU64 (ctxBuf + 24) = mktArr ∧ s₁₅.readU64 (ctxBuf + 32) = reqBuf ∧
      s₁₅.readU64 (ctxBuf + 40) = k8.toUInt64 := by
    have hNW56 : ctxBuf.toNat + 56 ≤ 2 ^ 64 := by
      have := STACK_MEM_HI.toNat_lt
      omega
    have hStep (st : SvmState) (o1 o2 v : UInt64) (ho1 : o1.toNat + 8 ≤ 56)
        (ho2 : o2.toNat + 8 ≤ 56) (hd : FieldSpan.disjoint ⟨o1, 8⟩ ⟨o2, 8⟩ = true) :
        (st.writeU64 (ctxBuf + o2) v).readU64 (ctxBuf + o1) = st.readU64 (ctxBuf + o1) :=
      readU64_writeU64_field_disj st ctxBuf o1 o2 v hd (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs₁₅, hStep _ 8 48 _ (by decide) (by decide) (by decide),
          hs₁₄, hStep _ 8 40 _ (by decide) (by decide) (by decide),
          hs₁₃, hStep _ 8 32 _ (by decide) (by decide) (by decide),
          hs₁₂, hStep _ 8 24 _ (by decide) (by decide) (by decide),
          hs₁₁, hStep _ 8 16 _ (by decide) (by decide) (by decide),
          hs₁₀, SvmState.readU64_writeU64_same]
      rfl
    · rw [hs₁₅, hStep _ 24 48 _ (by decide) (by decide) (by decide),
          hs₁₄, hStep _ 24 40 _ (by decide) (by decide) (by decide),
          hs₁₃, hStep _ 24 32 _ (by decide) (by decide) (by decide),
          hs₁₂, SvmState.readU64_writeU64_same]
    · rw [hs₁₅, hStep _ 32 48 _ (by decide) (by decide) (by decide),
          hs₁₄, hStep _ 32 40 _ (by decide) (by decide) (by decide),
          hs₁₃, SvmState.readU64_writeU64_same]
    · rw [hs₁₅, hStep _ 40 48 _ (by decide) (by decide) (by decide),
          hs₁₄, SvmState.readU64_writeU64_same]
  obtain ⟨afterMkts, sPrep, hPrep, hFront⟩ := (bind_ok_iff ..).mp hFront
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  obtain ⟨hPrepSp, hPrepCpi, hPrepMem, _, _⟩ :=
    prepMatcherOffersLoop_spec hB pid (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      (by omega) (by omega) (by omega)
      (fun x hx => (hAbv15 x (by omega)).trans (congrFun (serializeTxWithCpi_mem c metas signers ix pid cpi) x))
      hCtxReads.1 hCtxReads.2.1 hCtxReads.2.2.1 hCtxReads.2.2.2 hPrep
  have hAbvPrep : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      sPrep.mem x = (serializeTxWithCpi c metas signers ix pid cpi).mem x := fun x hx =>
    (hPrepMem x (Or.inr (Or.inl (by omega)))).trans (hAbv15 x hx)
  have hSpPrepNat : sPrep.stackSp.toNat = ctxBuf.toNat := congrArg UInt64.toNat (hPrepSp.trans hSpBef.1)
  have hCpiPrep : sPrep.cpiHandler = cpi := hPrepCpi.trans hCpi15
  have hWireRun : ∃ packed : UInt64, (packed &&& 3 = 1 ∨ packed &&& 3 = 3) ∧
      ∃ extra lp : Ptr,
        matcherCpiWire (bF.slotPtr 4) (bF.slotPtr 5) extra lp reqBuf packed sPrep = .ok f.wire sM ∧
        f.dData = bF.dataPtr 0 ∧ f.takerData = bF.dataPtr 1 ∧ f.lpData = bF.dataPtr 3 ∧
        f.mcData = bF.dataPtr 5 ∧ f.k = k8.toUInt64 ∧ f.ctxBuf = ctxBuf := by
    split at hFront
    · svm_symexec hFront using [@isNonDupAcc]
      obtain ⟨w, sW, hW, hPure⟩ := (bind_ok_iff ..).mp hFront
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hPure
      exact ⟨_, Or.inr (packed_tag _ 3 (by decide)), afterMkts, bF.slotPtr 3,
        hW, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨w, sW, hW, hPure⟩ := (bind_ok_iff ..).mp hFront
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hPure
      exact ⟨_, Or.inl (packed_tag _ 1 (by decide)), 0, 0, hW, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨packed, hTag, extra, lp, hWRun, hFd, hFt, hFlp, hFmc, hFk, hFctx⟩ := hWireRun
  obtain ⟨hWSp, hWCpi, hWEq, hWAbv, hW0, hW8, hW16, hW40, hW48, hW88, hW104, hW112, hW120⟩ :=
    matcherCpiWire_spec (by omega) (by omega) (by omega) (by omega) hWRun
  have hAbvM : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      sM.mem x = (serializeTxWithCpi c metas signers ix pid cpi).mem x := fun x hx =>
    (hWAbv x hx).trans (hAbvPrep x hx)
  have h256Le : (256 : UInt64).toNat ≤ sPrep.stackSp.toNat := by
    change 256 ≤ sPrep.stackSp.toNat
    omega
  have hBufNat : sM.stackSp.toNat = ctxBuf.toNat - 256 := by
    rw [hWSp, u64_sub_toNat_noWrap h256Le, hSpPrepNat]
    rfl
  have hDLPrep : sPrep.readU64 (bF.slotPtr 5 + ABI.accDataLenOffset) =
      UInt64.ofNat (bF.acct ⟨5, by omega⟩).data.size := by
    have hOff : (bF.slotPtr 5 + ABI.accDataLenOffset).toNat = (bF.slotPtr 5).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by simp only [ABI.accDataLenOffset, UInt64.reduceToNat]
                                   omega)]
      rfl
    exact (readU64_eq_of_mem_agree (by omega) fun x hx =>
      hAbvPrep x (by have := hx.1
                     omega)).trans h5LenEq
  have hPkAbv (p : Ptr) (hpAbv : STACK_MEM_HI.toNat ≤ p.toNat) (hpNW : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey sM p = readPubkey (serializeTxWithCpi c metas signers ix pid cpi) p := by
    have hR (off : UInt64) (ho : off.toNat + 8 ≤ 32) :
        sM.readU64 (p + off) = (serializeTxWithCpi c metas signers ix pid cpi).readU64 (p + off) := by
      have hP : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      exact readU64_eq_of_mem_agree (by omega) fun x hx =>
        hAbvM x (by have := hx.1
                    omega)
    have h0 := hR 0 (by decide)
    rw [u64_add_0] at h0
    unfold readPubkey
    rw [h0, hR 8 (by decide), hR 16 (by decide), hR 24 (by decide)]
  have hOwnM : memEq32 sM.mem (AccountView.ownerPtr (bF.slotPtr 5))
      (AccountView.keyPtr (bF.slotPtr 4)) = true := by
    have hO5 : (AccountView.ownerPtr (bF.slotPtr 5)).toNat = (bF.slotPtr 5).toNat + 40 := by
      unfold AccountView.ownerPtr
      rw [u64_add_toNat_noWrap (by simp only [ABI.accOwnerOffset, UInt64.reduceToNat]
                                   omega)]
      rfl
    have hK4 : (AccountView.keyPtr (bF.slotPtr 4)).toNat = (bF.slotPtr 4).toNat + 8 := by
      unfold AccountView.keyPtr
      rw [u64_add_toNat_noWrap (by simp only [ABI.accKeyOffset, UInt64.reduceToNat]
                                   omega)]
      rfl
    apply memEq32_of_readPubkey_eq
    have hL := hPkAbv (AccountView.ownerPtr (bF.slotPtr 5)) (by omega) (by omega)
    have hR := hPkAbv (AccountView.keyPtr (bF.slotPtr 4)) (by omega) (by omega)
    exact hL.trans (hkey_4.trans hR.symm)
  have hD5Nat : (bF.dataPtr 5).toNat = (bF.slotPtr 5).toNat + 88 := by
    change (AccountView.dataPtr (bF.slotPtr 5)).toNat = (bF.slotPtr 5).toNat + 88
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by simp only [ABI.accDataOffset, UInt64.reduceToNat]
                                 omega)]
    rfl
  have hCtxHi : f.ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [hFctx]
    omega
  have hSp80 : 80 ≤ sM.stackSp.toNat := by omega
  have hSpHi : sM.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have hD5NW : (bF.dataPtr 5).toNat + 32 ≤ 2 ^ 64 := by omega
  have hD5Abv : STACK_MEM_HI.toNat ≤ (bF.dataPtr 5).toNat := by omega
  have hWFields : f.wire.1 = sM.stackSp ∧ f.wire.2.1 = sM.stackSp + 88 ∧
      (f.wire.2.2 = 1 ∨ f.wire.2.2 = 3) ∧
      sM.readU64 f.wire.1 = AccountView.keyPtr (bF.slotPtr 4) ∧
      sM.readU64 (f.wire.1 + 8) = f.wire.1 + 40 ∧
      sM.readU64 (f.wire.1 + 16) = f.wire.2.2 ∧
      sM.readU64 (f.wire.1 + 40) = AccountView.keyPtr (bF.slotPtr 5) ∧
      sM.mem (f.wire.1 + 40 + 8) = 1 ∧
      sM.readU64 f.wire.2.1 = AccountView.keyPtr (bF.slotPtr 5) ∧
      sM.readU64 (f.wire.2.1 + 16) = UInt64.ofNat (bF.acct ⟨5, by omega⟩).data.size ∧
      sM.readU64 (f.wire.2.1 + 24) = bF.dataPtr 5 ∧
      sM.readU64 (f.wire.2.1 + 32) = AccountView.ownerPtr (bF.slotPtr 5) := by
    rw [hWEq, hWSp]
    exact ⟨rfl, rfl, hTag, hW0, hW8, hW16, hW40, hW48, hW88, hW104.trans hDLPrep, hW112, hW120⟩
  exact ⟨hWCpi.trans hCpiPrep, hSp80, hSpHi, hCtxHi,
    hFd, hFt, hFlp, hFmc, hFk.trans (congrArg UInt8.toUInt64 hkByte), hFk ▸ hk1Nat, hFk ▸ hk8Nat,
    hAbvM, hWFields.1, hWFields.2.1, hWFields.2.2.1, hWFields.2.2.2.1, hWFields.2.2.2.2.1,
    hWFields.2.2.2.2.2.1, hWFields.2.2.2.2.2.2.1, hWFields.2.2.2.2.2.2.2.1,
    hWFields.2.2.2.2.2.2.2.2.1, hWFields.2.2.2.2.2.2.2.2.2.1, hWFields.2.2.2.2.2.2.2.2.2.2.1,
    hWFields.2.2.2.2.2.2.2.2.2.2.2, h5Sz, hOwnM, hD5NW, hD5Abv⟩

#print axioms matcherFront_wire

end Percolator.Verify.TypedVaultLpOracleAmmFront

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOracleAmmFront."
