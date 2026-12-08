/-
  Percolator.Verify.WindDownReachabilityFinal
  `Op 23` (`TradeWithMatcher`), Whole-Program 21-Opcode Dispatch, `PercolatorAgaveTrace` Preservation,
  and Constructive Genesis Reachability of `CrossMarginWindDownReadyInv` (Gap E / #28).
  Pure Lean 4 kernel ONLY: `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 warnings.
-/
import Percolator.Verify.WindDownReachability
import Percolator.Verify.Op23LegCoherent

namespace Percolator.Verify.WindDownReachabilityFinal

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.ProofC_WindDownLiveness
open Percolator.Verify.CrossMarginWindDown Percolator.Verify.Promises
open Percolator.Verify.WindDownReachability

/-! ### SECTION 1: MINIMAL `Op 23` CPI & SETUP INFRASTRUCTURE -/

private theorem readU64_eq_of_mem_eq {s1 s2 : SvmState} {p : Ptr} (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ b < 8, s1.mem (p + UInt64.ofNat b) = s2.mem (p + UInt64.ofNat b)) : s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_memEqRange hNW fun x hx => by
    unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
    have hxEq : p + UInt64.ofNat (x.toNat - p.toNat) = x :=
      UInt64.toNat_inj.mp (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega)
    rw [← hxEq]; exact h _ (by omega)

private theorem readU32_eq_of_mem_eq {s1 s2 : SvmState} {p : Ptr} (hNW : p.toNat + 4 ≤ 2 ^ 64)
    (h : ∀ b < 4, s1.mem (p + UInt64.ofNat b) = s2.mem (p + UInt64.ofNat b)) : s1.readU32 p = s2.readU32 p :=
  readU32_eq_of_memEqRange hNW fun x hx => by
    unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl
    have hxEq : p + UInt64.ofNat (x.toNat - p.toNat) = x :=
      UInt64.toNat_inj.mp (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega)
    rw [← hxEq]; exact h _ (by omega)

private theorem statePres_storeU64' {p o v : UInt64} (hNW : (p + o).toNat + 8 ≤ 2 ^ 64) :
    ∀ {st st' : SvmState}, storeU64 p o v st = .ok () st' →
    st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler ∧ st'.callerProgramId = st.callerProgramId ∧
    st'.readU64 (p + o) = v ∧ ∀ x, ¬ inSpanNat (p + o) 8 x → st'.mem x = st.mem x := fun {_ _} h => by
  rw [storeU64_ok_iff] at h; rcases h with rfl
  exact ⟨rfl, rfl, rfl, SvmState.readU64_writeU64_same _ _ _, fun x hx =>
    mem_writeU64_outside_span _ _ x _ hNW (by unfold inSpanNat at hx; unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)⟩

private theorem statePres_storeU8' {p o : UInt64} {v : UInt8} :
    ∀ {st st' : SvmState}, storeU8 p o v st = .ok () st' →
    st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler ∧ st'.callerProgramId = st.callerProgramId ∧
    ∀ x, x ≠ p + o → st'.mem x = st.mem x := fun {_ _} h => by
  rw [storeU8_ok_iff] at h; rcases h with rfl
  exact ⟨rfl, rfl, rfl, fun x hx => mem_writeU8_ne _ _ x _ hx⟩

private theorem statePres_stackAlloc' {sz : UInt64} {r : Ptr} {s s' : SvmState}
    (h : stackAlloc sz s = .ok r s') :
    r = s.stackSp - ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8) ∧
    s'.stackSp = r ∧ s'.cpiHandler = s.cpiHandler ∧ s'.mem = s.mem := by
  rw [stackAlloc_ok_iff] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem getClockSlot_min_spec {s sClk : SvmState} {curSlot : UInt64}
    (hSpLo : 41 ≤ s.stackSp.toNat) (_hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.getClockSlot s = .ok curSlot sClk) :
    sClk.stackSp = s.stackSp - 40 ∧ sClk.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = s.mem x := by
  have hL : LeanSVM.getClockSlot s = .ok curSlot sClk := by
    unfold Program.getClockSlot at h; unfold LeanSVM.getClockSlot LeanSVM.getClock
    simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] at h ⊢; exact h
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by omega)
  have hNZ : s.stackSp - 40 ≠ 0 := fun h0 => by
    have := congrArg UInt64.toNat h0; rw [hSub] at this; have : (0 : UInt64).toNat = 0 := rfl; omega
  have ⟨_, hSp', hMem'⟩ := getClockSlot_ok_spec curSlot s sClk (by omega) hNZ hL
  have hCpi : sClk.cpiHandler = s.cpiHandler := by
    unfold LeanSVM.getClockSlot at hL; simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff] at hL
    rcases hL with ⟨buf, s1, ⟨hbuf, rfl⟩, rc, s2, hclk, _, s3, ⟨_, rfl⟩, _, rfl⟩
    rw [show ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 by decide] at hbuf; subst hbuf; unfold getClock sysGetClock at hclk
    simp only [beq_iff_eq, hNZ, ↓reduceIte] at hclk; cases hclk; rfl
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  refine ⟨hSp', hCpi, fun x hx => hMem' x fun hin => by
    unfold inSpan at hin; have h40 : (40 : UInt64).toNat = 40 := rfl; omega⟩

private theorem op23_shiftMask (k : UInt64) (hk1 : 1 ≤ k.toNat) (hk8 : k.toNat ≤ 8) :
    (((32 + k * 48) <<< 8) ||| 1) &&& 3 = 1 ∧ (((32 + k * 48) <<< 8) ||| 3) &&& 3 = 3 := by
  rcases (show k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 ∨ k.toNat = 8 by omega) with
    h | h | h | h | h | h | h | h <;> rw [show k = UInt64.ofNat k.toNat from UInt64.ofNat_toNat.symm, h] <;> decide

private theorem txSlot_nd_bounds {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 88 ≤ 2 ^ 64 ∧
    (AccountView.dataPtr p).toNat = p.toNat + 88 ∧
    p.toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
    (serializeTx c metas signers ix progId).readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size ∧
    (UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size).toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hMod : (UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size).toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 (metas[j]'hj) (List.getElem_mem hj)))]
  exact ⟨hI.1, by have := hI.2.1; omega, dataPtr_toNat_of_lt (by have := hI.2.1; omega), hI.2.1, hI.2.2.2.2.2.2.1, hMod⟩

private theorem txSlot_nd_spanValid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {sz : UInt64} (hFit : sz.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sz := by
  have hS := txSlot_nd_bounds (progId := progId) hB hj hnd
  have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  exact ⟨by omega, by omega⟩

private theorem checkDistinctMarketIdLoop_pure (mktArr mid j count : UInt64) (s s' : SvmState)
    (hCnt : count.toNat ≤ 8) (hok : Program.checkDistinctMarketIdLoop mktArr mid j count s = .ok () s') : s' = s := by
  have : ∀ rem j, (count.toNat - j.toNat) = rem → Program.checkDistinctMarketIdLoop mktArr mid j count s = .ok () s' → s' = s := by
    intro rem; induction rem with
    | zero =>
      intro j _ h; unfold Program.checkDistinctMarketIdLoop at h; by_cases hlt : j < count <;> simp only [hlt, ↓reduceDIte] at h
      · have := UInt64.lt_iff_toNat_lt.mp hlt; omega
      · cases h; rfl
    | succ r ih =>
      intro j hr h; unfold Program.checkDistinctMarketIdLoop at h; by_cases hlt : j < count <;> simp only [hlt, ↓reduceDIte] at h
      · have hlt' := UInt64.lt_iff_toNat_lt.mp hlt; have h1n : (1 : UInt64).toNat = 1 := rfl
        have h1 : (j + 1).toNat = j.toNat + 1 := u64_add_toNat_noWrap (by have := UInt64.toNat_lt count; omega)
        have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have ⟨_, h⟩ := bind_require_ok h; exact ih (j + 1) (by omega) h
      · cases h; rfl
  exact this _ j rfl hok

private theorem cpiCallMatcher_agave_branch3
    {hCpi : VerifyCpiHandler}
    (matcherProg matcherCtx extraAcc lpPfl reqPtr buf : Ptr) (packedMeta : UInt64) (s s2 s' : SvmState)
    (hS2Sp : s2.stackSp = buf) (hS2Cpi : s2.cpiHandler = hCpi)
    (hBufN : buf.toNat = s.stackSp.toNat - 256) (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMcLo : ACC_MEM_LO.toNat ≤ matcherCtx.toNat) (hMcNW : matcherCtx.toNat + 88 ≤ 2 ^ 64)
    (hExLo : ACC_MEM_LO.toNat ≤ extraAcc.toNat) (hExNW : extraAcc.toNat + 88 ≤ 2 ^ 64)
    (hLpLo : ACC_MEM_LO.toNat ≤ lpPfl.toNat) (hLpNW : lpPfl.toNat + 88 ≤ 2 ^ 64)
    (hExNe : accKey s extraAcc ≠ accKey s matcherCtx) (hLpNe : accKey s lpPfl ≠ accKey s matcherCtx)
    (hM0_p2 : memReadU64 s2.mem (buf + 40) = AccountView.keyPtr matcherCtx)
    (hM0_sg2 : s2.mem (buf + 40 + 9) = 0)
    (h2Out : ∀ x : UInt64, x.toNat < buf.toNat + 40 ∨ buf.toNat + 50 ≤ x.toNat ∧ x.toNat < buf.toNat + 88 ∨ buf.toNat + 139 ≤ x.toNat → s2.mem x = s.mem x)
    (hTail : ∀ (nInfos : UInt64) (sMid : SvmState),
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sMid.mem x = s.mem x) →
      sMid.stackSp = buf → sMid.cpiHandler = hCpi →
      (∀ c : UInt64, c.toNat + 8 ≤ 51 → memReadU64 sMid.mem (buf + 88 + c) = s2.readU64 (buf + 88 + c)) →
      sMid.readU64 buf = AccountView.keyPtr matcherProg → sMid.readU64 (buf + 8) = buf + 40 →
      sMid.readU64 (buf + 16) = nInfos → sMid.readU64 (buf + 24) = reqPtr →
      (let inv := decodeCpiInvocation sMid.mem buf (buf + 88) nInfos 0 0 sMid.callerProgramId sMid.txDataAllocated
       (∀ idx info, cpiCalleeIsSigner sMid.mem inv idx info = false) ∧
       (∀ info ∈ inv.infos, cpiMetaAllowsWrite sMid.mem inv info = true →
         info = { infoPtr := buf + 88, keyPtr := memReadU64 sMid.mem (buf + 88), lamportsPtr := memReadU64 sMid.mem (buf + 88 + 8),
                  dataLen := memReadU64 sMid.mem (buf + 88 + 16), dataPtr := memReadU64 sMid.mem (buf + 88 + 24),
                  ownerPtr := memReadU64 sMid.mem (buf + 88 + 32), isSigner := sMid.mem (buf + 88 + 48) != 0, isWritable := sMid.mem (buf + 88 + 49) != 0 })) →
      sysInvokeSignedC buf (buf + 88) nInfos 0 0 sMid = .ok 0 s' →
      s'.stackSp = s.stackSp - 256 ∧ (∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → s'.mem a = s.mem a) ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ (matcherCtx.toNat + 40 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240) → s'.mem a = s.mem a))
    (hok : (do
        CPI.writeMeta (buf + 40 + 16) extraAcc 0 0
        CPI.writeAccountInfo (buf + 88 + 56) extraAcc
        CPI.writeMeta (buf + 40 + 32) lpPfl 0 0
        CPI.writeAccountInfo (buf + 88 + 112) lpPfl
        CPI.writeInstruction buf (AccountView.keyPtr matcherProg) (buf + 40) 3 reqPtr (packedMeta >>> 8)
        let rc ← sysInvokeSignedC buf (buf + 88) 3 0 0
        SolanaM.require (rc == 0) rc) s2 = .ok () s') :
    s'.stackSp = s.stackSp - 256 ∧ (∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → s'.mem a = s.mem a) ∧
    (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ (matcherCtx.toNat + 40 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240) → s'.mem a = s.mem a) := by
  have hHiLt := STACK_MEM_HI.toNat_lt; have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h8n : (8 : UInt64).toNat = 8 := rfl; have h9n : (9 : UInt64).toNat = 9 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
  have h40n : (40 : UInt64).toNat = 40 := rfl; have h56n : (56 : UInt64).toNat = 56 := rfl
  have h88n : (88 : UInt64).toNat = 88 := rfl; have h112n : (112 : UInt64).toNat = 112 := rfl
  have hBOff : ∀ c : UInt64, c.toNat ≤ 256 → (buf + c).toNat = buf.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have hBAdd : ∀ a b : UInt64, a.toNat + b.toNat ≤ 256 → (buf + a + b).toNat = buf.toNat + a.toNat + b.toNat := fun a b hab => by
    rw [u64_add_assoc, hBOff (a + b) (by rw [u64_add_toNat_noWrap (by omega)]; omega), u64_add_toNat_noWrap (by omega)]; omega
  have hB40 := hBOff 40 (by decide); have hB88 := hBOff 88 (by decide); have hB56 := hBAdd 40 16 (by decide); have hB72 := hBAdd 40 32 (by decide)
  have hB144 := hBAdd 88 56 (by decide); have hB200 := hBAdd 88 112 (by decide)
  rcases (bind_ok_iff ..).mp hok with ⟨_, s3, hM1, hok⟩; rcases (bind_ok_iff ..).mp hok with ⟨_, s4, hI1, hok⟩
  rcases (bind_ok_iff ..).mp hok with ⟨_, s5, hM2, hok⟩; rcases (bind_ok_iff ..).mp hok with ⟨_, s6, hI2, hok⟩
  rcases (bind_ok_iff ..).mp hok with ⟨_, sMid, hIx, hok⟩; rcases (bind_ok_iff ..).mp hok with ⟨rc, sSys, hSys, hReq⟩
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRc0, hs'⟩; subst sSys; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
  have hM1s := writeMeta_ok_spec (buf + 40 + 16) extraAcc 0 0 s2 s3 (by omega) hM1; have hI1s := writeAccountInfo_ok_spec (buf + 88 + 56) extraAcc s3 s4 (by omega) hI1
  have hM2s := writeMeta_ok_spec (buf + 40 + 32) lpPfl 0 0 s4 s5 (by omega) hM2; have hI2s := writeAccountInfo_ok_spec (buf + 88 + 112) lpPfl s5 s6 (by omega) hI2
  have hIxs := writeInstruction_ok_spec buf (AccountView.keyPtr matcherProg) (buf + 40) 3 reqPtr (packedMeta >>> 8) s6 sMid (by omega) hIx
  have hMidOut : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx =>
    (hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans ((hI2s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans
    ((hM2s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans ((hI1s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans ((hM1s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans (h2Out x (Or.inr (Or.inr (by omega))))))))
  have hSt_s2 : ∀ x : UInt64, buf.toNat + 40 ≤ x.toNat → x.toNat < buf.toNat + 56 ∨ (buf.toNat + 88 ≤ x.toNat ∧ x.toNat < buf.toNat + 144) → sMid.mem x = s2.mem x := fun x hx1 hx2 => by
    rw [hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        hM2s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega), hI1s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega), hM1s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)]
  have hM0_p : memReadU64 sMid.mem (buf + 40) = AccountView.keyPtr matcherCtx := by
    rw [memReadU64_eq_readU64]; refine (readU64_eq_of_mem_eq (by rw [hB40]; omega) fun b hb => ?_).trans hM0_p2
    have hA : (buf + 40 + UInt64.ofNat b).toNat = buf.toNat + 40 + b := by rw [u64_add_ofNat_toNat_noWrap (by rw [hB40, h40n]; omega), hB40, h40n]
    exact hSt_s2 _ (by rw [hA]; omega) (Or.inl (by rw [hA]; omega))
  have hM0_sg : sMid.mem (buf + 40 + 9) = 0 := by
    have hA := hBAdd 40 9 (by decide)
    rw [hSt_s2 _ (by rw [hA, h40n, h9n]; omega) (Or.inl (by rw [hA, h40n, h9n]; omega))]; exact hM0_sg2
  have hM1_w : sMid.mem (buf + 40 + 16 + 8) = 0 := by
    have hA : (buf + 40 + 16 + 8).toNat = buf.toNat + 64 := by rw [u64_add_toNat_noWrap (by rw [hB56, h40n, h16n, h8n]; omega), hB56, h40n, h16n, h8n]
    rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hA]; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hB200, h88n, h112n, hA]; omega), hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hB72, h40n, h32n, hA]; omega), hI1s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hB144, h88n, h56n, hA]; omega)]; exact hM1s.2.2.2.2.2.1
  have hM1_sg : sMid.mem (buf + 40 + 16 + 9) = 0 := by
    have hA : (buf + 40 + 16 + 9).toNat = buf.toNat + 65 := by rw [u64_add_toNat_noWrap (by rw [hB56, h40n, h16n, h9n]; omega), hB56, h40n, h16n, h9n]
    rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hA]; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hB200, h88n, h112n, hA]; omega), hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hB72, h40n, h32n, hA]; omega), hI1s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hB144, h88n, h56n, hA]; omega)]; exact hM1s.2.2.2.2.2.2.1
  have hM2_w : sMid.mem (buf + 40 + 32 + 8) = 0 := by
    have hA : (buf + 40 + 32 + 8).toNat = buf.toNat + 80 := by rw [u64_add_toNat_noWrap (by rw [hB72, h40n, h32n, h8n]; omega), hB72, h40n, h32n, h8n]
    rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hA]; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hB200, h88n, h112n, hA]; omega)]; exact hM2s.2.2.2.2.2.1
  have hM2_sg : sMid.mem (buf + 40 + 32 + 9) = 0 := by
    have hA : (buf + 40 + 32 + 9).toNat = buf.toNat + 81 := by rw [u64_add_toNat_noWrap (by rw [hB72, h40n, h32n, h9n]; omega), hB72, h40n, h32n, h9n]
    rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hA]; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hB200, h88n, h112n, hA]; omega)]; exact hM2s.2.2.2.2.2.2.1
  have hI1K : memReadU64 sMid.mem (buf + 88 + 56) = AccountView.keyPtr extraAcc := by
    rw [memReadU64_eq_readU64]; refine (readU64_eq_of_mem_eq (by rw [hB144, h88n, h56n]; omega) fun b hb => ?_).trans hI1s.2.2.2.2.1
    have hA : (buf + 88 + 56 + UInt64.ofNat b).toNat = buf.toNat + 144 + b := by rw [u64_add_ofNat_toNat_noWrap (by rw [hB144, h88n, h56n]; omega), hB144, h88n, h56n]
    rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hA]; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hB200, h88n, h112n, hA]; omega), hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hB72, h40n, h32n, hA]; omega)]
  have hI2K : memReadU64 sMid.mem (buf + 88 + 112) = AccountView.keyPtr lpPfl := by
    rw [memReadU64_eq_readU64]; refine (readU64_eq_of_mem_eq (by rw [hB200, h88n, h112n]; omega) fun b hb => ?_).trans hI2s.2.2.2.2.1
    have hA : (buf + 88 + 112 + UInt64.ofNat b).toNat = buf.toNat + 200 + b := by rw [u64_add_ofNat_toNat_noWrap (by rw [hB200, h88n, h112n]; omega), hB200, h88n, h112n]
    rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hA]; omega)]
  have hMidKeyEq : ∀ (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 ≤ 2 ^ 64 → readPubkey sMid (AccountView.keyPtr acc) = accKey s acc := fun acc hLo hNW =>
    readPubkey_eq_of_memEqRange (by rw [keyPtr_toNat_of_lt (by omega)]; omega) fun x hx => hMidOut x (by unfold inSpan at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega)
  let inv := decodeCpiInvocation sMid.mem buf (buf + 88) 3 0 0 sMid.callerProgramId sMid.txDataAllocated
  have hMetas3 : decodeCpiMetas sMid.mem inv.metasPtr inv.metasLen.toNat =
      [{ pubkeyPtr := memReadU64 sMid.mem (buf + 40), isWritable := sMid.mem (buf + 40 + 8) != 0, isSigner := sMid.mem (buf + 40 + 9) != 0 },
       { pubkeyPtr := memReadU64 sMid.mem (buf + 40 + 16), isWritable := sMid.mem (buf + 40 + 16 + 8) != 0, isSigner := sMid.mem (buf + 40 + 16 + 9) != 0 },
       { pubkeyPtr := memReadU64 sMid.mem (buf + 40 + 32), isWritable := sMid.mem (buf + 40 + 32 + 8) != 0, isSigner := sMid.mem (buf + 40 + 32 + 9) != 0 }] := by
    have hMP : inv.metasPtr = buf + 40 := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.1
    have hML : inv.metasLen = 3 := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.2.1
    rw [hMP, hML, show (3 : UInt64).toNat = 3 from rfl]; unfold decodeCpiMetas decodeCpiMetas decodeCpiMetas decodeCpiMetas; rw [show buf + 40 + 16 + 16 = buf + 40 + 32 by rw [u64_add_assoc]; rfl]
  apply hTail 3 sMid hMidOut (hIxs.1.trans (hI2s.1.trans (hM2s.1.trans (hI1s.1.trans (hM1s.1.trans hS2Sp)))))
    ((hIxs.2.1.trans (hI2s.2.1.trans (hM2s.2.1.trans (hI1s.2.1.trans (hM1s.2.1.trans hS2Cpi))))))
    (fun c hc => by rw [memReadU64_eq_readU64]; apply readU64_eq_of_mem_eq (by rw [hBAdd 88 c (by omega)]; omega); intro b hb; have hA : (buf + 88 + c + UInt64.ofNat b).toNat = buf.toNat + 88 + c.toNat + b := by rw [u64_add_ofNat_toNat_noWrap (by rw [hBAdd 88 c (by omega)]; omega), hBAdd 88 c (by omega)]; omega
                    exact hSt_s2 _ (by rw [hA]; omega) (Or.inr (by rw [hA]; omega)))
    hIxs.2.2.2.2.1 hIxs.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.2.1 ⟨?_, ?_⟩ hSys
  · intro idx info; unfold cpiCalleeIsSigner; split; · rfl
    · rw [hMetas3]; cases idx with | zero => simp [hM0_sg] | succ k => cases k with | zero => simp [hM1_sg] | succ k => cases k with | zero => simp [hM2_sg] | succ _ => rfl
  · intro info hMem hW
    have hDis : ∀ (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 ≤ 2 ^ 64 → accKey s acc ≠ accKey s matcherCtx → info.keyPtr = AccountView.keyPtr acc → False := fun acc hLo hNW hNe hK => by
      unfold cpiMetaAllowsWrite at hW; split at hW; · cases hW
      · rw [hMetas3] at hW; simp only [List.any_cons, List.any_nil, Bool.or_false] at hW; rw [hM0_p, hM1_w, hM2_w, hK] at hW; simp only [bne_self_eq_false, Bool.false_and, Bool.or_false, Bool.and_eq_true] at hW
        have hEq := (memEq32_iff_readPubkey sMid _ _).mp hW.2; rw [hMidKeyEq acc hLo hNW, hMidKeyEq matcherCtx hMcLo hMcNW] at hEq; exact hNe hEq
    dsimp only [decodeCpiInvocation] at hMem; rw [show (3 : UInt64).toNat = 3 from rfl] at hMem; unfold decodeCpiInfos decodeCpiInfos decodeCpiInfos decodeCpiInfos at hMem
    rw [show buf + 88 + 56 + 56 = buf + 88 + 112 by rw [u64_add_assoc]; rfl] at hMem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl; rfl; · exact False.elim (hDis extraAcc hExLo hExNW hExNe hI1K)
    · exact False.elim (hDis lpPfl hLpLo hLpNW hLpNe hI2K)

private theorem cpiCallMatcher_agave_min
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    (matcherProg matcherCtx extraAcc lpPfl reqPtr : Ptr) (packedMeta : UInt64) (s s' : SvmState)
    (hCpiEq : s.cpiHandler = hCpi) (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNInfos : (packedMeta &&& 3) = 1 ∨ (packedMeta &&& 3) = 3)
    (hReqOp : s.mem reqPtr = 2) (hReqHi : s.stackSp.toNat ≤ reqPtr.toNat)
    (hNotSelf : accKey s matcherProg ≠ progId)
    (hMpOk : ACC_MEM_LO.toNat ≤ matcherProg.toNat ∧ matcherProg.toNat + 88 ≤ 2 ^ 64)
    (hMcOk : ACC_MEM_LO.toNat ≤ matcherCtx.toNat ∧
      matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hExtra3 : (packedMeta &&& 3) = 3 →
      ACC_MEM_LO.toNat ≤ extraAcc.toNat ∧ extraAcc.toNat + 88 ≤ 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ lpPfl.toNat ∧ lpPfl.toNat + 88 ≤ 2 ^ 64 ∧
      accKey s extraAcc ≠ accKey s matcherCtx ∧ accKey s lpPfl ≠ accKey s matcherCtx)
    (hok : Program.cpiCallMatcher matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta s = .ok () s') :
    s'.stackSp = s.stackSp - 256 ∧
    (∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → s'.mem a = s.mem a) ∧
    (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ (matcherCtx.toNat + 40 ≤ a.toNat ∧
         a.toNat < matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240) →
      s'.mem a = s.mem a) := by
  have hHiLt := STACK_MEM_HI.toNat_lt; have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h8n : (8 : UInt64).toNat = 8 := rfl; have h9n : (9 : UInt64).toNat = 9 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
  have h40n : (40 : UInt64).toNat = 40 := rfl; have h56n : (56 : UInt64).toNat = 56 := rfl
  have h88n : (88 : UInt64).toNat = 88 := rfl; have h112n : (112 : UInt64).toNat = 112 := rfl
  unfold Program.cpiCallMatcher at hok
  rcases (bind_ok_iff ..).mp hok with ⟨buf, s0, hAl, hok⟩; rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨hBufEq, hs0⟩; subst s0
  have hAlign256 : ((256 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 256 := by decide
  rw [hAlign256] at hBufEq; subst hBufEq; let buf : Ptr := s.stackSp - 256
  have hBufN : buf.toNat = s.stackSp.toNat - 256 := u64_sub_toNat_noWrap (by have : (256 : UInt64).toNat = 256 := rfl; omega)
  have hBOff : ∀ c : UInt64, c.toNat ≤ 256 → (buf + c).toNat = buf.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have hBAdd : ∀ a b : UInt64, a.toNat + b.toNat ≤ 256 → (buf + a + b).toNat = buf.toNat + a.toNat + b.toNat := fun a b hab => by
    rw [u64_add_assoc, hBOff (a + b) (by rw [u64_add_toNat_noWrap (by omega)]; omega), u64_add_toNat_noWrap (by omega)]; omega
  have hB40 := hBOff 40 (by decide); have hB88 := hBOff 88 (by decide); have hB56 := hBAdd 40 16 (by decide); have hB72 := hBAdd 40 32 (by decide)
  have hB144 := hBAdd 88 56 (by decide); have hB200 := hBAdd 88 112 (by decide)
  rcases (bind_ok_iff ..).mp hok with ⟨_, s1, hM0, hok⟩; rcases (bind_ok_iff ..).mp hok with ⟨_, s2, hI0, hok⟩
  have hM0s := writeMeta_ok_spec (buf + 40) matcherCtx 1 0 _ s1 (by omega) hM0
  have hI0s := writeAccountInfo_ok_spec (buf + 88) matcherCtx s1 s2 (by omega) hI0
  have h2Out : ∀ x : UInt64, x.toNat < buf.toNat + 40 ∨ buf.toNat + 50 ≤ x.toNat ∧ x.toNat < buf.toNat + 88 ∨ buf.toNat + 139 ≤ x.toNat → s2.mem x = s.mem x :=
    fun x hx => (hI0s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans (hM0s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega))
  have hTail : ∀ (nInfos : UInt64) (sMid : SvmState),
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sMid.mem x = s.mem x) →
      sMid.stackSp = buf → sMid.cpiHandler = hCpi →
      (∀ c : UInt64, c.toNat + 8 ≤ 51 → memReadU64 sMid.mem (buf + 88 + c) = s2.readU64 (buf + 88 + c)) →
      sMid.readU64 buf = AccountView.keyPtr matcherProg → sMid.readU64 (buf + 8) = buf + 40 →
      sMid.readU64 (buf + 16) = nInfos → sMid.readU64 (buf + 24) = reqPtr →
      (let inv := decodeCpiInvocation sMid.mem buf (buf + 88) nInfos 0 0 sMid.callerProgramId sMid.txDataAllocated
       (∀ idx info, cpiCalleeIsSigner sMid.mem inv idx info = false) ∧
       (∀ info ∈ inv.infos, cpiMetaAllowsWrite sMid.mem inv info = true →
         info = { infoPtr := buf + 88, keyPtr := memReadU64 sMid.mem (buf + 88), lamportsPtr := memReadU64 sMid.mem (buf + 88 + 8),
                  dataLen := memReadU64 sMid.mem (buf + 88 + 16), dataPtr := memReadU64 sMid.mem (buf + 88 + 24),
                  ownerPtr := memReadU64 sMid.mem (buf + 88 + 32), isSigner := sMid.mem (buf + 88 + 48) != 0, isWritable := sMid.mem (buf + 88 + 49) != 0 })) →
      sysInvokeSignedC buf (buf + 88) nInfos 0 0 sMid = .ok 0 s' →
      s'.stackSp = s.stackSp - 256 ∧ (∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → s'.mem a = s.mem a) ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ (matcherCtx.toNat + 40 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240) → s'.mem a = s.mem a) := by
    intro nInfos sMid hMidOut hMidSp hMidCpi hMidI0Rd64 hIx0 hIx8 hIx16 hIx24 ⟨hNoSig, hOnlyWrt⟩ hSys
    let inv := decodeCpiInvocation sMid.mem buf (buf + 88) nInfos 0 0 sMid.callerProgramId sMid.txDataAllocated
    have hInvProg : inv.progKeyPtr = AccountView.keyPtr matcherProg := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIx0
    have hInvDP : inv.dataPtr = reqPtr := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIx24
    have hNe1 : sMid.mem inv.dataPtr ≠ 1 := by rw [hInvDP, hMidOut reqPtr hReqHi, hReqOp]; decide
    have hNe18 : sMid.mem inv.dataPtr ≠ 18 := by rw [hInvDP, hMidOut reqPtr hReqHi, hReqOp]; decide
    have h80 : (matcherCtx + ABI.accDataLenOffset).toNat = matcherCtx.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    have hMidMcDL : sMid.readU64 (matcherCtx + ABI.accDataLenOffset) = s.readU64 (matcherCtx + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_eq (by omega) fun b hb => hMidOut _ (by rw [u64_add_ofNat_toNat_noWrap (by omega), h80]; omega)
    have hMpEq : readPubkey sMid (AccountView.keyPtr matcherProg) = accKey s matcherProg :=
      readPubkey_eq_of_memEqRange (by rw [keyPtr_toNat_of_lt (by omega)]; omega) fun x hx => hMidOut x (by unfold inSpan at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega)
    have hF := cpiPolicyAgave_single_writable_no_signer_frame hPol hMidCpi hSys hInvProg hNe1 hNe18 hNoSig (by rw [hMpEq]; exact hNotSelf) hOnlyWrt
      ((hMidI0Rd64 32 (by decide)).trans hI0s.2.2.2.2.2.2.2.2.1) ((hMidI0Rd64 8 (by decide)).trans hI0s.2.2.2.2.2.1)
      (by rw [hMidI0Rd64 16 (by decide), hI0s.2.2.2.2.2.2.1, hMidMcDL]; exact readU64_eq_of_mem_eq (by omega) fun b hb => hM0s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [u64_add_ofNat_toNat_noWrap (by omega), h80]; omega))
      ((hMidI0Rd64 24 (by decide)).trans hI0s.2.2.2.2.2.2.2.1) (callerStackHi := s.stackSp) (by dsimp only; omega) (by omega) hMcOk.1 (by rw [hMidMcDL]; exact hMcOk.2)
    rw [hMidSp, hMidMcDL] at hF
    exact ⟨hF.2.2.1, fun a ha1 ha2 => (hF.2.2.2.1 a ha1 ha2).trans (hMidOut a ha1), fun a ha1 ha2 => (hF.2.2.2.2 a ha1 ha2).trans (hMidOut a (by omega))⟩
  rcases hNInfos with hN1 | hN3
  · rw [hN1] at hok; rw [ite_eq_right (fun h => absurd h (by decide : ¬ ((1 : UInt64) ≥ 2)))] at hok; dsimp only at hok
    rw [ite_eq_right (fun h => absurd h (by decide : ¬ ((1 : UInt64) == 3) = true))] at hok
    rcases (bind_ok_iff ..).mp hok with ⟨_, sMid, hIx, hok⟩; rcases (bind_ok_iff ..).mp hok with ⟨rc, sSys, hSys, hReq⟩
    rw [require_ok_iff] at hReq; rcases hReq with ⟨hRc0, hs'⟩; subst sSys; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
    have hIxs := writeInstruction_ok_spec buf (AccountView.keyPtr matcherProg) (buf + 40) 1 reqPtr (packedMeta >>> 8) s2 sMid (by omega) hIx
    have hM0Sig : sMid.mem (buf + 40 + 9) = 0 := by
      have hB49 := hBAdd 40 9 (by decide)
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI0s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM0s.2.2.2.2.2.2.1
    apply hTail 1 sMid (fun x hx => (hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans (h2Out x (Or.inr (Or.inr (by omega)))))
      (hIxs.1.trans (hI0s.1.trans hM0s.1)) ((hIxs.2.1.trans (hI0s.2.1.trans hM0s.2.1)).trans hCpiEq)
      (fun c hc => by rw [memReadU64_eq_readU64]; apply readU64_eq_of_mem_eq (by rw [hBAdd 88 c (by omega)]; omega); intro b hb; exact hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [u64_add_ofNat_toNat_noWrap (by rw [hBAdd 88 c (by omega)]; omega), hBAdd 88 c (by omega)]; omega))
      hIxs.2.2.2.2.1 hIxs.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.2.1 ⟨?_, ?_⟩ hSys
    · intro idx info; unfold cpiCalleeIsSigner
      have hMP : (decodeCpiInvocation sMid.mem buf (buf + 88) 1 0 0 sMid.callerProgramId sMid.txDataAllocated).metasPtr = buf + 40 := by dsimp only [decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.1
      have hML : (decodeCpiInvocation sMid.mem buf (buf + 88) 1 0 0 sMid.callerProgramId sMid.txDataAllocated).metasLen = 1 := by dsimp only [decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.2.1
      split; · rfl
      · rw [hMP, hML, show (1 : UInt64).toNat = 1 from rfl]; unfold decodeCpiMetas decodeCpiMetas; cases idx with | zero => simp [hM0Sig] | succ _ => rfl
    · intro info hMem _; dsimp only [decodeCpiInvocation] at hMem; rw [show (1 : UInt64).toNat = 1 from rfl] at hMem; unfold decodeCpiInfos decodeCpiInfos at hMem; exact List.mem_singleton.mp hMem
  · have ⟨hExLo, hExNW, hLpLo, hLpNW, hExNe, hLpNe⟩ := hExtra3 hN3
    rw [hN3] at hok; simp only [show (3 : UInt64) ≥ 2 by decide, show ((3 : UInt64) == 3) = true by decide, ↓reduceIte] at hok
    have hM0_p2 : memReadU64 s2.mem (buf + 40) = AccountView.keyPtr matcherCtx := by
      rw [memReadU64_eq_readU64]; refine (readU64_eq_of_mem_eq (by rw [hB40]; omega) fun b hb => ?_).trans hM0s.2.2.2.2.1
      have hA : (buf + 40 + UInt64.ofNat b).toNat = buf.toNat + 40 + b := by rw [u64_add_ofNat_toNat_noWrap (by rw [hB40, h40n]; omega), hB40, h40n]
      exact hI0s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hB88, h88n]; omega)
    have hM0_sg2 : s2.mem (buf + 40 + 9) = 0 := by
      have hA := hBAdd 40 9 (by decide)
      rw [hI0s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [hB88, h88n, hA, h40n, h9n]; omega)]; exact hM0s.2.2.2.2.2.2.1
    exact cpiCallMatcher_agave_branch3 matcherProg matcherCtx extraAcc lpPfl reqPtr buf packedMeta s s2 s'
      (hI0s.1.trans hM0s.1) ((hI0s.2.1.trans hM0s.2.1).trans hCpiEq) hBufN hSpLo hSpHi hMcOk.1 (by omega)
      hExLo hExNW hLpLo hLpNW hExNe hLpNe hM0_p2 hM0_sg2 h2Out hTail hok

private theorem prepMatcherOffersLoop_min_spec
    {sOrig : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64} (hv : ValidSerializedInput sOrig ACC_MEM_LO specs ixLen)
    (dex progId ixPtr mktArr reqBuf ctxBuf k curSlot : Ptr) (hk : k.toNat ≤ 8) (hLen : 6 + k.toNat ≤ specs.length)
    (hMktArrLo : 64 ≤ mktArr.toNat ∧ mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hReqBufLo : 416 ≤ reqBuf.toNat ∧ reqBuf.toNat + 416 ≤ STACK_MEM_HI.toNat)
    (hCtxLo : 56 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hDisjCM : ctxBuf.toNat + 56 ≤ mktArr.toNat ∨ mktArr.toNat + 64 ≤ ctxBuf.toNat)
    (hDisjCR : ctxBuf.toNat + 56 ≤ reqBuf.toNat ∨ reqBuf.toNat + 416 ≤ ctxBuf.toNat)
    (hDisjMR : mktArr.toNat + 64 ≤ reqBuf.toNat ∨ reqBuf.toNat + 416 ≤ mktArr.toNat)
    (i : UInt64) (hi : i.toNat ≤ k.toNat) (ret : Ptr) (s s' : SvmState)
    (hAccEq : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = sOrig.mem x)
    (hCtx0 : s.readU64 (ctxBuf + 0) = AccountView.keyPtr dex) (hCtx8 : s.readU64 (ctxBuf + 8) = progId)
    (hCtx16 : s.readU64 (ctxBuf + 16) = ixPtr) (hCtx24 : s.readU64 (ctxBuf + 24) = mktArr)
    (hCtx32 : s.readU64 (ctxBuf + 32) = reqBuf) (hCtx40 : s.readU64 (ctxBuf + 40) = k) (hCtx48 : s.readU64 (ctxBuf + 48) = curSlot)
    (hProgOk : ACC_MEM_LO.toNat ≤ progId.toNat ∧ progId.toNat + 32 ≤ 2 ^ 64) (hDexOk : ACC_MEM_LO.toNat ≤ dex.toNat ∧ dex.toNat + 88 ≤ 2 ^ 64)
    (hPrev : ∀ j0 : Nat, j0 < i.toNat → s.readU64 (mktArr + UInt64.ofNat (j0 * 8)) = accPtr ACC_MEM_LO specs (6 + j0))
    (hok : Program.prepMatcherOffersLoop (accPtr ACC_MEM_LO specs (6 + i.toNat)) ctxBuf i s = .ok ret s') :
    ret = accPtr ACC_MEM_LO specs (6 + k.toNat) ∧ s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧ AccMemUnchanged s s' ∧
    (∀ x : UInt64, (x.toNat < reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ x.toNat) → (x.toNat < mktArr.toNat + i.toNat * 8 ∨ mktArr.toNat + 64 ≤ x.toNat) → s'.mem x = s.mem x) ∧
    (∀ j : Nat, i.toNat ≤ j → (hj : j < k.toNat) →
      let m := accPtr ACC_MEM_LO specs (6 + j); let hjS : 6 + j < specs.length := by omega
      (specs[6 + j]'hjS).isDup = false ∧ (specs[6 + j]'hjS).isWritable ≠ 0 ∧ accOwner sOrig m = readPubkey sOrig progId ∧
      sOrig.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧ sOrig.readU32 (AccountView.dataPtr m + 0) = MAGIC_MARKET ∧
      readPubkey sOrig (AccountView.dataPtr m + MktOff.dex) = accKey sOrig dex ∧ s'.readU64 (mktArr + UInt64.ofNat (j * 8)) = m) := by
  have hHiLt := STACK_MEM_HI.toNat_lt; have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h8n : (8 : UInt64).toNat = 8 := rfl; have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold Program.prepMatcherOffersLoop at hok
  by_cases hLt8 : i < MAX_LEGS
  · simp only [hLt8, ↓reduceDIte] at hok; have hok := bind_loadU64_ok hok; rw [hCtx40] at hok
    by_cases hLtK : i < k
    · simp only [hLtK, ↓reduceIte] at hok; have hiLtK : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hLtK; have hiS : 6 + i.toNat < specs.length := by omega
      let m := accPtr ACC_MEM_LO specs (6 + i.toNat)
      have hok := bind_loadU64_ok hok; rw [hCtx0] at hok; have hok := bind_loadU64_ok hok; rw [hCtx8] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx16] at hok; have hok := bind_loadU64_ok hok; rw [hCtx24] at hok; have hok := bind_loadU64_ok hok; rw [hCtx32] at hok
      rcases (bind_ok_iff ..).mp hok with ⟨mkB, _, hMkB, hok⟩; unfold rawLoadU8 at hMkB; cases hMkB
      have ⟨hNdB, hok⟩ := bind_require_ok hok
      have hSlotLo : ACC_MEM_LO.toNat ≤ m.toNat := by rw [hv.accPtr_toNat (Nat.le_of_lt hiS)]; have := hv.aboveAccLo; omega
      have hNd : (specs[6 + i.toNat]'hiS).isDup = false := nonDup_of_marker_on_validInput hv hiS (by rw [← hAccEq m hSlotLo]; exact beq_iff_eq.mp hNdB)
      have hV := hv.slotsValid (6 + i.toNat) hiS; unfold ValidAccSlot at hV; simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hV
      have hBnd := accStride_bounds (specs[6 + i.toNat]'hiS).dataLen hV.2.2.2.2.2.2.2.2
      have hStr : (specs[6 + i.toNat]'hiS).stride = ((specs[6 + i.toNat]'hiS).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by unfold SerializedAccSpec.stride; simp [hNd]
      have hNoW := hv.noWrap; unfold totalAccsBytes at hNoW
      have hSlotNW : m.toNat + 88 + (specs[6 + i.toNat]'hiS).dataLen.toNat + 10240 < 2 ^ 64 := by
        have hp : m.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs (6 + i.toNat) := hv.accPtr_toNat (Nat.le_of_lt hiS)
        have hSu := accOffsetNat_succ hiS
        have hMo := accOffsetNat_mono (Nat.succ_le_of_lt hiS) (Nat.le_refl specs.length); rw [Nat.succ_eq_add_one] at hMo
        have := hv.aboveAccLo; rw [hStr] at hSu; omega
      have hEqRd64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → s.readU64 p = sOrig.readU64 p := fun p h1 h2 => readU64_eq_of_memEqRange h2 fun x hx => hAccEq x (by unfold inSpan at hx; omega)
      have hEqPk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey s p = readPubkey sOrig p := fun p h1 h2 => readPubkey_eq_of_memEqRange h2 fun x hx => hAccEq x (by unfold inSpan at hx; omega)
      rcases bind_pureM_ok (pureM_prog_requireWritable _) hok with ⟨_, hWrtOk, hok⟩
      have hWrt : (specs[6 + i.toNat]'hiS).isWritable ≠ 0 := fun h0 => by
        have hW := ((prog_requireWritable_ok_iff _ _ _).mp hWrtOk).1
        have h2 : (m + ABI.accIsWritableOffset).toNat = m.toNat + 2 := u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)
        exact hW ((hAccEq (m + ABI.accIsWritableOffset) (by omega)).trans (hV.2.2.1.trans h0))
      rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hok with ⟨_, hCh, hok⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp hCh with ⟨hOwnS, hLenS, hMagS, _⟩
      have hOwnPtr : (AccountView.ownerPtr m).toNat = m.toNat + 40 := ownerPtr_toNat_of_lt (by omega)
      have hDL80 : (m + ABI.accDataLenOffset).toNat = m.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hDP88 : (AccountView.dataPtr m).toNat = m.toNat + 88 := dataPtr_toNat_of_lt (by omega)
      have hOwnEq : accOwner sOrig m = readPubkey sOrig progId := by unfold accOwner; rw [← hEqPk (AccountView.ownerPtr m) (by omega) (by omega)]; exact hOwnS.trans (hEqPk _ hProgOk.1 hProgOk.2)
      have hLenEq : sOrig.readU64 (m + ABI.accDataLenOffset) = MktOff.size := by rw [← hEqRd64 _ (by omega) (by omega)]; exact hLenS
      have hMagEq : sOrig.readU32 (AccountView.dataPtr m + 0) = MAGIC_MARKET := by rw [← readU32_eq_of_memEqRange (s1 := s) (s2 := sOrig) (by rw [u64_add_0]; omega) fun x hx => hAccEq x (by unfold inSpan at hx; rw [u64_add_0] at hx; omega)]; exact hMagS
      have hSpecDL : (specs[6 + i.toNat]'hiS).dataLen = MktOff.size := by rw [← hV.2.2.2.2.2.2.2.1]; exact hLenEq
      have hMktNW : m.toNat + 88 + MktOff.size.toNat < 2 ^ 64 := by rw [← hSpecDL]; omega
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hok with ⟨_, hDexOkM, hok⟩
      have hDexEq : readPubkey sOrig (AccountView.dataPtr m + MktOff.dex) = accKey sOrig dex := by
        have hS := ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hDexOkM).1; have hKD : (AccountView.keyPtr dex).toNat = dex.toNat + 8 := keyPtr_toNat_of_lt (by omega)
        have hMD : (AccountView.dataPtr m + MktOff.dex).toNat = m.toNat + 88 + MktOff.dex.toNat := by rw [u64_add_toNat_noWrap (by rw [hDP88]; have : MktOff.dex.toNat = 16 := rfl; have : MktOff.size.toNat = 464 := rfl; omega), hDP88]
        unfold accKey; rw [← hEqPk _ (by omega) (by have : MktOff.dex.toNat = 16 := rfl; have : MktOff.size.toNat = 464 := rfl; omega), ← hS, hEqPk _ (by omega) (by omega)]
      have hok := bind_loadU64_ok hok; rcases (bind_ok_iff ..).mp hok with ⟨_, sDist, hDistOk, hok⟩
      rw [checkDistinctMarketIdLoop_pure _ _ _ _ _ _ (by omega) hDistOk] at hok
      have hi8 : (i * 8).toNat = i.toNat * 8 := by rw [UInt64.toNat_mul, h8n, Nat.mod_eq_of_lt (by omega)]
      have hMktI : (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 := by rw [u64_add_toNat_noWrap (by rw [hi8]; omega), hi8]
      rcases (bind_ok_iff ..).mp hok with ⟨_, s1, hs1, hok⟩; obtain ⟨sp1, cp1, _, rMktI, mMktI⟩ := statePres_storeU64' (by omega) hs1
      have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      have ⟨_, hok⟩ := bind_require_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      have hi48 : (i * 48).toNat = i.toNat * 48 := by rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hROff : (reqBuf + 32 + i * 48).toNat = reqBuf.toNat + 32 + i.toNat * 48 := by
        have h32 : (reqBuf + 32).toNat = reqBuf.toNat + 32 := u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
        rw [u64_add_toNat_noWrap (by omega), h32, hi48]
      have hROffAdd : ∀ c : UInt64, c.toNat ≤ 48 → (reqBuf + 32 + i * 48 + c).toNat = reqBuf.toNat + 32 + i.toNat * 48 + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hROff]
      rcases (bind_ok_iff ..).mp hok with ⟨_, s2, hs2, hok⟩; obtain ⟨sp2, cp2, _, m2⟩ := statePres_storeU8' hs2
      rcases (bind_ok_iff ..).mp hok with ⟨_, s3, hs3, hok⟩; obtain ⟨sp3, cp3, _, m3⟩ := statePres_storeU8' hs3
      rcases (bind_ok_iff ..).mp hok with ⟨_, s4, hs4, hok⟩; obtain ⟨sp4, cp4, _, m4⟩ := statePres_storeU8' hs4
      rcases (bind_ok_iff ..).mp hok with ⟨_, s5, hs5, hok⟩; obtain ⟨sp5, cp5, _, _, m5⟩ := statePres_storeU64' (by rw [hROffAdd 8 (by decide)]; omega) hs5
      rcases (bind_ok_iff ..).mp hok with ⟨_, s6, hs6, hok⟩; obtain ⟨sp6, cp6, _, _, m6⟩ := statePres_storeU64' (by rw [hROffAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega) hs6
      rcases (bind_ok_iff ..).mp hok with ⟨_, s7, hs7, hok⟩; obtain ⟨sp7, cp7, _, _, m7⟩ := statePres_storeU64' (by rw [hROffAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega) hs7
      have hok := bind_loadU64_ok hok
      rcases (bind_ok_iff ..).mp hok with ⟨_, s8, hs8, hok⟩; obtain ⟨sp8, cp8, _, _, m8⟩ := statePres_storeU64' (by rw [hROffAdd 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) hs8
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      rcases (bind_ok_iff ..).mp hok with ⟨_, s9, hs9, hok⟩; obtain ⟨sp9, cp9, _, _, m9⟩ := statePres_storeU64' (by rw [hROffAdd 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) hs9
      have hS9Frame : ∀ x : UInt64, (x.toNat < reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ x.toNat) → s9.mem x = s1.mem x := fun x hx => by
        have h0n : (0 : UInt64).toNat = 0 := rfl; have h1n : (1 : UInt64).toNat = 1 := rfl; have h2n : (2 : UInt64).toNat = 2 := rfl
        have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
        have h32n : (32 : UInt64).toNat = 32 := rfl; have h40n : (40 : UInt64).toNat = 40 := rfl
        rw [m9 x (by unfold inSpanNat; rw [hROffAdd 40 (by decide)]; omega), m8 x (by unfold inSpanNat; rw [hROffAdd 32 (by decide)]; omega),
            m7 x (by unfold inSpanNat; rw [hROffAdd 24 (by decide)]; omega), m6 x (by unfold inSpanNat; rw [hROffAdd 16 (by decide)]; omega),
            m5 x (by unfold inSpanNat; rw [hROffAdd 8 (by decide)]; omega),
            m4 x (fun h => by have := congrArg UInt64.toNat h; rw [hROffAdd 2 (by decide)] at this; omega),
            m3 x (fun h => by have := congrArg UInt64.toNat h; rw [hROffAdd 1 (by decide)] at this; omega),
            m2 x (fun h => by have := congrArg UInt64.toNat h; rw [hROffAdd 0 (by decide)] at this; omega)]
      have hS9Sp : s9.stackSp = s.stackSp := by rw [sp9, sp8, sp7, sp6, sp5, sp4, sp3, sp2]; exact sp1
      have hS9Cpi : s9.cpiHandler = s.cpiHandler := by rw [cp9, cp8, cp7, cp6, cp5, cp4, cp3, cp2]; exact cp1
      have hS9Acc : AccMemUnchanged s s9 := fun x hx => by rw [hS9Frame x (Or.inr (by omega)), mMktI x (by unfold inSpanNat; omega)]
      have hS9Orig : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s9.mem x = sOrig.mem x := fun x hx => (hS9Acc x (by omega)).trans (hAccEq x hx)
      rcases (bind_ok_iff ..).mp hok with ⟨nxt, s10, hNxt, hok⟩; have hs10 := PureM.nextCursor m s9 nxt s10 hNxt; subst s10
      have hNxtEq : nxt = accPtr ACC_MEM_LO specs (6 + (i + 1).toNat) := by
        have hNxtOrig := hv.nextCursor_at hiS; rw [nextCursor_ok_iff] at hNxt hNxtOrig
        have hEqU8 : s9.readU8 m = sOrig.readU8 m := hS9Orig m hSlotLo
        have hEqDL : s9.readU64 (m + ABI.accDataLenOffset) = sOrig.readU64 (m + ABI.accDataLenOffset) := readU64_eq_of_mem_eq (by omega) fun o ho =>
          hS9Orig _ (by rw [u64_add_ofNat_toNat_noWrap (by omega), hDL80]; omega)
        have h1 : (1 : UInt64).toNat = 1 := rfl; have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
        rw [hi1, ← Nat.add_assoc, hNxt.2, hEqU8, hEqDL, ← hNxtOrig.2]
      subst hNxtEq
      have hS9Ctx : ∀ x : UInt64, ctxBuf.toNat ≤ x.toNat → x.toNat < ctxBuf.toNat + 56 → s9.mem x = s.mem x := fun x hx1 hx2 => by
        rw [hS9Frame x (by rcases hDisjCR with h | h <;> omega), mMktI x (by unfold inSpanNat; rcases hDisjCM with h | h <;> omega)]
      have hCtxRd : ∀ o : UInt64, o.toNat + 8 ≤ 56 → s9.readU64 (ctxBuf + o) = s.readU64 (ctxBuf + o) := fun o ho =>
        readU64_eq_of_mem_eq (by rw [u64_add_toNat_noWrap (by omega)]; omega) fun b hb => hS9Ctx _
          (by rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega)]; omega), u64_add_toNat_noWrap (by omega)]; omega)
          (by rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega)]; omega), u64_add_toNat_noWrap (by omega)]; omega)
      have h1 : (1 : UInt64).toNat = 1 := rfl; have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
      have hPrev9 : ∀ j0 : Nat, j0 < (i + 1).toNat → s9.readU64 (mktArr + UInt64.ofNat (j0 * 8)) = accPtr ACC_MEM_LO specs (6 + j0) := fun j0 hj0 => by
        by_cases hEqJ : j0 = i.toNat
        · subst hEqJ; have hOf : UInt64.ofNat (i.toNat * 8) = i * 8 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hi8])
          rw [hOf]; refine (readU64_eq_of_mem_eq (by rw [hMktI]; omega) fun b hb => hS9Frame _ (by rw [u64_add_ofNat_toNat_noWrap (by rw [hMktI]; omega), hMktI]; rcases hDisjMR with h | h <;> omega)).trans rMktI
        · refine (readU64_eq_of_mem_eq (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega) fun b hb => ?_).trans (hPrev j0 (by omega))
          have hA : (mktArr + UInt64.ofNat (j0 * 8) + UInt64.ofNat b).toNat = mktArr.toNat + j0 * 8 + b := by rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega), u64_add_ofNat_toNat_noWrap (by omega)]
          rw [hS9Frame _ (by rcases hDisjMR with h | h <;> omega), mMktI _ (by unfold inSpanNat; omega)]
      have hRec := prepMatcherOffersLoop_min_spec hv dex progId ixPtr mktArr reqBuf ctxBuf k curSlot hk hLen hMktArrLo hReqBufLo hCtxLo hDisjCM hDisjCR hDisjMR
        (i + 1) (by omega) ret s9 s' hS9Orig ((hCtxRd 0 (by decide)).trans hCtx0) ((hCtxRd 8 (by decide)).trans hCtx8) ((hCtxRd 16 (by decide)).trans hCtx16)
        ((hCtxRd 24 (by decide)).trans hCtx24) ((hCtxRd 32 (by decide)).trans hCtx32) ((hCtxRd 40 (by decide)).trans hCtx40) ((hCtxRd 48 (by decide)).trans hCtx48) hProgOk hDexOk hPrev9 hok
      rcases hRec with ⟨hRet, hSpR, hCpR, hAccR, hReqR, hAllR⟩
      refine ⟨hRet, hSpR.trans hS9Sp, hCpR.trans hS9Cpi, fun x hx => (hAccR x hx).trans (hS9Acc x hx),
        fun x hx1 hx2 => (hReqR x hx1 (by rw [hi1]; omega)).trans ((hS9Frame x hx1).trans (mMktI x (by unfold inSpanNat; omega))), fun j hj1 hj2 => ?_⟩
      by_cases hEqJ : j = i.toNat
      · subst hEqJ; have hOf : UInt64.ofNat (i.toNat * 8) = i * 8 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hi8])
        have hMktEq : s'.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) = m := by
          rw [hOf]; exact (readU64_eq_of_mem_eq (by rw [hMktI]; omega) fun b hb => hReqR _ (by rw [u64_add_ofNat_toNat_noWrap (by rw [hMktI]; omega), hMktI]; rcases hDisjMR with h | h <;> omega)
            (by rw [u64_add_ofNat_toNat_noWrap (by rw [hMktI]; omega), hMktI]; omega)).trans
            ((readU64_eq_of_mem_eq (by rw [hMktI]; omega) fun b hb => hS9Frame _ (by rw [u64_add_ofNat_toNat_noWrap (by rw [hMktI]; omega), hMktI]; rcases hDisjMR with h | h <;> omega)).trans rMktI)
        exact ⟨hNd, hWrt, hOwnEq, hLenEq, hMagEq, hDexEq, hMktEq⟩
      · exact hAllR j (by omega) hj2
    · simp only [hLtK, ↓reduceIte] at hok; cases hok
      have hGeK : ¬ i.toNat < k.toNat := fun h => hLtK (UInt64.lt_iff_toNat_lt.mpr h)
      have hEqIK : i = k := UInt64.toNat_inj.mp (by omega)
      rw [hEqIK]; exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun j hj1 hj2 => by omega⟩
  · have hGe8 : ¬ i.toNat < 8 := fun h => hLt8 (UInt64.lt_iff_toNat_lt.mpr h)
    have hNotLtK : ¬ (i < k) := fun hc => hGe8 (by have := UInt64.lt_iff_toNat_lt.mp hc; omega)
    simp only [hLt8, ↓reduceDIte] at hok; cases hok
    have hEqIK : i = k := UInt64.toNat_inj.mp (by omega)
    rw [hEqIK]; exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun j hj1 hj2 => by omega⟩

private structure Op23MinSetup (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (hCpi : VerifyCpiHandler) (kCnt : Nat) (sf13 : SvmState) (dPre p1Pre p3Pre : ChainAcct) : Prop where
  hkPos : 1 ≤ kCnt
  hkLe : kCnt ≤ 8
  hLen : 6 + kCnt ≤ metas.length
  hNd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; omega)).isDup = false
  hNd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; omega)).isDup = false
  hNd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; omega)).isDup = false
  hNd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; omega)).isDup = false
  hWrt0 : metaIsWritable metas (metas[0]'(by omega)).key = true
  hWrt1 : metaIsWritable metas (metas[1]'(by omega)).key = true
  hWrt3 : metaIsWritable metas (metas[3]'(by omega)).key = true
  hWrt5 : metaIsWritable metas (metas[5]'(by omega)).key = true
  hMcLen : 4 ≤ (c.acctOrEmpty (metas[5]'(by omega)).key).data.size
  hDGet : c.accts (metas[0]'(by omega)).key = some dPre
  hLiveD : isLiveDexAcct df.percProgId dPre
  hP1Get : c.accts (metas[1]'(by omega)).key = some p1Pre
  hLiveP1 : isLivePflAcct df.percProgId p1Pre
  hDexP1 : acctPflDex p1Pre = (metas[0]'(by omega)).key
  hP3Get : c.accts (metas[3]'(by omega)).key = some p3Pre
  hLiveP3 : isLivePflAcct df.percProgId p3Pre
  hDexP3 : acctPflDex p3Pre = (metas[0]'(by omega)).key
  hOwn5Ne : (c.acctOrEmpty (metas[5]'(by omega)).key).owner ≠ df.percProgId
  hMktNd : ∀ j (hj : j < kCnt), ((txAccSpecs c metas signers)[6 + j]'(by rw [txAccSpecs_length]; omega)).isDup = false
  hMktWrt : ∀ j (hj : j < kCnt), metaIsWritable metas (metas[6 + j]'(by omega)).key = true
  hMktPre : ∀ j (hj : j < kCnt), ∃ m, c.accts (metas[6 + j]'(by omega)).key = some m ∧ isLiveMktAcct df.percProgId m ∧ acctMktDex m = (metas[0]'(by omega)).key
  hSf13Sp : sf13.stackSp = STACK_MEM_HI - 912
  hSf13McMag : sf13.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 0) = MAGIC_MRET
  hSf13CpiAcc : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
    ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 40 ≤ a.toNat ∧
       a.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + (c.acctOrEmpty (metas[5]'(by omega)).key).data.size + 10240) →
    sf13.mem a = (serializeTxWithCpi c metas signers ix df.percProgId hCpi).mem a
  hSf13Ctx0 : sf13.readU64 ((STACK_MEM_HI - 576) + 0) = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8
  hSf13Ctx8 : sf13.readU64 ((STACK_MEM_HI - 576) + 8) = STACK_MEM_HI - 104
  hSf13Ctx16 : sf13.readU64 ((STACK_MEM_HI - 576) + 16) = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
  hSf13Ctx24 : sf13.readU64 ((STACK_MEM_HI - 576) + 24) = UInt64.ofNat kCnt
  hSf13Ctx32 : sf13.readU64 ((STACK_MEM_HI - 576) + 32) = STACK_MEM_HI - 912
  hSf13MktArr : ∀ j, j < kCnt → sf13.readU64 ((STACK_MEM_HI - 104) + UInt64.ofNat (j * 8)) = accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)
  hLoop : Program.settleMatcherOffersLoop (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) (STACK_MEM_HI - 576) 0 sf13 = .ok () sPost

private theorem op23_init_bufs_spec
    {sClk sPost : SvmState} {k8 : UInt8} {lpData reqSeq curSlot dexKp progId ixPtr k : Ptr}
    {cont : Ptr → Ptr → Ptr → SolanaM Unit} (hSp : sClk.stackSp = STACK_MEM_HI - 40)
    (hOk : (do
      let mktArr  ← stackAlloc 64
      let reqBuf  ← stackAlloc 416
      let ctxBuf  ← stackAlloc 56
      storeU8  reqBuf 0  2
      storeU8  reqBuf 1  k8
      storeU64 reqBuf 8  (← loadU64 lpData PflOff.capital)
      storeU64 reqBuf 16 curSlot
      storeU64 reqBuf 24 reqSeq
      storeU64 ctxBuf 0  dexKp
      storeU64 ctxBuf 8  progId
      storeU64 ctxBuf 16 ixPtr
      storeU64 ctxBuf 24 mktArr
      storeU64 ctxBuf 32 reqBuf
      storeU64 ctxBuf 40 k
      storeU64 ctxBuf 48 curSlot
      cont mktArr reqBuf ctxBuf) sClk = .ok () sPost) :
    ∃ st12, st12.stackSp = STACK_MEM_HI - 576 ∧ st12.cpiHandler = sClk.cpiHandler ∧
      st12.mem (STACK_MEM_HI - 520) = 2 ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → st12.mem x = sClk.mem x) ∧
      st12.readU64 ((STACK_MEM_HI - 576) + 0) = dexKp ∧
      st12.readU64 ((STACK_MEM_HI - 576) + 8) = progId ∧
      st12.readU64 ((STACK_MEM_HI - 576) + 16) = ixPtr ∧
      st12.readU64 ((STACK_MEM_HI - 576) + 24) = STACK_MEM_HI - 104 ∧
      st12.readU64 ((STACK_MEM_HI - 576) + 32) = STACK_MEM_HI - 520 ∧
      st12.readU64 ((STACK_MEM_HI - 576) + 40) = k ∧
      st12.readU64 ((STACK_MEM_HI - 576) + 48) = curSlot ∧
      cont (STACK_MEM_HI - 104) (STACK_MEM_HI - 520) (STACK_MEM_HI - 576) st12 = .ok () sPost := by
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hAccLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨mktArr, sa1, hAl1, hOk⟩; obtain ⟨hmktEq, hSa1Sp, hSa1Cpi, hSa1Mem⟩ := statePres_stackAlloc' hAl1
  rcases (bind_ok_iff ..).mp hOk with ⟨reqBuf, sa2, hAl2, hOk⟩; obtain ⟨hreqEq, hSa2Sp, hSa2Cpi, hSa2Mem⟩ := statePres_stackAlloc' hAl2
  rcases (bind_ok_iff ..).mp hOk with ⟨ctxBuf, sa3, hAl3, hOk⟩; obtain ⟨hctxEq, hSa3Sp, hSa3Cpi, hSa3Mem⟩ := statePres_stackAlloc' hAl3
  have hmktV : mktArr = STACK_MEM_HI - 104 := by rw [hmktEq, hSp]; decide
  have hreqV : reqBuf = STACK_MEM_HI - 520 := by rw [hreqEq, hSa1Sp, hmktV]; decide
  have hctxV : ctxBuf = STACK_MEM_HI - 576 := by rw [hctxEq, hSa2Sp, hreqV]; decide
  rw [hmktV] at hOk; rw [hreqV] at hOk; rw [hctxV] at hOk
  let reqBufC : Ptr := STACK_MEM_HI - 520; let ctxBufC : Ptr := STACK_MEM_HI - 576
  have hReqBufNat : reqBufC.toNat = 0x300000000 - 520 := by decide
  have hCtxBufNat : ctxBufC.toNat = 0x300000000 - 576 := by decide
  have hReqAdd : ∀ c : UInt64, c.toNat ≤ 32 → (reqBufC + c).toNat = 0x300000000 - 520 + c.toNat := fun c hc =>
    (u64_add_toNat_noWrap (a := reqBufC) (b := c) (by rw [hReqBufNat]; omega)).trans (by rw [hReqBufNat])
  have hCtxAdd : ∀ c : UInt64, c.toNat ≤ 56 → (ctxBufC + c).toNat = 0x300000000 - 576 + c.toNat := fun c hc =>
    (u64_add_toNat_noWrap (a := ctxBufC) (b := c) (by rw [hCtxBufNat]; omega)).trans (by rw [hCtxBufNat])
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st1, h1, hOk⟩
  have h1Req0 : st1.mem reqBufC = 2 := by rw [storeU8_ok_iff] at h1; rw [h1, u64_add_0, mem_writeU8_same]
  obtain ⟨sp1, cp1, _, m1⟩ := statePres_storeU8' h1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st2, h2, hOk⟩; obtain ⟨sp2, cp2, _, m2⟩ := statePres_storeU8' h2
  have hOk := bind_loadU64_ok hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st3, h3, hOk⟩; obtain ⟨sp3, cp3, _, _, m3⟩ := statePres_storeU64' (by rw [hReqAdd 8 (by decide)]; decide) h3
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st4, h4, hOk⟩; obtain ⟨sp4, cp4, _, _, m4⟩ := statePres_storeU64' (by rw [hReqAdd 16 (by decide)]; decide) h4
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st5, h5, hOk⟩; obtain ⟨sp5, cp5, _, _, m5⟩ := statePres_storeU64' (by rw [hReqAdd 24 (by decide)]; decide) h5
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st6, h6, hOk⟩; obtain ⟨sp6, cp6, _, r6, m6⟩ := statePres_storeU64' (by rw [hCtxAdd 0 (by decide)]; decide) h6
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st7, h7, hOk⟩; obtain ⟨sp7, cp7, _, r7, m7⟩ := statePres_storeU64' (by rw [hCtxAdd 8 (by decide)]; decide) h7
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st8, h8, hOk⟩; obtain ⟨sp8, cp8, _, r8, m8⟩ := statePres_storeU64' (by rw [hCtxAdd 16 (by decide)]; decide) h8
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st9, h9, hOk⟩; obtain ⟨sp9, cp9, _, r9, m9⟩ := statePres_storeU64' (by rw [hCtxAdd 24 (by decide)]; decide) h9
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st10, h10, hOk⟩; obtain ⟨sp10, cp10, _, r10, m10⟩ := statePres_storeU64' (by rw [hCtxAdd 32 (by decide)]; decide) h10
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st11, h11, hOk⟩; obtain ⟨sp11, cp11, _, r11, m11⟩ := statePres_storeU64' (by rw [hCtxAdd 40 (by decide)]; decide) h11
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st12, h12, hRest⟩; obtain ⟨sp12, cp12, _, r12, m12⟩ := statePres_storeU64' (by rw [hCtxAdd 48 (by decide)]; decide) h12
  have h0n : (0 : UInt64).toNat = 0 := rfl; have h1n : (1 : UInt64).toNat = 1 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl; have h40n : (40 : UInt64).toNat = 40 := rfl; have h48n : (48 : UInt64).toNat = 48 := rfl
  have hGe520 : ∀ x : UInt64, 0x300000000 - 520 ≤ x.toNat → st12.mem x = st5.mem x := fun x hx => by
    rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega), m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega),
        m10 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), m9 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega),
        m8 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega), m7 x (by unfold inSpanNat; rw [hCtxAdd 8 (by decide)]; omega),
        m6 x (by unfold inSpanNat; rw [hCtxAdd 0 (by decide)]; omega)]
  have hCtxRd : ∀ o : UInt64, o.toNat ≤ 48 → ∀ (stA : SvmState), (∀ x, (ctxBufC + o).toNat ≤ x.toNat → x.toNat < (ctxBufC + o).toNat + 8 → st12.mem x = stA.mem x) → st12.readU64 (ctxBufC + o) = stA.readU64 (ctxBufC + o) := fun o ho stA hEq =>
    readU64_eq_of_mem_eq (by rw [hCtxAdd o (by omega)]; omega) fun b hb =>
      have hAdd : (ctxBufC + o + UInt64.ofNat b).toNat = (ctxBufC + o).toNat + b := u64_add_ofNat_toNat_noWrap (by rw [hCtxAdd o (by omega)]; omega)
      hEq _ (by rw [hAdd]; omega) (by rw [hAdd]; omega)
  refine ⟨st12, by rw [sp12, sp11, sp10, sp9, sp8, sp7, sp6, sp5, sp4, sp3, sp2, sp1, hSa3Sp, hctxV],
    by rw [cp12, cp11, cp10, cp9, cp8, cp7, cp6, cp5, cp4, cp3, cp2, cp1, hSa3Cpi, hSa2Cpi, hSa1Cpi], ?_, fun x hx => ?_,
    (hCtxRd 0 (by decide) st6 fun x hx1 hx2 => by rw [hCtxAdd 0 (by decide)] at hx1 hx2; rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega), m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega), m10 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), m9 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega), m8 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega), m7 x (by unfold inSpanNat; rw [hCtxAdd 8 (by decide)]; omega)]).trans r6,
    (hCtxRd 8 (by decide) st7 fun x hx1 hx2 => by rw [hCtxAdd 8 (by decide)] at hx1 hx2; rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega), m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega), m10 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), m9 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega), m8 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega)]).trans r7,
    (hCtxRd 16 (by decide) st8 fun x hx1 hx2 => by rw [hCtxAdd 16 (by decide)] at hx1 hx2; rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega), m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega), m10 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), m9 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega)]).trans r8,
    (hCtxRd 24 (by decide) st9 fun x hx1 hx2 => by rw [hCtxAdd 24 (by decide)] at hx1 hx2; rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega), m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega), m10 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega)]).trans r9,
    (hCtxRd 32 (by decide) st10 fun x hx1 hx2 => by rw [hCtxAdd 32 (by decide)] at hx1 hx2; rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega), m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega)]).trans r10,
    (hCtxRd 40 (by decide) st11 fun x hx1 hx2 => by rw [hCtxAdd 40 (by decide)] at hx1 hx2; rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega)]).trans r11,
    r12, hRest⟩
  · rw [hGe520 _ (by rw [hReqBufNat]; omega), m5 _ (by unfold inSpanNat; rw [hReqAdd 24 (by decide), hReqBufNat]; omega), m4 _ (by unfold inSpanNat; rw [hReqAdd 16 (by decide), hReqBufNat]; omega), m3 _ (by unfold inSpanNat; rw [hReqAdd 8 (by decide), hReqBufNat]; omega), m2 _ (fun h => by have := congrArg UInt64.toNat h; rw [hReqAdd 1 (by decide), hReqBufNat] at this; omega)]; exact h1Req0
  · rw [hGe520 x (by omega), m5 x (by unfold inSpanNat; rw [hReqAdd 24 (by decide)]; omega), m4 x (by unfold inSpanNat; rw [hReqAdd 16 (by decide)]; omega), m3 x (by unfold inSpanNat; rw [hReqAdd 8 (by decide)]; omega), m2 x (fun h => by have := congrArg UInt64.toNat h; rw [hReqAdd 1 (by decide)] at this; omega), m1 x (fun h => by have := congrArg UInt64.toNat h; rw [hReqAdd 0 (by decide)] at this; omega), hSa3Mem, hSa2Mem, hSa1Mem]

private theorem op23_post_cpi_bufs_spec
    {sCpi sPost : SvmState} (mcData reqSeq n k progId mktArr afterMkts ixPtr dData takerData lpData : Ptr)
    (hSp : sCpi.stackSp = (STACK_MEM_HI - 576) - 256) (hMcLo : 0x300000000 - 520 ≤ (mcData + 0).toNat) (hMcNW : (mcData + 0).toNat + 4 ≤ 2 ^ 64)
    (hOk : (do
      Program.validateMatcherHeader mcData reqSeq
      let trailCnt := if n > 6 + k then n - (6 + k) else 0
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0  progId
      storeU64 freshCtx 8  mktArr
      storeU64 freshCtx 16 k
      storeU64 freshCtx 24 afterMkts
      storeU64 freshCtx 32 trailCnt
      let argsBuf ← stackAlloc 40
      storeU64 argsBuf 32 freshCtx
      storeU64 (STACK_MEM_HI - 576) 0  ixPtr
      storeU64 (STACK_MEM_HI - 576) 8  mktArr
      storeU64 (STACK_MEM_HI - 576) 16 mcData
      storeU64 (STACK_MEM_HI - 576) 24 k
      storeU64 (STACK_MEM_HI - 576) 32 argsBuf
      Program.settleMatcherOffersLoop dData takerData lpData (STACK_MEM_HI - 576) 0) sCpi = .ok () sPost) :
    ∃ sf13, sf13.stackSp = STACK_MEM_HI - 912 ∧
      (∀ x : UInt64, 0x300000000 - 520 ≤ x.toNat → sf13.mem x = sCpi.mem x) ∧
      sf13.readU32 (mcData + 0) = MAGIC_MRET ∧
      sf13.readU64 ((STACK_MEM_HI - 576) + 0) = ixPtr ∧
      sf13.readU64 ((STACK_MEM_HI - 576) + 8) = mktArr ∧
      sf13.readU64 ((STACK_MEM_HI - 576) + 16) = mcData ∧
      sf13.readU64 ((STACK_MEM_HI - 576) + 24) = k ∧
      sf13.readU64 ((STACK_MEM_HI - 576) + 32) = STACK_MEM_HI - 912 ∧
      Program.settleMatcherOffersLoop dData takerData lpData (STACK_MEM_HI - 576) 0 sf13 = .ok () sPost := by
  let ctxBuf : Ptr := STACK_MEM_HI - 576
  have hCtxBufNat : ctxBuf.toNat = 0x300000000 - 576 := by decide
  have hCtxAdd : ∀ c : UInt64, c.toNat ≤ 56 → (ctxBuf + c).toNat = 0x300000000 - 576 + c.toNat := fun c hc =>
    (u64_add_toNat_noWrap (a := ctxBuf) (b := c) (by rw [hCtxBufNat]; omega)).trans (by rw [hCtxBufNat])
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sVal, hValH, hOk⟩; rcases kernel_validateMatcherHeader_spec _ _ sCpi sVal hValH with ⟨hsVal, hMcMagCpi, _, _⟩
  rw [hsVal] at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨freshCtx, sf1, hAf1, hOk⟩; obtain ⟨hFreshEq, hsf1Sp, _, hsf1Mem⟩ := statePres_stackAlloc' hAf1
  have hFreshV : freshCtx = STACK_MEM_HI - 872 := by rw [hFreshEq, hSp]; decide
  have hFreshNat : freshCtx.toNat = 0x300000000 - 872 := by rw [hFreshV]; decide
  have hFreshAdd : ∀ c : UInt64, c.toNat ≤ 40 → (freshCtx + c).toNat = 0x300000000 - 872 + c.toNat := fun c hc =>
    (u64_add_toNat_noWrap (a := freshCtx) (b := c) (by rw [hFreshNat]; omega)).trans (by rw [hFreshNat])
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sf2, hf2, hOk⟩; obtain ⟨sp2, _, _, _, mF2⟩ := statePres_storeU64' (by rw [hFreshAdd 0 (by decide)]; decide) hf2
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sf3, hf3, hOk⟩; obtain ⟨sp3, _, _, _, mF3⟩ := statePres_storeU64' (by rw [hFreshAdd 8 (by decide)]; decide) hf3
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sf4, hf4, hOk⟩; obtain ⟨sp4, _, _, _, mF4⟩ := statePres_storeU64' (by rw [hFreshAdd 16 (by decide)]; decide) hf4
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sf5, hf5, hOk⟩; obtain ⟨sp5, _, _, _, mF5⟩ := statePres_storeU64' (by rw [hFreshAdd 24 (by decide)]; decide) hf5
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sf6, hf6, hOk⟩; obtain ⟨sp6, _, _, _, mF6⟩ := statePres_storeU64' (by rw [hFreshAdd 32 (by decide)]; decide) hf6
  rcases (bind_ok_iff ..).mp hOk with ⟨argsBuf, sf7, hAf7, hOk⟩; obtain ⟨hArgsEq, hsf7Sp, _, hsf7Mem⟩ := statePres_stackAlloc' hAf7
  have hArgsV : argsBuf = STACK_MEM_HI - 912 := by rw [hArgsEq, sp6, sp5, sp4, sp3, sp2, hsf1Sp, hFreshV]; decide
  have hArgsNat : argsBuf.toNat = 0x300000000 - 912 := by rw [hArgsV]; decide
  have hArgsAdd : ∀ c : UInt64, c.toNat ≤ 40 → (argsBuf + c).toNat = 0x300000000 - 912 + c.toNat := fun c hc =>
    (u64_add_toNat_noWrap (a := argsBuf) (b := c) (by rw [hArgsNat]; omega)).trans (by rw [hArgsNat])
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sf8, hf8, hOk⟩; obtain ⟨sp8, _, _, _, mF8⟩ := statePres_storeU64' (by rw [hArgsAdd 32 (by decide)]; decide) hf8
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sf9, hf9, hOk⟩; obtain ⟨sp9, _, _, rC0, mC0⟩ := statePres_storeU64' (by rw [hCtxAdd 0 (by decide)]; decide) hf9
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sf10, hf10, hOk⟩; obtain ⟨sp10, _, _, rC8, mC8⟩ := statePres_storeU64' (by rw [hCtxAdd 8 (by decide)]; decide) hf10
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sf11, hf11, hOk⟩; obtain ⟨sp11, _, _, rC16, mC16⟩ := statePres_storeU64' (by rw [hCtxAdd 16 (by decide)]; decide) hf11
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sf12, hf12, hOk⟩; obtain ⟨sp12, _, _, rC24, mC24⟩ := statePres_storeU64' (by rw [hCtxAdd 24 (by decide)]; decide) hf12
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sf13, hf13, hLoop⟩; obtain ⟨sp13, _, _, rC32, mC32⟩ := statePres_storeU64' (by rw [hCtxAdd 32 (by decide)]; decide) hf13
  have h0n : (0 : UInt64).toNat = 0 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
  have hGe520 : ∀ x : UInt64, 0x300000000 - 520 ≤ x.toNat → sf13.mem x = sCpi.mem x := fun x hx => by
    rw [mC32 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), mC24 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega),
        mC16 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega), mC8 x (by unfold inSpanNat; rw [hCtxAdd 8 (by decide)]; omega),
        mC0 x (by unfold inSpanNat; rw [hCtxAdd 0 (by decide)]; omega), mF8 x (by unfold inSpanNat; rw [hArgsAdd 32 (by decide)]; omega), hsf7Mem,
        mF6 x (by unfold inSpanNat; rw [hFreshAdd 32 (by decide)]; omega), mF5 x (by unfold inSpanNat; rw [hFreshAdd 24 (by decide)]; omega),
        mF4 x (by unfold inSpanNat; rw [hFreshAdd 16 (by decide)]; omega), mF3 x (by unfold inSpanNat; rw [hFreshAdd 8 (by decide)]; omega),
        mF2 x (by unfold inSpanNat; rw [hFreshAdd 0 (by decide)]; omega), hsf1Mem]
  have hCtxRd : ∀ o : UInt64, o.toNat ≤ 32 → ∀ (stA : SvmState), (∀ x, (ctxBuf + o).toNat ≤ x.toNat → x.toNat < (ctxBuf + o).toNat + 8 → sf13.mem x = stA.mem x) → sf13.readU64 (ctxBuf + o) = stA.readU64 (ctxBuf + o) := fun o ho stA hEq =>
    readU64_eq_of_mem_eq (by rw [hCtxAdd o (by omega)]; omega) fun b hb =>
      have hAdd : (ctxBuf + o + UInt64.ofNat b).toNat = (ctxBuf + o).toNat + b := u64_add_ofNat_toNat_noWrap (by rw [hCtxAdd o (by omega)]; omega)
      hEq _ (by rw [hAdd]; omega) (by rw [hAdd]; omega)
  have hMcMag : sf13.readU32 (mcData + 0) = MAGIC_MRET :=
    (readU32_eq_of_mem_eq hMcNW fun b hb => hGe520 _ (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega)).trans hMcMagCpi
  exact ⟨sf13, by rw [sp13, sp12, sp11, sp10, sp9, sp8, hsf7Sp]; exact hArgsV, hGe520, hMcMag,
    (hCtxRd 0 (by decide) sf9 fun x hx1 hx2 => by rw [hCtxAdd 0 (by decide)] at hx1 hx2; rw [mC32 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), mC24 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega), mC16 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega), mC8 x (by unfold inSpanNat; rw [hCtxAdd 8 (by decide)]; omega)]).trans rC0,
    (hCtxRd 8 (by decide) sf10 fun x hx1 hx2 => by rw [hCtxAdd 8 (by decide)] at hx1 hx2; rw [mC32 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), mC24 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega), mC16 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega)]).trans rC8,
    (hCtxRd 16 (by decide) sf11 fun x hx1 hx2 => by rw [hCtxAdd 16 (by decide)] at hx1 hx2; rw [mC32 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), mC24 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega)]).trans rC16,
    (hCtxRd 24 (by decide) sf12 fun x hx1 hx2 => by rw [hCtxAdd 24 (by decide)] at hx1 hx2; rw [mC32 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega)]).trans rC24,
    rC32.trans hArgsV, hLoop⟩

private structure Op23MinPrefix (progId : Pubkey) (hCpi : VerifyCpiHandler) (s sPost : SvmState)
    (specs : List SerializedAccSpec) (ixLen : UInt64) : Type where
  k : UInt64
  curSlot : UInt64
  afterMkts : Ptr
  sPrep : SvmState
  hkPos : 1 ≤ k.toNat
  hkLe : k.toNat ≤ 8
  hLen6k : 6 + k.toNat ≤ specs.length
  hKEq : k = (s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toUInt64
  hNd0 : (specs[0]'(by omega)).isDup = false
  hNd1 : (specs[1]'(by omega)).isDup = false
  hNd3 : (specs[3]'(by omega)).isDup = false
  hNd4 : (specs[4]'(by omega)).isDup = false
  hNd5 : (specs[5]'(by omega)).isDup = false
  hWrt0 : s.readU8 (accPtr ACC_MEM_LO specs 0 + ABI.accIsWritableOffset) ≠ 0
  hWrt1 : s.readU8 (accPtr ACC_MEM_LO specs 1 + ABI.accIsWritableOffset) ≠ 0
  hWrt3 : s.readU8 (accPtr ACC_MEM_LO specs 3 + ABI.accIsWritableOffset) ≠ 0
  hWrt5 : s.readU8 (accPtr ACC_MEM_LO specs 5 + ABI.accIsWritableOffset) ≠ 0
  hOwn0 : accOwner s (accPtr ACC_MEM_LO specs 0) = progId
  hOwn1 : accOwner s (accPtr ACC_MEM_LO specs 1) = progId
  hOwn3 : accOwner s (accPtr ACC_MEM_LO specs 3) = progId
  hLen0 : s.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) = DexOff.size
  hLen1 : s.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset) = PflOff.size
  hLen3 : s.readU64 (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) = PflOff.size
  hMag0 : s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) = MAGIC_DEX
  hMag1 : s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + 0) = MAGIC_PORTFOLIO
  hMag3 : s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 0) = MAGIC_PORTFOLIO
  hDex1 : readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.dex) = accKey s (accPtr ACC_MEM_LO specs 0)
  hDex3 : readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.dex) = accKey s (accPtr ACC_MEM_LO specs 0)
  hMpNe : accKey s (accPtr ACC_MEM_LO specs 4) ≠ progId
  hOwn5 : accOwner s (accPtr ACC_MEM_LO specs 5) = accKey s (accPtr ACC_MEM_LO specs 4)
  hMcLen : 16 + k.toNat * 16 ≤ (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat
  hPrepSp : sPrep.stackSp = STACK_MEM_HI - 576
  hPrepCpi : sPrep.cpiHandler = hCpi
  hPrepReq0 : sPrep.mem (STACK_MEM_HI - 520) = 2
  hPrepAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s.mem x
  hAfterEq : afterMkts = accPtr ACC_MEM_LO specs (6 + k.toNat)
  hPrepMkts : ∀ j : Nat, 0 ≤ j → (hjK : j < k.toNat) →
    (specs[6 + j]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjK 6) hLen6k)).isDup = false ∧
    (specs[6 + j]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjK 6) hLen6k)).isWritable ≠ 0 ∧
    accOwner s (accPtr ACC_MEM_LO specs (6 + j)) = progId ∧
    s.readU64 (accPtr ACC_MEM_LO specs (6 + j) + ABI.accDataLenOffset) = MktOff.size ∧
    s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + 0) = MAGIC_MARKET ∧
    readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + MktOff.dex) = accKey s (accPtr ACC_MEM_LO specs 0) ∧
    sPrep.readU64 ((STACK_MEM_HI - 104) + UInt64.ofNat (j * 8)) = accPtr ACC_MEM_LO specs (6 + j)
  hTail : (if UInt64.ofNat specs.length ≥ 7 + k then do
      SolanaM.require ((← rawLoadU8 (accPtr ACC_MEM_LO specs (6 + k.toNat))) == ABI.nonDupMarker) PErr.aliasedAccounts
      Program.cpiCallMatcher (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5)
        (accPtr ACC_MEM_LO specs (6 + k.toNat)) (accPtr ACC_MEM_LO specs 3) (STACK_MEM_HI - 520) (((32 + k * 48) <<< 8) ||| 3)
      Program.validateMatcherHeader (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)) (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 8) + 1)
      let trailCnt := if UInt64.ofNat specs.length > 6 + k then UInt64.ofNat specs.length - (6 + k) else 0
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen)
      storeU64 freshCtx 8 (STACK_MEM_HI - 104)
      storeU64 freshCtx 16 k
      storeU64 freshCtx 24 (accPtr ACC_MEM_LO specs (6 + k.toNat))
      storeU64 freshCtx 32 trailCnt
      let argsBuf ← stackAlloc 40
      storeU64 argsBuf 32 freshCtx
      storeU64 (STACK_MEM_HI - 576) 0 (afterAccsPtr ACC_MEM_LO specs + 8)
      storeU64 (STACK_MEM_HI - 576) 8 (STACK_MEM_HI - 104)
      storeU64 (STACK_MEM_HI - 576) 16 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5))
      storeU64 (STACK_MEM_HI - 576) 24 k
      storeU64 (STACK_MEM_HI - 576) 32 argsBuf
      Program.settleMatcherOffersLoop (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)) (STACK_MEM_HI - 576) 0
    else do
      Program.cpiCallMatcher (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) 0 0 (STACK_MEM_HI - 520) (((32 + k * 48) <<< 8) ||| 1)
      Program.validateMatcherHeader (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)) (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 8) + 1)
      let trailCnt := if UInt64.ofNat specs.length > 6 + k then UInt64.ofNat specs.length - (6 + k) else 0
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen)
      storeU64 freshCtx 8 (STACK_MEM_HI - 104)
      storeU64 freshCtx 16 k
      storeU64 freshCtx 24 (accPtr ACC_MEM_LO specs (6 + k.toNat))
      storeU64 freshCtx 32 trailCnt
      let argsBuf ← stackAlloc 40
      storeU64 argsBuf 32 freshCtx
      storeU64 (STACK_MEM_HI - 576) 0 (afterAccsPtr ACC_MEM_LO specs + 8)
      storeU64 (STACK_MEM_HI - 576) 8 (STACK_MEM_HI - 104)
      storeU64 (STACK_MEM_HI - 576) 16 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5))
      storeU64 (STACK_MEM_HI - 576) 24 k
      storeU64 (STACK_MEM_HI - 576) 32 argsBuf
      Program.settleMatcherOffersLoop (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)) (STACK_MEM_HI - 576) 0) sPrep = .ok () sPost

private theorem op23_prefix_min
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {s sPost : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen) (hSSp : s.stackSp = STACK_MEM_HI) (hSCpi : s.cpiHandler = hCpi)
    (hPid : readPubkey s (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) = progId)
    (hOk : Program.handleTradeWithMatcher ACC_MEM_LO s = .ok () sPost) :
    Nonempty (Op23MinPrefix progId hCpi s sPost specs ixLen) := by
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hReqBufNat : (STACK_MEM_HI - 520 : Ptr).toNat = 0x300000000 - 520 := by decide
  have hCtxBufNat : (STACK_MEM_HI - 576 : Ptr).toNat = 0x300000000 - 576 := by decide
  have hMktArrNat : (STACK_MEM_HI - 104 : Ptr).toNat = 0x300000000 - 104 := by decide
  have hAfterNat : (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs specs.length :=
    hv.accPtr_toNat (Nat.le_refl _)
  have hProgPtrNat : (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen).toNat =
      ACC_MEM_LO.toNat + 16 + accOffsetNat specs specs.length + ixLen.toNat := by
    have h8n : (8 : UInt64).toNat = 8 := rfl; have hNW := hv.noWrap; unfold totalAccsBytes at hNW
    have hAb := hv.aboveAccLo
    rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by rw [hAfterNat]; omega), hAfterNat]; omega),
        u64_add_toNat_noWrap (by rw [hAfterNat]; omega), hAfterNat]; omega
  unfold Program.handleTradeWithMatcher at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨⟨n, dex, ixSl, progIdPtr⟩, s0, hP, hOk⟩; rw [hv.parseIxOnly_valid] at hP; cases hP; dsimp only at hOk
  have ⟨_, hOk⟩ := bind_require_ok hOk; have hOk := bind_loadU8_ok hOk
  let k : UInt64 := (s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toUInt64
  have ⟨hkBnd, hOk⟩ := bind_require_ok hOk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hkBnd
  have hkPos : 1 ≤ k.toNat := by have : (1 : UInt64).toNat = 1 := rfl; exact UInt64.le_iff_toNat_le.mp hkBnd.1
  have hkLe : k.toNat ≤ 8 := by have : MAX_LEGS.toNat = 8 := rfl; exact UInt64.le_iff_toNat_le.mp hkBnd.2
  have ⟨hNGe, hOk⟩ := bind_require_ok hOk; simp only [decide_eq_true_eq] at hNGe; have ⟨_, hOk⟩ := bind_require_ok hOk
  have hLen6k : 6 + k.toNat ≤ specs.length := by
    have h6k : (6 + k).toNat = 6 + k.toNat := u64_add_toNat_noWrap (by have : (6 : UInt64).toNat = 6 := rfl; omega)
    have hOf : (UInt64.ofNat specs.length).toNat = specs.length := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
    have hLe := UInt64.le_iff_toNat_le.mp hNGe; rw [h6k, hOf] at hLe; omega
  rcases (bind_ok_iff ..).mp hOk with ⟨_, _, hN0, hOk⟩; rw [hv.nextCursor_at (by omega), show (0 + 1 : Nat) = 1 from rfl] at hN0; cases hN0
  rcases (bind_ok_iff ..).mp hOk with ⟨_, _, hN1, hOk⟩; rw [hv.nextCursor_at (by omega), show (1 + 1 : Nat) = 2 from rfl] at hN1; cases hN1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, _, hN2, hOk⟩; rw [hv.nextCursor_at (by omega), show (2 + 1 : Nat) = 3 from rfl] at hN2; cases hN2
  rcases (bind_ok_iff ..).mp hOk with ⟨_, _, hN3, hOk⟩; rw [hv.nextCursor_at (by omega), show (3 + 1 : Nat) = 4 from rfl] at hN3; cases hN3
  rcases (bind_ok_iff ..).mp hOk with ⟨_, _, hN4, hOk⟩; rw [hv.nextCursor_at (by omega), show (4 + 1 : Nat) = 5 from rfl] at hN4; cases hN4
  rcases (bind_ok_iff ..).mp hOk with ⟨_, _, hN5, hOk⟩; rw [hv.nextCursor_at (by omega), show (5 + 1 : Nat) = 6 from rfl] at hN5; cases hN5
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd0Ok, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd1Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd2Ok, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd3Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd4Ok, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd5Ok, hOk⟩
  have hNd0 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd0Ok).1
  have hNd1 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd1Ok).1
  have hNd3 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd3Ok).1
  have hNd4 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd4Ok).1
  have hNd5 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd5Ok).1
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hOk with ⟨_, _, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt0Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt1Ok, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt3Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt5Ok, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hOk with ⟨_, _, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCm0, hOk⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCm1, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCm3, hOk⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm0 with ⟨hOwn0P, hLen0, hMag0, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm1 with ⟨hOwn1P, hLen1, hMag1, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm3 with ⟨hOwn3P, hLen3, hMag3, _⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hDex1Ok, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hDex3Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, _, hOk⟩; rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hOk with ⟨_, _, hOk⟩
  have ⟨_, hOk⟩ := bind_require_ok hOk; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, _, hOk⟩
  rcases bind_pureM_ok (PureM.isExecutable _) hOk with ⟨_, _, hOk⟩; have ⟨_, hOk⟩ := bind_require_ok hOk
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hOk with ⟨_, hMpNeOk, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hOwn5Ok, hOk⟩
  rcases bind_pureM_ok (PureM.dataLen _) hOk with ⟨mcDL, hMcDLOk, hOk⟩; have ⟨hMcLenGe, hOk⟩ := bind_require_ok hOk
  have hMcLenNat : 16 + k.toNat * 16 ≤ (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat := by
    have hEq : mcDL = s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) := by unfold AccountView.dataLen rawLoadU64 at hMcDLOk; cases hMcDLOk; rfl
    simp only [decide_eq_true_eq] at hMcLenGe; rw [hEq] at hMcLenGe
    have h16k : (k * 16).toNat = k.toNat * 16 := by rw [UInt64.toNat_mul, show (16 : UInt64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h16 : (16 + k * 16).toNat = 16 + k.toNat * 16 := by rw [u64_add_toNat_noWrap (by rw [h16k]; have : (16 : UInt64).toNat = 16 := rfl; omega), h16k]; rfl
    have hLe := UInt64.le_iff_toNat_le.mp hMcLenGe; rw [h16] at hLe; omega
  have hOk := bind_loadU64_ok hOk; rcases (bind_ok_iff ..).mp hOk with ⟨curSlot, sClk, hClk, hOk⟩
  have ⟨hClkSp', hClkCpi', hClkAcc⟩ := getClockSlot_min_spec (by rw [hSSp]; decide) (by rw [hSSp]; exact Nat.le_refl _) hClk
  have hClkSp : sClk.stackSp = STACK_MEM_HI - 40 := by rw [hClkSp', hSSp]
  have hClkCpi : sClk.cpiHandler = hCpi := hClkCpi'.trans hSCpi
  obtain ⟨st12, h12Sp, h12Cpi, h12Req0, h12Acc, hC12_0, hC12_8, hC12_16, hC12_24, hC12_32, hC12_40, hC12_48, hOk⟩ :=
    op23_init_bufs_spec hClkSp hOk
  have hSt12Acc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → st12.mem x = s.mem x := fun x hx => (h12Acc x hx).trans (hClkAcc x hx)
  have hSlotB0 : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 0).toNat ∧ (accPtr ACC_MEM_LO specs 0).toNat + 88 ≤ 2 ^ 64 := by
    have hA := hv.accPtr_toNat (k := 0) (by omega); have hV := hv.slotsValid 0 (by omega); unfold ValidAccSlot at hV
    simp only [hNd0, Bool.false_eq_true, ↓reduceIte] at hV
    have hBnd := accStride_bounds (specs[0]'(by omega)).dataLen hV.2.2.2.2.2.2.2.2
    have hStr : (specs[0]'(by omega)).stride = ((specs[0]'(by omega)).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      unfold SerializedAccSpec.stride; simp [hNd0]
    have hNo := hv.noWrap; unfold totalAccsBytes at hNo
    have hSu := accOffsetNat_succ (accs := specs) (k := 0) (by omega)
    have hMo := accOffsetNat_mono (Nat.succ_le_of_lt (by omega : 0 < specs.length)) (Nat.le_refl specs.length)
    rw [Nat.succ_eq_add_one] at hMo
    have := hv.aboveAccLo; rw [hStr] at hSu; omega
  rcases (bind_ok_iff ..).mp hOk with ⟨afterMkts, sPrep, hPrep, hTail⟩
  have hPrepS := prepMatcherOffersLoop_min_spec hv (accPtr ACC_MEM_LO specs 0) (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen)
    (afterAccsPtr ACC_MEM_LO specs + 8) (STACK_MEM_HI - 104) (STACK_MEM_HI - 520) (STACK_MEM_HI - 576) k curSlot hkLe hLen6k
    (by rw [hMktArrNat]; decide) (by rw [hReqBufNat]; decide) (by rw [hCtxBufNat]; decide)
    (Or.inl (by rw [hCtxBufNat, hMktArrNat]; omega)) (Or.inl (by rw [hCtxBufNat, hReqBufNat]; omega)) (Or.inr (by rw [hMktArrNat, hReqBufNat]; omega))
    0 (Nat.zero_le _) afterMkts st12 sPrep hSt12Acc hC12_0 hC12_8 hC12_16 hC12_24 hC12_32 hC12_40 hC12_48
    ⟨by rw [hProgPtrNat]; have := hv.aboveAccLo; omega, by rw [hProgPtrNat]; have hNW := hv.noWrap; unfold totalAccsBytes at hNW; omega⟩
    hSlotB0 (fun _ h => by have : (0 : UInt64).toNat = 0 := rfl; omega) hPrep
  rcases hPrepS with ⟨hAfterEq, hPrepSp, hPrepCpi, hPrepAccU, hPrepFrame, hPrepMkts⟩
  rw [hAfterEq] at hTail
  exact ⟨{
    k := k, curSlot := curSlot, afterMkts := afterMkts, sPrep := sPrep, hkPos := hkPos, hkLe := hkLe, hLen6k := hLen6k, hKEq := rfl,
    hNd0 := hNd0, hNd1 := hNd1, hNd3 := hNd3, hNd4 := hNd4, hNd5 := hNd5,
    hWrt0 := ((prog_requireWritable_ok_iff ..).mp hWrt0Ok).1, hWrt1 := ((prog_requireWritable_ok_iff ..).mp hWrt1Ok).1,
    hWrt3 := ((prog_requireWritable_ok_iff ..).mp hWrt3Ok).1, hWrt5 := ((prog_requireWritable_ok_iff ..).mp hWrt5Ok).1,
    hOwn0 := hOwn0P.trans hPid, hOwn1 := hOwn1P.trans hPid, hOwn3 := hOwn3P.trans hPid,
    hLen0 := hLen0, hLen1 := hLen1, hLen3 := hLen3, hMag0 := hMag0, hMag1 := hMag1, hMag3 := hMag3,
    hDex1 := ((prog_requireKeyEq_ok_iff ..).mp hDex1Ok).1.symm, hDex3 := ((prog_requireKeyEq_ok_iff ..).mp hDex3Ok).1.symm,
    hMpNe := hPid ▸ ((prog_requireKeyNe_ok_iff ..).mp hMpNeOk).1, hOwn5 := ((prog_requireKeyEq_ok_iff ..).mp hOwn5Ok).1,
    hMcLen := hMcLenNat, hPrepSp := hPrepSp.trans (by rw [h12Sp]), hPrepCpi := hPrepCpi.trans (h12Cpi.trans hClkCpi),
    hPrepReq0 := by rw [hPrepFrame (STACK_MEM_HI - 520) (Or.inl (by rw [hReqBufNat]; omega)) (Or.inl (by rw [hMktArrNat, hReqBufNat]; omega))]; exact h12Req0,
    hPrepAcc := fun x hx => (hPrepAccU x (by omega)).trans (hSt12Acc x hx), hAfterEq := hAfterEq,
    hPrepMkts := fun j hj0 hjK => by
      have hp := hPrepMkts j hj0 hjK
      exact ⟨hp.1, hp.2.1, hp.2.2.1.trans hPid, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩,
    hTail := hTail }⟩

private theorem op23_cpi_tail_min
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {s sPost : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hPol : CpiPolicyAgave progId hCpi) (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    (hp : Op23MinPrefix progId hCpi s sPost specs ixLen)
    (hSlotB : ∀ j (hj : j < specs.length), (specs[j]'hj).isDup = false →
      ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat ∧ (accPtr ACC_MEM_LO specs j).toNat + 88 ≤ 2 ^ 64)
    (hNonDupB5 : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 5).toNat ∧
      (accPtr ACC_MEM_LO specs 5).toNat + 88 + (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hMcLo : 0x300000000 - 520 ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 0).toNat)
    (hMcNW : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 0).toNat + 4 ≤ 2 ^ 64)
    (hNdNe : ∀ i j (hi : i < specs.length) (hj : j < specs.length), i ≠ j →
      (specs[i]'hi).isDup = false → (specs[j]'hj).isDup = false →
      accKey s (accPtr ACC_MEM_LO specs i) ≠ accKey s (accPtr ACC_MEM_LO specs j)) :
    ∃ sf13, sf13.stackSp = STACK_MEM_HI - 912 ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ ((accPtr ACC_MEM_LO specs 5).toNat + 40 ≤ a.toNat ∧
           a.toNat < (accPtr ACC_MEM_LO specs 5).toNat + 88 + (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat + 10240) →
        sf13.mem a = s.mem a) ∧
      sf13.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 0) = MAGIC_MRET ∧
      sf13.readU64 ((STACK_MEM_HI - 576) + 0) = afterAccsPtr ACC_MEM_LO specs + 8 ∧
      sf13.readU64 ((STACK_MEM_HI - 576) + 8) = STACK_MEM_HI - 104 ∧
      sf13.readU64 ((STACK_MEM_HI - 576) + 16) = AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) ∧
      sf13.readU64 ((STACK_MEM_HI - 576) + 24) = hp.k ∧
      sf13.readU64 ((STACK_MEM_HI - 576) + 32) = STACK_MEM_HI - 912 ∧
      (∀ j, j < hp.k.toNat → sf13.readU64 ((STACK_MEM_HI - 104) + UInt64.ofNat (j * 8)) = accPtr ACC_MEM_LO specs (6 + j)) ∧
      Program.settleMatcherOffersLoop (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)) (STACK_MEM_HI - 576) 0 sf13 = .ok () sPost := by
  have hReqBufNat : (STACK_MEM_HI - 520 : Ptr).toNat = 0x300000000 - 520 := by decide
  have hCtxBufNat : (STACK_MEM_HI - 576 : Ptr).toNat = 0x300000000 - 576 := by decide
  have hMktArrNat : (STACK_MEM_HI - 104 : Ptr).toNat = 0x300000000 - 104 := by decide
  have hAccLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hkLe := hp.hkLe
  have hShiftMask := op23_shiftMask hp.k hp.hkPos hp.hkLe
  have hLen6k := hp.hLen6k
  have hPrepKey : ∀ idx (hi : idx < specs.length) (hnd : (specs[idx]'hi).isDup = false),
      accKey hp.sPrep (accPtr ACC_MEM_LO specs idx) = accKey s (accPtr ACC_MEM_LO specs idx) := fun idx hi hnd => by
    have hb := hSlotB idx hi hnd; exact readPubkey_eq_of_memEqRange (by rw [keyPtr_toNat_of_lt (by omega)]; omega) fun x hx =>
      hp.hPrepAcc x (by unfold inSpan at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega)
  have hPrepDL5 : hp.sPrep.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) = s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) :=
    readU64_eq_of_mem_eq (by have : ABI.accDataLenOffset.toNat = 80 := rfl; rw [u64_add_toNat_noWrap (by omega)]; omega) fun b hb =>
      hp.hPrepAcc _ (by have : ABI.accDataLenOffset.toNat = 80 := rfl; rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega)]; omega), u64_add_toNat_noWrap (by omega)]; omega)
  have hTail := hp.hTail
  by_cases hN7k : UInt64.ofNat specs.length ≥ 7 + hp.k
  · simp only [hN7k, ↓reduceIte] at hTail
    rcases (bind_ok_iff ..).mp hTail with ⟨bEx, _, hBEq, hTail⟩; unfold rawLoadU8 at hBEq; cases hBEq
    have ⟨hNdExB, hTail⟩ := bind_require_ok hTail
    rcases (bind_ok_iff ..).mp hTail with ⟨_, s1, hBranch, hRest⟩
    have hLen7k : 6 + hp.k.toNat < specs.length := by
      have h7k : (7 + hp.k).toNat = 7 + hp.k.toNat := u64_add_toNat_noWrap (by have : (7 : UInt64).toNat = 7 := rfl; have := hp.hkLe; omega)
      have hOf : (UInt64.ofNat specs.length).toNat = specs.length := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
      have hLe := UInt64.le_iff_toNat_le.mp hN7k; rw [h7k, hOf] at hLe; omega
    have hGe6k : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs (6 + hp.k.toNat)).toNat := by
      have hp' := hv.accPtr_toNat (Nat.le_of_lt hLen7k); have := hv.aboveAccLo; omega
    have hNdEx : (specs[6 + hp.k.toNat]'hLen7k).isDup = false :=
      nonDup_of_marker_on_validInput hv hLen7k ((hp.hPrepAcc _ hGe6k).symm.trans (beq_iff_eq.mp hNdExB))
    have hF := cpiCallMatcher_agave_min hPol (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5)
      (accPtr ACC_MEM_LO specs (6 + hp.k.toNat)) (accPtr ACC_MEM_LO specs 3)
      (STACK_MEM_HI - 520) (((32 + hp.k * 48) <<< 8) ||| 3) hp.sPrep s1 hp.hPrepCpi (by rw [hp.hPrepSp, hCtxBufNat]; decide) (by rw [hp.hPrepSp, hCtxBufNat]; decide)
      (Or.inr hShiftMask.2) hp.hPrepReq0 (by rw [hp.hPrepSp, hCtxBufNat, hReqBufNat]; omega) (by rw [hPrepKey 4 (by omega) hp.hNd4]; exact hp.hMpNe)
      (hSlotB 4 (by omega) hp.hNd4) ⟨hNonDupB5.1, by rw [hPrepDL5]; exact hNonDupB5.2⟩
      (fun _ => ⟨(hSlotB (6 + hp.k.toNat) hLen7k hNdEx).1, (hSlotB (6 + hp.k.toNat) hLen7k hNdEx).2, (hSlotB 3 (by omega) hp.hNd3).1, (hSlotB 3 (by omega) hp.hNd3).2,
        by rw [hPrepKey _ hLen7k hNdEx, hPrepKey 5 (by omega) hp.hNd5]; exact hNdNe (6 + hp.k.toNat) 5 hLen7k (by omega) (by omega) hNdEx hp.hNd5,
        by rw [hPrepKey 3 (by omega) hp.hNd3, hPrepKey 5 (by omega) hp.hNd5]; exact hNdNe 3 5 (by omega) (by omega) (by omega) hp.hNd3 hp.hNd5⟩) hBranch
    rw [hp.hPrepSp, hPrepDL5] at hF
    obtain ⟨sf13, hSp, hGe520, hMag, h0, h8, h16, h24, h32, hL⟩ := op23_post_cpi_bufs_spec
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)) (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 8) + 1)
      (UInt64.ofNat specs.length) hp.k (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) (STACK_MEM_HI - 104)
      (accPtr ACC_MEM_LO specs (6 + hp.k.toNat)) (afterAccsPtr ACC_MEM_LO specs + 8)
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)) hF.1 hMcLo hMcNW hRest
    refine ⟨sf13, hSp, fun a ha1 ha2 => (hGe520 a (by omega)).trans ((hF.2.2 a ha1 ha2).trans (hp.hPrepAcc a ha1)),
      hMag, h0, h8, h16, h24, h32, fun j hj => ?_, hL⟩
    have hp' : ((STACK_MEM_HI - 104 : Ptr) + UInt64.ofNat (j * 8)).toNat = 0x300000000 - 104 + j * 8 := by rw [u64_add_ofNat_toNat_noWrap (by rw [hMktArrNat]; omega), hMktArrNat]
    refine (readU64_eq_of_mem_eq (by omega) fun b hb => ?_).trans (hp.hPrepMkts j (Nat.zero_le _) hj).2.2.2.2.2.2
    have hpb : ((STACK_MEM_HI - 104 : Ptr) + UInt64.ofNat (j * 8) + UInt64.ofNat b).toNat = 0x300000000 - 104 + j * 8 + b := by rw [u64_add_ofNat_toNat_noWrap (by rw [hp']; omega), hp']
    exact (hGe520 _ (by rw [hpb]; omega)).trans (hF.2.1 _ (by rw [hpb, hCtxBufNat]; omega) (by rw [hpb]; omega))
  · simp only [hN7k, ↓reduceIte] at hTail
    rcases (bind_ok_iff ..).mp hTail with ⟨_, s1, hBranch, hRest⟩
    have hF := cpiCallMatcher_agave_min hPol (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) 0 0
      (STACK_MEM_HI - 520) (((32 + hp.k * 48) <<< 8) ||| 1) hp.sPrep s1 hp.hPrepCpi (by rw [hp.hPrepSp, hCtxBufNat]; decide) (by rw [hp.hPrepSp, hCtxBufNat]; decide)
      (Or.inl hShiftMask.1) hp.hPrepReq0 (by rw [hp.hPrepSp, hCtxBufNat, hReqBufNat]; omega) (by rw [hPrepKey 4 (by omega) hp.hNd4]; exact hp.hMpNe)
      (hSlotB 4 (by omega) hp.hNd4) ⟨hNonDupB5.1, by rw [hPrepDL5]; exact hNonDupB5.2⟩
      (fun h3 => absurd (hShiftMask.1.symm.trans h3) (by decide)) hBranch
    rw [hp.hPrepSp, hPrepDL5] at hF
    obtain ⟨sf13, hSp, hGe520, hMag, h0, h8, h16, h24, h32, hL⟩ := op23_post_cpi_bufs_spec
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)) (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 8) + 1)
      (UInt64.ofNat specs.length) hp.k (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) (STACK_MEM_HI - 104)
      (accPtr ACC_MEM_LO specs (6 + hp.k.toNat)) (afterAccsPtr ACC_MEM_LO specs + 8)
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)) hF.1 hMcLo hMcNW hRest
    refine ⟨sf13, hSp, fun a ha1 ha2 => (hGe520 a (by omega)).trans ((hF.2.2 a ha1 ha2).trans (hp.hPrepAcc a ha1)),
      hMag, h0, h8, h16, h24, h32, fun j hj => ?_, hL⟩
    have hp' : ((STACK_MEM_HI - 104 : Ptr) + UInt64.ofNat (j * 8)).toNat = 0x300000000 - 104 + j * 8 := by rw [u64_add_ofNat_toNat_noWrap (by rw [hMktArrNat]; omega), hMktArrNat]
    refine (readU64_eq_of_mem_eq (by omega) fun b hb => ?_).trans (hp.hPrepMkts j (Nat.zero_le _) hj).2.2.2.2.2.2
    have hpb : ((STACK_MEM_HI - 104 : Ptr) + UInt64.ofNat (j * 8) + UInt64.ofNat b).toNat = 0x300000000 - 104 + j * 8 + b := by rw [u64_add_ofNat_toNat_noWrap (by rw [hp']; omega), hp']
    exact (hGe520 _ (by rw [hpb]; omega)).trans (hF.2.1 _ (by rw [hpb, hCtxBufNat]; omega) (by rw [hpb]; omega))

private theorem op23_setup_min
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave df.percProgId hCpi) (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    ∃ kCnt sf13 dPre p1Pre p3Pre, Op23MinSetup df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hRdMem : ∀ {a}, readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) a = readPubkey (serializeTx c metas signers ix df.percProgId) a := fun {_} => rfl
  have hRdU64 : ∀ {a}, (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64 a = (serializeTx c metas signers ix df.percProgId).readU64 a := fun {_} => rfl
  have hRdU32 : ∀ {a}, (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU32 a = (serializeTx c metas signers ix df.percProgId).readU32 a := fun {_} => rfl
  have hPid : readPubkey (serializeTx c metas signers ix df.percProgId) (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) = df.percProgId :=
    serializeTx_progId_eq c metas signers ix df.percProgId hB
  obtain ⟨hp⟩ := op23_prefix_min hv rfl rfl (hRdMem.trans hPid) hOk
  have hLenM : 6 + hp.k.toNat ≤ metas.length := by rw [← hSL]; exact hp.hLen6k
  have hAccLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSlotB : ∀ j (hj : j < (txAccSpecs c metas signers).length), ((txAccSpecs c metas signers)[j]'hj).isDup = false →
      ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ∧ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 ≤ 2 ^ 64 := fun j hj hnd =>
    let hb := txSlot_nd_bounds (progId := df.percProgId) hB (hSL ▸ hj) hnd; ⟨hb.1, hb.2.1⟩
  have hb5 := txSlot_nd_bounds (progId := df.percProgId) hB (j := 5) (by omega) hp.hNd5
  have hNonDup5 : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat ∧
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + ((serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 := by
    rw [hRdU64, hb5.2.2.2.2.1, hb5.2.2.2.2.2]; exact ⟨hb5.1, by omega⟩
  have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 5) (by omega) hp.hNd5
  have hDP5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hI5.2.1; omega)
  have hMcNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 0).toNat + 4 ≤ 2 ^ 64 := by rw [u64_add_0, hDP5]; have := hI5.2.1; omega
  have hMcLo : 0x300000000 - 520 ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 0).toNat := by rw [u64_add_0, hDP5]; have := hI5.1; omega
  have hNdNe : ∀ i j (hi : i < (txAccSpecs c metas signers).length) (hj : j < (txAccSpecs c metas signers).length), i ≠ j →
      ((txAccSpecs c metas signers)[i]'hi).isDup = false → ((txAccSpecs c metas signers)[j]'hj).isDup = false →
      accKey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) ≠
      accKey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) := fun i j hi hj hne hni hnj => by
    have hKi := (serializeTx_slot_info c metas signers ix df.percProgId hB (hSL ▸ hi) hni).2.2.2.1
    have hKj := (serializeTx_slot_info c metas signers ix df.percProgId hB (hSL ▸ hj) hnj).2.2.2.1
    unfold accKey; rw [hRdMem, hRdMem, hKi, hKj]; exact txAccSpecs_nonDup_key_ne c metas signers (hSL ▸ hi) (hSL ▸ hj) hne hni hnj
  obtain ⟨sf13, hSf13Sp, hSf13CpiPre, hMcMagSf13, hSf13Ctx0, hSf13Ctx8, hSf13Ctx16, hSf13Ctx24, hSf13Ctx32, hSf13MktArr, hLoop⟩ :=
    op23_cpi_tail_min hPol hv hp hSlotB hNonDup5 hMcLo hMcNW hNdNe
  have hKeyAt : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [hSL]; exact hi)).isDup = false),
      accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) = (metas[idx]'hi).key := fun idx hi hnd =>
    (serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd).2.2.2.1
  have hLive : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [hSL]; exact hj)).isDup = false) {sz : UInt64} {mag : UInt32},
      4 ≤ sz.toNat → accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = df.percProgId →
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = sz →
      (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 0) = mag →
      ∃ a, c.accts (metas[j]'hj).key = some a ∧ a.owner = df.percProgId ∧ a.data.size = sz.toNat ∧ acctMagic a = mag := fun {j} hj hnd {sz} {mag} hGe4 hOwn hLen hMag => by
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hMod : (UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size).toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 (metas[j]'hj) (List.getElem_mem hj)))]
    have hLen' := hI.2.2.2.2.2.2.1; rw [hLen] at hLen'
    have hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = sz.toNat := by rw [← hMod]; exact congrArg UInt64.toNat hLen'.symm
    cases hSome : c.accts (metas[j]'hj).key with
    | none => exfalso; have : (c.acctOrEmpty (metas[j]'hj).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hSome]; rfl
              omega
    | some a =>
      have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hSome]
      have hOwnEq : a.owner = df.percProgId := by unfold accOwner at hOwn; rw [← hOwn, ← hOr]; exact hI.2.2.2.2.1.symm
      have h0Nat : (0 : UInt64).toNat = 0 := rfl
      have hMagEq : acctMagic a = mag := (serializeTx_slot_readU32_at c metas signers ix df.percProgId hB hj hnd hSome 0 (by rw [← hOr, hSz, h0Nat]; omega)).symm.trans hMag
      exact ⟨a, rfl, hOwnEq, by rw [← hOr, hSz], hMagEq⟩
  have hOwn0 : accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) = df.percProgId := by
    unfold accOwner; exact hRdMem.symm.trans hp.hOwn0
  have hOwn1 : accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) = df.percProgId := by
    unfold accOwner; exact hRdMem.symm.trans hp.hOwn1
  have hOwn3 : accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) = df.percProgId := by
    unfold accOwner; exact hRdMem.symm.trans hp.hOwn3
  obtain ⟨dPre, hDGet, hDOwn, hDSz, hDMag⟩ := hLive 0 (by omega) hp.hNd0 (sz := DexOff.size) (by decide) hOwn0 (hRdU64.symm.trans hp.hLen0) (hRdU32.symm.trans hp.hMag0)
  obtain ⟨p1Pre, hP1Get, hP1Own, hP1Sz, hP1Mag⟩ := hLive 1 (by omega) hp.hNd1 (sz := PflOff.size) (by decide) hOwn1 (hRdU64.symm.trans hp.hLen1) (hRdU32.symm.trans hp.hMag1)
  obtain ⟨p3Pre, hP3Get, hP3Own, hP3Sz, hP3Mag⟩ := hLive 3 (by omega) hp.hNd3 (sz := PflOff.size) (by decide) hOwn3 (hRdU64.symm.trans hp.hLen3) (hRdU32.symm.trans hp.hMag3)
  have hDexP1 : acctPflDex p1Pre = (metas[0]'(by omega)).key := by
    unfold acctPflDex; rw [← serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB (by omega) hp.hNd1 hP1Get PflOff.dex (by rw [hP1Sz]; decide)]
    rw [← hKeyAt 0 (by omega) hp.hNd0]; unfold accKey; exact (hRdMem.symm.trans hp.hDex1).trans hRdMem
  have hDexP3 : acctPflDex p3Pre = (metas[0]'(by omega)).key := by
    unfold acctPflDex; rw [← serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB (by omega) hp.hNd3 hP3Get PflOff.dex (by rw [hP3Sz]; decide)]
    rw [← hKeyAt 0 (by omega) hp.hNd0]; unfold accKey; exact (hRdMem.symm.trans hp.hDex3).trans hRdMem
  have hWrtSlot : ∀ idx (hi : idx < metas.length) (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [hSL]; exact hi)).isDup = false),
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx + ABI.accIsWritableOffset) ≠ 0 →
      metaIsWritable metas (metas[idx]'hi).key = true := fun idx hi hnd hw =>
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB hi hnd).mp hw
  have hOwn5Ne : (c.acctOrEmpty (metas[5]'(by omega)).key).owner ≠ df.percProgId := by
    rw [← hI5.2.2.2.2.1]; change accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) ≠ df.percProgId
    have hO5 : accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) =
        accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) := by
      unfold accOwner accKey; exact hRdMem.symm.trans (hp.hOwn5.trans hRdMem)
    rw [hO5]; unfold accKey; intro hEq; exact hp.hMpNe (hRdMem.trans hEq)
  have hDL5Eq := hI5.2.2.2.2.2.2.1
  have hMod5 : (UInt64.ofNat (c.acctOrEmpty (metas[5]'(by omega)).key).data.size).toNat = (c.acctOrEmpty (metas[5]'(by omega)).key).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 (metas[5]'(by omega)) (List.getElem_mem (by omega))))]
  have hMcLen : 4 ≤ (c.acctOrEmpty (metas[5]'(by omega)).key).data.size := by
    have h := hp.hMcLen; rw [hRdU64, hDL5Eq, hMod5] at h; omega
  have hMktNd : ∀ j (hj : j < hp.k.toNat), ((txAccSpecs c metas signers)[6 + j]'(by rw [hSL]; omega)).isDup = false := fun j hj => (hp.hPrepMkts j (Nat.zero_le _) hj).1
  have hMktWrt : ∀ j (hj : j < hp.k.toNat), metaIsWritable metas (metas[6 + j]'(by omega)).key = true := fun j hj =>
    hWrtSlot (6 + j) (by omega) (hMktNd j hj) (by
      have hV := hv.slotsValid (6 + j) (by rw [hSL]; omega); unfold ValidAccSlot at hV
      simp only [hMktNd j hj, Bool.false_eq_true, ↓reduceIte] at hV
      rw [hV.2.2.1]; exact (hp.hPrepMkts j (Nat.zero_le _) hj).2.1)
  have hMktPre : ∀ j (hj : j < hp.k.toNat), ∃ m, c.accts (metas[6 + j]'(by omega)).key = some m ∧ isLiveMktAcct df.percProgId m ∧ acctMktDex m = (metas[0]'(by omega)).key := fun j hj => by
    have hpm := (hp.hPrepMkts j (Nat.zero_le _) hj).2.2
    obtain ⟨m, hGet, hOwn, hSz, hMag⟩ := hLive (6 + j) (by omega) (hMktNd j hj) (by decide) (by unfold accOwner; exact hRdMem.symm.trans hpm.1) (hRdU64.symm.trans hpm.2.1) (hRdU32.symm.trans hpm.2.2.1)
    have hDex : acctMktDex m = (metas[0]'(by omega)).key := by
      unfold acctMktDex; rw [← serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB (by omega) (hMktNd j hj) hGet MktOff.dex (by rw [hSz]; decide)]
      rw [← hKeyAt 0 (by omega) hp.hNd0]; unfold accKey; exact (hRdMem.symm.trans hpm.2.2.2.1).trans hRdMem
    exact ⟨m, hGet, ⟨hOwn, hSz, hMag⟩, hDex⟩
  have hKOf : UInt64.ofNat hp.k.toNat = hp.k := UInt64.ofNat_toNat
  exact ⟨hp.k.toNat, sf13, dPre, p1Pre, p3Pre, {
    hkPos := hp.hkPos, hkLe := hp.hkLe, hLen := hLenM, hNd0 := hp.hNd0, hNd1 := hp.hNd1, hNd3 := hp.hNd3, hNd5 := hp.hNd5,
    hWrt0 := hWrtSlot 0 (by omega) hp.hNd0 hp.hWrt0, hWrt1 := hWrtSlot 1 (by omega) hp.hNd1 hp.hWrt1,
    hWrt3 := hWrtSlot 3 (by omega) hp.hNd3 hp.hWrt3, hWrt5 := hWrtSlot 5 (by omega) hp.hNd5 hp.hWrt5,
    hMcLen := hMcLen, hDGet := hDGet, hLiveD := ⟨hDOwn, hDSz, hDMag⟩,
    hP1Get := hP1Get, hLiveP1 := ⟨hP1Own, hP1Sz, hP1Mag⟩, hDexP1 := hDexP1,
    hP3Get := hP3Get, hLiveP3 := ⟨hP3Own, hP3Sz, hP3Mag⟩, hDexP3 := hDexP3, hOwn5Ne := hOwn5Ne,
    hMktNd := hMktNd, hMktWrt := hMktWrt, hMktPre := hMktPre, hSf13Sp := hSf13Sp, hSf13McMag := hMcMagSf13,
    hSf13CpiAcc := fun a ha hNot5 => hSf13CpiPre a ha (by rw [hRdU64, hDL5Eq, hMod5]; exact hNot5),
    hSf13Ctx0 := hSf13Ctx0, hSf13Ctx8 := hSf13Ctx8, hSf13Ctx16 := hSf13Ctx16, hSf13Ctx24 := by rw [hKOf]; exact hSf13Ctx24, hSf13Ctx32 := hSf13Ctx32,
    hSf13MktArr := hSf13MktArr, hLoop := hLoop }⟩

private def MktTradeMut (mData : Ptr) (x : UInt64) : Prop :=
  inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨
  inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (mData + MktOff.totalPosPnl) 8 x ∨
  inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
  inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
  inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x ∨
  inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (mData + MktOff.rewardAccrued) 8 x ∨
  inSpan (mData + MktOff.cumFronted) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x

private def DexTradeMut (dData : Ptr) (x : UInt64) : Prop :=
  inSpan (dData + DexOff.totalInsurance) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x ∨
  inSpan (dData + DexOff.totalResidual) 8 x ∨ inSpan (dData + DexOff.totalRewards) 8 x

private def Op23MinDirty (metas : List TxAccMeta) (kCnt : Nat) (hLen : 6 + kCnt ≤ metas.length) (k : Pubkey) : Prop :=
  k = (metas[0]'(by omega)).key ∨ k = (metas[1]'(by omega)).key ∨ k = (metas[3]'(by omega)).key ∨
  k = (metas[5]'(by omega)).key ∨ ∃ j : Fin kCnt, k = (metas[6 + j.val]'(by have := j.isLt; omega)).key

private def Op23MinLoopFoot (dData takerData lpData : Ptr) (mktAt : Nat → AccountView) (i : Nat) (x : UInt64) : Prop :=
  DexTradeMut dData x ∨ PflMutableFootprint takerData x ∨ PflMutableFootprint lpData x ∨
  ∃ j, j < i ∧ MktTradeMut (AccountView.dataPtr (mktAt j)) x

private theorem mktTradeMut_sub {mData x : Ptr} (hm : MktPtrValid mData) (h : MktTradeMut mData x) : inSpan mData MktOff.size x := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> exact hm.inSpan_sub (by decide) h

private theorem dexTradeMut_sub {dData x : Ptr} (hd : DexPtrValid dData) (h : DexTradeMut dData x) : inSpan dData DexOff.size x := by
  rcases h with h | h | h | h <;> exact hd.inSpan_sub (by decide) h

private theorem pfl_imm_not_mut {fData : Ptr} (hf : PflPtrValid fData) :
    (∀ b < 4, ¬ PflMutableFootprint fData (fData + UInt64.ofNat b)) ∧
    (∀ b < 32, ¬ PflMutableFootprint fData (fData + PflOff.dex + UInt64.ofNat b)) := by
  have hSz : PflOff.size.toNat = 976 := rfl; have h16 : PflOff.totalLockedMm.toNat = 16 := rfl; have h24 : PflOff.dex.toNat = 24 := rfl
  have h88 : PflOff.capital.toNat = 88 := rfl; have h96 : PflOff.totalMm.toNat = 96 := rfl; have h104 : PflOff.totalIm.toNat = 104 := rfl
  have h144 : PflOff.headerSize.toNat = 144 := rfl; have hRem : (PflOff.size - PflOff.headerSize).toNat = 832 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl; have hF := hf.2
  have hOff : ∀ o : UInt64, o.toNat ≤ 144 → (fData + o).toNat = fData.toNat + o.toNat := fun o ho => u64_add_toNat_noWrap (by omega)
  refine ⟨fun b hb hM => ?_, fun b hb hM => ?_⟩
  · have hA : (fData + UInt64.ofNat b).toNat = fData.toNat + b := u64_add_ofNat_toNat_noWrap (by omega)
    rcases hM with h | h | h | h | h <;> unfold inSpan at h <;> first | (rw [hOff _ (by omega)] at h; omega) | (rw [hOff _ (by omega), hRem] at h; omega)
  · have hD : (fData + PflOff.dex).toNat = fData.toNat + 24 := by rw [hOff _ (by omega), h24]
    have hA : (fData + PflOff.dex + UInt64.ofNat b).toNat = fData.toNat + 24 + b := by rw [u64_add_ofNat_toNat_noWrap (by rw [hD]; omega), hD]
    rcases hM with h | h | h | h | h <;> unfold inSpan at h <;> first | (rw [hOff _ (by omega)] at h; omega) | (rw [hOff _ (by omega), hRem] at h; omega)

private theorem mkt_imm_not_mut {mData : Ptr} (hm : MktPtrValid mData) {off len : Nat} (hDisj : off + len ≤ 176) :
    ∀ b < len, ¬ MktTradeMut mData (mData + UInt64.ofNat (off + b)) := fun b hb hM => by
  have hSz : MktOff.size.toNat = 464 := rfl; have hM2 := hm.2
  have hA : (mData + UInt64.ofNat (off + b)).toNat = mData.toNat + (off + b) := u64_add_ofNat_toNat_noWrap (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hOff : ∀ o : UInt64, o.toNat ≤ 456 → (mData + o).toNat = mData.toNat + o.toNat := fun o ho => u64_add_toNat_noWrap (by omega)
  have hIns : MktOff.insurance.toNat = 184 := rfl; have hFr : MktOff.insFronted.toNat = 360 := rfl
  have hRp : MktOff.realizedPool.toNat = 176 := rfl; have hTp : MktOff.totalPosPnl.toNat = 192 := rfl
  have hOL : MktOff.oiLong.toNat = 208 := rfl; have hOS : MktOff.oiShort.toNat = 216 := rfl
  have hRL : MktOff.rawBasisLong.toNat = 224 := rfl; have hRS : MktOff.rawBasisShort.toNat = 232 := rfl
  have hAL : MktOff.adlLong.toNat = 240 := rfl; have hAS : MktOff.adlShort.toNat = 248 := rfl
  have hAct : MktOff.activeLegs.toNat = 288 := rfl; have hRew : MktOff.rewardAccrued.toNat = 304 := rfl
  have hCF : MktOff.cumFronted.toNat = 440 := rfl; have hCR : MktOff.cumRepaid.toNat = 448 := rfl
  rcases hM with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> unfold inSpan at h <;> rw [hOff _ (by omega)] at h <;> omega

private theorem dex_imm_not_mut {dData : Ptr} (hd : DexPtrValid dData) {off len : Nat} (hDisj : off + len ≤ 80) :
    ∀ x, inSpan (dData + UInt64.ofNat off) (UInt64.ofNat len) x → ¬ DexTradeMut dData x := fun x hx hD => by
  have hSz : DexOff.size.toNat = 136 := rfl; have hD2 := hd.2
  have hOff : ∀ o : UInt64, o.toNat ≤ 128 → (dData + o).toNat = dData.toNat + o.toNat := fun o ho => u64_add_toNat_noWrap (by omega)
  have hA : (dData + UInt64.ofNat off).toNat = dData.toNat + off := u64_add_ofNat_toNat_noWrap (by omega)
  have hL : (UInt64.ofNat len).toNat = len := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hTI : DexOff.totalInsurance.toNat = 104 := rfl; have hTC : DexOff.totalCapital.toNat = 96 := rfl
  have hTR : DexOff.totalResidual.toNat = 112 := rfl; have hTW : DexOff.totalRewards.toNat = 120 := rfl
  unfold inSpan at hx; rw [hA, hL] at hx
  rcases hD with h | h | h | h <;> unfold inSpan at h <;> rw [hOff _ (by omega)] at h <;> omega

private theorem tradeCoreFoot_to_minLoop {dData takerData lpData : Ptr} {mktAt : Nat → AccountView} {j k : Nat} {x : UInt64} (hjk : j < k)
    (h : TradeCoreFootprint dData (AccountView.dataPtr (mktAt j)) takerData lpData x) :
    Op23MinLoopFoot dData takerData lpData mktAt k x := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr ⟨j, hjk, Or.inl h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hjk, Or.inr (Or.inl h)⟩))
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hjk, Or.inr (Or.inr (Or.inl h))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hjk, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))⟩))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

private theorem op23_loop_svm_foot
    {dData mDataI fT fL : Ptr} {sa5 sNext : SvmState} {mode tLong : UInt8}
    (hdV : DexPtrValid dData) (hmIV : MktPtrValid mDataI) (hfTV : PflPtrValid fT) (hfLV : PflPtrValid fL)
    (hDM : spansDisjoint dData DexOff.size mDataI MktOff.size)
    (hDT : spansDisjoint dData DexOff.size fT PflOff.size) (hDL : spansDisjoint dData DexOff.size fL PflOff.size)
    (hMT : spansDisjoint mDataI MktOff.size fT PflOff.size) (hML : spansDisjoint mDataI MktOff.size fL PflOff.size)
    (hTL : spansDisjoint fT PflOff.size fL PflOff.size) (hSaRoom : StackRoom sa5 2232)
    (hCore : (mode = 4 ∧ Program.tradeNettedCore dData mDataI (if tLong != 0 then fT else fL) (if tLong != 0 then fL else fT) (STACK_MEM_HI - 912) sa5 = .ok () sNext) ∨
             (mode ≠ 4 ∧ Program.tradeCore dData mDataI (if tLong != 0 then fT else fL) (if tLong != 0 then fL else fT) (STACK_MEM_HI - 912) sa5 = .ok () sNext)) :
    memEqOutside sNext.mem sa5.mem (MemStackOr (TradeCoreFootprint dData mDataI fT fL)) ∧ CallerFramePres 2232 sa5 sNext := by
  cases htl : (tLong != 0) <;> simp only [htl, Bool.false_eq_true, ↓reduceIte] at hCore
  · rcases hCore with ⟨_, hN⟩ | ⟨_, hC⟩
    · have hK := kernel_tradeNettedCore_spec dData mDataI fL fT (STACK_MEM_HI - 912) sa5 sNext hdV hmIV hfLV hfTV hDM hDL hDT hML hMT (spansDisjoint_symm hTL) hSaRoom hN
      exact ⟨fun x hx => hK.core.memOut x (fun h => hx (Or.elim h Or.inl fun ht => Or.inr ht.symm_pfl)), hK.cf⟩
    · have hK := kernel_tradeCore_spec dData mDataI fL fT (STACK_MEM_HI - 912) sa5 sNext hdV hmIV hfLV hfTV hDM hDL hDT hML hMT (spansDisjoint_symm hTL) (hSaRoom.mono (by decide)) hC
      exact ⟨fun x hx => hK.core.memOut x (fun h => hx (Or.elim h Or.inl fun ht => Or.inr ht.symm_pfl)), hK.cf.mono (by decide)⟩
  · rcases hCore with ⟨_, hN⟩ | ⟨_, hC⟩
    · have hK := kernel_tradeNettedCore_spec dData mDataI fT fL (STACK_MEM_HI - 912) sa5 sNext hdV hmIV hfTV hfLV hDM hDT hDL hMT hML hTL hSaRoom hN
      exact ⟨hK.core.memOut, hK.cf⟩
    · have hK := kernel_tradeCore_spec dData mDataI fT fL (STACK_MEM_HI - 912) sa5 sNext hdV hmIV hfTV hfLV hDM hDT hDL hMT hML hTL (hSaRoom.mono (by decide)) hC
      exact ⟨hK.core.memOut, hK.cf.mono (by decide)⟩

/-! ### SECTION 2: `op23_dispatch_pres` -/

private def op23Mkts (metas : List TxAccMeta) (kCnt : Nat) (hLen : 6 + kCnt ≤ metas.length) : List (Pubkey × Nat) :=
  (List.finRange kCnt).map fun j => ((metas[6 + j.val]'(by have := j.isLt; omega)).key, 6 + j.val)

private theorem u32_magic_lt_2p24 {b0 b1 b2 : UInt8} :
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| ((0 : UInt8).toUInt32 <<< 24)).toNat < 2 ^ 24 := by
  have h0 : b0.toUInt32.toNat < 2 ^ 24 := by have := b0.toNat_lt; change b0.toNat < 16777216; omega
  have h1 : (b1.toUInt32 <<< 8).toNat < 2 ^ 24 := by
    rw [UInt32.toNat_shiftLeft, show (UInt32.toNat 8 % 32) = 8 from rfl, Nat.shiftLeft_eq]
    have := b1.toNat_lt; change (b1.toNat * 256) % 2 ^ 32 < 16777216; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : (b2.toUInt32 <<< 16).toNat < 2 ^ 24 := by
    rw [UInt32.toNat_shiftLeft, show (UInt32.toNat 16 % 32) = 16 from rfl, Nat.shiftLeft_eq]
    have := b2.toNat_lt; change (b2.toNat * 65536) % 2 ^ 32 < 16777216; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h3 : ((0 : UInt8).toUInt32 <<< 24).toNat = 0 := by decide
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or, h3, Nat.or_zero]
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow h0 h1) h2

private structure Op23WdrLoopInv (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (hCpi : VerifyCpiHandler) (kCnt : Nat) (sf13 : SvmState) (dPre p1Pre p3Pre : ChainAcct)
    (hS : Op23MinSetup df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre) (i : Nat) (s_i : SvmState) : Prop where
  hiLe    : i ≤ kCnt
  hSpLe   : s_i.stackSp.toNat ≤ (STACK_MEM_HI - 912).toNat
  hRoom   : StackRoom s_i ((kCnt - i) * 2232)
  hStk    : ∀ x : UInt64, (STACK_MEM_HI - 576).toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → s_i.mem x = sf13.mem x
  hAccOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ Op23MinLoopFoot (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
        (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) i x → s_i.mem x = sf13.mem x
  hStep   : (metas[0]'(by have := hS.hLen; omega)).key = df.dexKey →
    SvmMultiMktStep (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      ((op23Mkts metas kCnt hS.hLen).map fun p => (p.1, AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2)))
      [AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1),
       AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)] sf13 s_i
  hLoop   : Program.settleMatcherOffersLoop (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) (STACK_MEM_HI - 576) (UInt64.ofNat i) s_i = .ok () sPost

private theorem op23_loop_step_wdr
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} {hCpi : VerifyCpiHandler} {kCnt : Nat} {sf13 : SvmState} {dPre p1Pre p3Pre : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hS : Op23MinSetup df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre)
    (hNdMF : ((op23Mkts metas kCnt hS.hLen).map Prod.fst).Nodup)
    (hNdMP : (((op23Mkts metas kCnt hS.hLen).map fun p => (p.1, AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2))).map Prod.snd).Nodup)
    {i : Nat} (hi : i < kCnt) {s_i : SvmState} (hInvI : Op23WdrLoopInv df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre hS i s_i) :
    ∃ sNext, Op23WdrLoopInv df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre hS (i + 1) sNext := by
  have hLen := hS.hLen; have hKLe := hS.hkLe; have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  let fT := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fL := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
  let mDataI := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))
  let ctxBuf := STACK_MEM_HI - 576; let mktArr := STACK_MEM_HI - 104
  let argsBuf := STACK_MEM_HI - 912; let ixPtr := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8
  have hModI : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hModK : (UInt64.ofNat kCnt).toNat = kCnt := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hLt8 : UInt64.ofNat i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by rw [hModI]; change _ < 8; omega)
  have hLtK : UInt64.ofNat i < UInt64.ofNat kCnt := UInt64.lt_iff_toNat_lt.mpr (by rw [hModI, hModK]; exact hi)
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hAccLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hCtxNat : ctxBuf.toNat = 0x300000000 - 576 := by decide
  have hMktNat : mktArr.toNat = 0x300000000 - 104 := by decide
  have hArgsNat : argsBuf.toNat = 0x300000000 - 912 := by decide
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hRdStk64 : ∀ base o : UInt64, (STACK_MEM_HI - 576).toNat ≤ (base + o).toNat → (base + o).toNat + 8 ≤ STACK_MEM_HI.toNat → s_i.readU64 (base + o) = sf13.readU64 (base + o) := fun base o h1 h2 =>
    readU64_eq_of_memEqRange (Nat.le_trans h2 (Nat.le_of_lt STACK_MEM_HI.toNat_lt)) fun x hx => hInvI.hStk x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; omega)
  have h576Nat : (STACK_MEM_HI - 576).toNat = 0x300000000 - 576 := by decide
  have hCtxRd : ∀ o : UInt64, o.toNat ≤ 32 → s_i.readU64 (ctxBuf + o) = sf13.readU64 (ctxBuf + o) := fun o hc => by
    have hNW : (ctxBuf + o).toNat = ctxBuf.toNat + o.toNat := u64_add_toNat_noWrap (by rw [hCtxNat]; omega); exact hRdStk64 ctxBuf o (by rw [hNW, hCtxNat]; omega) (by rw [hNW, hCtxNat]; omega)
  have hCtx0 := (hCtxRd 0 (by decide)).trans hS.hSf13Ctx0; have hCtx8 := (hCtxRd 8 (by decide)).trans hS.hSf13Ctx8
  have hCtx16 := (hCtxRd 16 (by decide)).trans hS.hSf13Ctx16; have hCtx24 := (hCtxRd 24 (by decide)).trans hS.hSf13Ctx24
  have hCtx32 := (hCtxRd 32 (by decide)).trans hS.hSf13Ctx32
  have hi8 : UInt64.ofNat i * 8 = UInt64.ofNat (i * 8) := UInt64.toNat_inj.mp (by rw [UInt64.toNat_mul, hModI, h8n, UInt64.toNat_ofNat'])
  have hMktI : s_i.readU64 (mktArr + UInt64.ofNat i * 8) = accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i) := by
    rw [hi8]; have hNW : (mktArr + UInt64.ofNat (i * 8)).toNat = mktArr.toNat + i * 8 := u64_add_ofNat_toNat_noWrap (by rw [hMktNat]; omega)
    exact (hRdStk64 mktArr (UInt64.ofNat (i * 8)) (by rw [hNW, hMktNat, h576Nat]; omega) (by rw [hNW, hMktNat]; omega)).trans (hS.hSf13MktArr i hi)
  have hI1Eq : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := UInt64.toNat_inj.mp (by rw [UInt64.toNat_add, hModI, show (1 : UInt64).toNat = 1 from rfl, UInt64.toNat_ofNat'])
  have hLoopI := hInvI.hLoop; unfold Program.settleMatcherOffersLoop at hLoopI; simp only [hLt8, ↓reduceDIte] at hLoopI
  have hLoopI := bind_loadU64_ok hLoopI; rw [hCtx24] at hLoopI; simp only [hLtK, ↓reduceIte] at hLoopI
  have hLoopI := bind_loadU64_ok hLoopI; rw [hCtx0] at hLoopI; have hLoopI := bind_loadU64_ok hLoopI; rw [hCtx8] at hLoopI
  have hLoopI := bind_loadU64_ok hLoopI; rw [hCtx16] at hLoopI; have hLoopI := bind_loadU64_ok hLoopI; rw [hCtx32] at hLoopI
  have hLoopI := bind_loadU64_ok hLoopI; rw [hMktI] at hLoopI
  have hLoopI := bind_loadU8_ok hLoopI; have hLoopI := bind_loadU8_ok hLoopI; have hLoopI := bind_loadU64_ok hLoopI; have hLoopI := bind_loadU64_ok hLoopI
  rcases (bind_ok_iff ..).mp hLoopI with ⟨⟨execPrice, fillQty⟩, sVal, hVal, hLoopI⟩
  have hsValEq : s_i = sVal := (kernel_validateMatcherLeg_spec _ _ _ execPrice fillQty _ s_i sVal hVal).1.symm; rw [← hsValEq] at hLoopI
  have hAOff : ∀ c : UInt64, c.toNat ≤ 32 → (argsBuf + c).toNat = 0x300000000 - 912 + c.toNat := fun c hc => u64_add_toNat_noWrap (by rw [hArgsNat]; omega)
  have hA0 : (argsBuf + 0).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 0 (by decide), show (0 : UInt64).toNat = 0 from rfl]; omega
  have hA8 : (argsBuf + 8).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 8 (by decide)]; omega
  have hA16 : (argsBuf + 16).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega
  have hA24 : (argsBuf + 24).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega
  rcases (bind_ok_iff ..).mp hLoopI with ⟨_, sa1, hS1, hLoopI⟩; obtain ⟨sp1, _, _, rA0, ma1⟩ := statePres_storeU64' hA0 hS1
  rcases (bind_ok_iff ..).mp hLoopI with ⟨_, sa2, hS2, hLoopI⟩; obtain ⟨sp2, _, _, _, ma2⟩ := statePres_storeU64' hA8 hS2
  rcases (bind_ok_iff ..).mp hLoopI with ⟨_, sa3, hS3, hLoopI⟩; obtain ⟨sp3, _, _, ma3⟩ := statePres_storeU8' hS3
  rcases (bind_ok_iff ..).mp hLoopI with ⟨_, sa4, hS4, hLoopI⟩; obtain ⟨sp4, _, _, _, ma4⟩ := statePres_storeU64' hA16 hS4
  rcases (bind_ok_iff ..).mp hLoopI with ⟨_, sa5, hS5, hLoopI⟩; obtain ⟨sp5, _, _, _, ma5⟩ := statePres_storeU64' hA24 hS5
  have hSaSp : sa5.stackSp = s_i.stackSp := by rw [sp5, sp4, sp3]; exact sp2.trans sp1
  have hSaOut : ∀ x : UInt64, (x.toNat < 0x300000000 - 912 ∨ 0x300000000 - 880 ≤ x.toNat) → sa5.mem x = s_i.mem x := fun x hx => by
    have h0n : (0 : UInt64).toNat = 0 := rfl; have h9n : (9 : UInt64).toNat = 9 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
    rw [ma5 x (by unfold inSpanNat; rw [hAOff 24 (by decide)]; omega), ma4 x (by unfold inSpanNat; rw [hAOff 16 (by decide)]; omega),
        ma3 x (fun h => by have := congrArg UInt64.toNat h; rw [hAOff 9 (by decide)] at this; omega),
        ma2 x (by unfold inSpanNat; rw [hAOff 8 (by decide)]; omega), ma1 x (by unfold inSpanNat; rw [hAOff 0 (by decide)]; omega)]
  have hSaA0 : sa5.readU64 (argsBuf + 0) = AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) := by
    have h0n : (0 : UInt64).toNat = 0 := rfl; have h9n : (9 : UInt64).toNat = 9 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
    refine (readU64_eq_of_memEqRange hA0 fun x hx => ?_).trans rA0
    have hX : argsBuf.toNat ≤ x.toNat ∧ x.toNat < argsBuf.toNat + 8 := by unfold inSpan at hx; rw [hAOff 0 (by decide), h0n] at hx; rw [hArgsNat]; exact hx
    rw [ma5 x (by unfold inSpanNat; rw [hAOff 24 (by decide)]; omega), ma4 x (by unfold inSpanNat; rw [hAOff 16 (by decide)]; omega),
        ma3 x (fun h => by have := congrArg UInt64.toNat h; rw [hAOff 9 (by decide)] at this; omega),
        ma2 x (by unfold inSpanNat; rw [hAOff 8 (by decide)]; omega)]
  have hSaRoom : StackRoom sa5 2232 := ⟨by rw [hSaSp]; have := hInvI.hRoom.1; have : 2232 ≤ (kCnt - i) * 2232 := Nat.le_mul_of_pos_left 2232 (by omega); omega, by rw [hSaSp]; exact hInvI.hRoom.2⟩
  let mode := s_i.readU8 (ixPtr + (2 + UInt64.ofNat i * 18)); let tLong := s_i.readU8 (ixPtr + (2 + UInt64.ofNat i * 18 + 1))
  obtain ⟨sNext, hCore, hRest⟩ : ∃ sNext,
      ((mode = 4 ∧ Program.tradeNettedCore dData mDataI (if tLong != 0 then fT else fL) (if tLong != 0 then fL else fT) argsBuf sa5 = .ok () sNext) ∨
       (mode ≠ 4 ∧ Program.tradeCore dData mDataI (if tLong != 0 then fT else fL) (if tLong != 0 then fL else fT) argsBuf sa5 = .ok () sNext)) ∧
      Program.settleMatcherOffersLoop dData fT fL ctxBuf (UInt64.ofNat (i + 1)) sNext = .ok () sPost := by
    by_cases hM4 : (mode == 4) = true
    · have hM4' : (s_i.readU8 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + (2 + UInt64.ofNat i * 18)) == 4) = true := hM4
      simp only [hM4', ↓reduceIte] at hLoopI
      rcases (bind_ok_iff ..).mp hLoopI with ⟨_, sNext, hC, hR⟩; rw [hI1Eq] at hR; exact ⟨sNext, Or.inl ⟨beq_iff_eq.mp hM4, hC⟩, hR⟩
    · have hM4' : (s_i.readU8 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + (2 + UInt64.ofNat i * 18)) == 4) = false := Bool.eq_false_iff.mpr hM4
      simp only [hM4', Bool.false_eq_true, ↓reduceIte] at hLoopI
      rcases (bind_ok_iff ..).mp hLoopI with ⟨_, sNext, hC, hR⟩; rw [hI1Eq] at hR; exact ⟨sNext, Or.inr ⟨fun he => hM4 (beq_iff_eq.mpr he), hC⟩, hR⟩
  have hPflSz : PflOff.size.toNat = 976 := rfl; have hMktSz : MktOff.size.toNat = 464 := rfl
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSlotB : ∀ idx (hi : idx < metas.length) (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [hSL]; exact hi)).isDup = false),
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat + 88 := fun idx hi hnd =>
    (txSlot_nd_bounds (progId := df.percProgId) hB hi hnd).2.2.1
  have hMkV : ∀ idx (hi : idx < metas.length) (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [hSL]; exact hi)).isDup = false) {sz : UInt64}
      (hFit : sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hi).key).data.size), SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) sz := fun idx hi hnd {sz} hFit =>
    txSlot_nd_spanValid (progId := df.percProgId) hB hi hnd hFit
  have hdV : DexPtrValid dData := hMkV 0 (by omega) hS.hNd0 (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide)
  have hfTV : PflPtrValid fT := hMkV 1 (by omega) hS.hNd1 (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide)
  have hfLV : PflPtrValid fL := hMkV 3 (by omega) hS.hNd3 (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide)
  have hmV : ∀ j (hj : j < kCnt), MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j))) := fun j hj => by
    obtain ⟨m, hmG, hmL, _⟩ := hS.hMktPre j hj; exact hMkV (6 + j) (by omega) (hS.hMktNd j hj) (by unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; decide)
  have hDataDisj : ∀ {j1 j2 : Nat} (h1 : j1 < metas.length) (h2 : j2 < metas.length) (hne : j1 ≠ j2)
      (hnd1 : ((txAccSpecs c metas signers)[j1]'(by rw [hSL]; exact h1)).isDup = false) (hnd2 : ((txAccSpecs c metas signers)[j2]'(by rw [hSL]; exact h2)).isDup = false)
      {sz1 sz2 : UInt64} (hf1 : sz1.toNat ≤ (c.acctOrEmpty (metas[j1]'h1).key).data.size) (hf2 : sz2.toNat ≤ (c.acctOrEmpty (metas[j2]'h2).key).data.size),
      spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j1)) sz1 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j2)) sz2 := fun {j1 j2} h1 h2 hne hnd1 hnd2 {sz1 sz2} hf1 hf2 =>
    txSlot_disj_data_any df.percProgId hB h1 h2 hne hnd1 hnd2 hf1 hf2
  have hDMi := hDataDisj (by omega) (by omega) (by omega) hS.hNd0 (hS.hMktNd i hi) (sz1 := DexOff.size) (sz2 := MktOff.size) (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide) (by obtain ⟨m, hmG, hmL, _⟩ := hS.hMktPre i hi; unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; decide)
  have hDT := hDataDisj (by omega) (by omega) (by omega) hS.hNd0 hS.hNd1 (sz1 := DexOff.size) (sz2 := PflOff.size) (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide) (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide)
  have hDL := hDataDisj (by omega) (by omega) (by omega) hS.hNd0 hS.hNd3 (sz1 := DexOff.size) (sz2 := PflOff.size) (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide) (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide)
  have hTL := hDataDisj (by omega) (by omega) (by omega) hS.hNd1 hS.hNd3 (sz1 := PflOff.size) (sz2 := PflOff.size) (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide) (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide)
  have hMiT := hDataDisj (by omega) (by omega) (by omega) (hS.hMktNd i hi) hS.hNd1 (sz1 := MktOff.size) (sz2 := PflOff.size) (by obtain ⟨m, hmG, hmL, _⟩ := hS.hMktPre i hi; unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; decide) (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide)
  have hMiL := hDataDisj (by omega) (by omega) (by omega) (hS.hMktNd i hi) hS.hNd3 (sz1 := MktOff.size) (sz2 := PflOff.size) (by obtain ⟨m, hmG, hmL, _⟩ := hS.hMktPre i hi; unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; decide) (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide)
  have hSaUnch : AccMemUnchanged s_i sa5 := fun x hx =>
    hSaOut x (Or.inr (by dsimp only at hx; have : STACK_MEM_HI.toNat = 0x300000000 := rfl; omega))
  have hSaAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sa5.mem x = s_i.mem x := fun x hx => hSaOut x (Or.inr (by omega))
  have hSaAccOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ Op23MinLoopFoot dData fT fL (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) i x → sa5.mem x = sf13.mem x :=
    fun x hx hNL => (hSaAcc x hx).trans (hInvI.hAccOut x hx hNL)
  have hCoreSpec := op23_loop_svm_foot hdV (hmV i hi) hfTV hfLV hDMi hDT hDL hMiT hMiL hTL hSaRoom hCore
  have hNextAccOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ Op23MinLoopFoot dData fT fL (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) (i + 1) x → sNext.mem x = sf13.mem x := fun x hx hNL => by
    have hNotTC : ¬ MemStackOr (TradeCoreFootprint dData mDataI fT fL) x := by
      rintro (hStk | hTC)
      · have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
        omega
      · exact hNL (tradeCoreFoot_to_minLoop (Nat.lt_succ_self i) hTC)
    exact (hCoreSpec.1 x hNotTC).trans (hSaAccOut x hx fun h => hNL (by rcases h with h | h | h | ⟨j, hj, hM⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr ⟨j, Nat.lt_succ_of_lt hj, hM⟩))))
  have hNextSpLe : sNext.stackSp.toNat ≤ (STACK_MEM_HI - 912).toNat := by have h1 := hCoreSpec.2.1.2; rw [hSaSp] at h1; exact Nat.le_trans h1 hInvI.hSpLe
  have hNextRoom : StackRoom sNext ((kCnt - (i + 1)) * 2232) := by
    have hR := hInvI.hRoom; have hSub : kCnt - i = (kCnt - (i + 1)) + 1 := by omega
    have hMul : (kCnt - i) * 2232 = (kCnt - (i + 1)) * 2232 + 2232 := by rw [hSub, Nat.add_mul]
    exact hCoreSpec.2.1.room_after (need := (kCnt - (i + 1)) * 2232) ⟨by rw [hSaSp, ← hMul]; exact hR.1, by rw [hSaSp]; exact hR.2⟩
  have hNextStk : ∀ x : UInt64, (STACK_MEM_HI - 576).toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → sNext.mem x = sf13.mem x := fun x hx1 hx2 => by
    have h912 : (STACK_MEM_HI - 912).toNat = 0x300000000 - 912 := by decide
    have h576 : (STACK_MEM_HI - 576).toNat = 0x300000000 - 576 := by decide
    have hCF := hCoreSpec.2.2 x (by rw [hSaSp]; have := hInvI.hSpLe; omega) hx2
    rw [hCF, hSaOut x (Or.inr (by omega))]; exact hInvI.hStk x hx1 hx2
  let k0 := (metas[0]'(by omega)).key; let mktI := (metas[6 + i]'(by omega)).key; let k5 := (metas[5]'(by omega)).key
  have hKpFacts : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))).toNat + 32 ≤ 2 ^ 64 ∧
      STACK_MEM_HI.toNat ≤ (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))).toNat ∧
      spansDisjoint dData DexOff.size (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 32 ∧
      spansDisjoint mDataI MktOff.size (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 32 ∧
      spansDisjoint fT PflOff.size (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 32 ∧
      spansDisjoint fL PflOff.size (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 32 ∧
      readPubkey sa5 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) = mktI := by
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 6 + i) (by omega) (hS.hMktNd i hi)
    have hKp := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) (by have := hI.2.1; omega)
    have hDP := hSlotB (6 + i) (by omega) (hS.hMktNd i hi)
    have h32n : (32 : UInt64).toNat = 32 := rfl
    have mkKeyDisj : ∀ {j0 : Nat} (hj0 : j0 < metas.length) (hne : j0 ≠ 6 + i) (hnd0 : ((txAccSpecs c metas signers)[j0]'(by rw [hSL]; exact hj0)).isDup = false)
        {sz0 : UInt64} (hFit : sz0.toNat ≤ (c.acctOrEmpty (metas[j0]'hj0).key).data.size),
        spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0)) sz0 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 32 := fun {j0} hj0 hne hnd0 {sz0} hFit => by
      have hDP0 := hSlotB j0 hj0 hnd0
      have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj0 (by omega) hne hnd0 (hS.hMktNd i hi)
      unfold spansDisjoint at hDJ ⊢; rcases hDJ with h | h; left; omega; right; omega
    have hD_k := mkKeyDisj (by omega) (by omega) hS.hNd0 (sz0 := DexOff.size) (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide)
    have hT_k := mkKeyDisj (by omega) (by omega) hS.hNd1 (sz0 := PflOff.size) (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide)
    have hL_k := mkKeyDisj (by omega) (by omega) hS.hNd3 (sz0 := PflOff.size) (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide)
    have hM_k : spansDisjoint mDataI MktOff.size (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 32 := by dsimp only [mDataI]; unfold spansDisjoint; right; omega
    have hRdK : readPubkey sa5 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) = mktI := by
      refine (readPubkey_eq_of_memEqRange (s2 := serializeTx c metas signers ix df.percProgId) (by omega) fun x hx => ?_).trans hI.2.2.2.1
      have hNotL : ¬ Op23MinLoopFoot dData fT fL (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) i x := by
        rintro (hD | hT | hL' | ⟨j, hj, hM⟩)
        · exact spansDisjoint_elim' hD_k (dexTradeMut_sub hdV hD) hx
        · exact spansDisjoint_elim' hT_k (hT.subset_pfl hfTV) hx
        · exact spansDisjoint_elim' hL_k (hL'.subset_pfl hfLV) hx
        · obtain ⟨m, hmG, hmL, _⟩ := hS.hMktPre j (Nat.lt_trans hj hi)
          exact spansDisjoint_elim' (mkKeyDisj (j0 := 6 + j) (sz0 := MktOff.size) (by omega) (by omega) (hS.hMktNd j (Nat.lt_trans hj hi)) (by unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; decide)) (mktTradeMut_sub (hmV j (Nat.lt_trans hj hi)) hM) hx
      have hLoX : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpan at hx; have := hI.1; omega
      have hNot5 : ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 40 ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + (c.acctOrEmpty k5).data.size + 10240) := by
        have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (by omega : 5 < metas.length) (by omega) (by omega) hS.hNd5 (hS.hMktNd i hi)
        dsimp only [k5]; unfold inSpan at hx; rcases hDJ with h | h <;> omega
      exact ((hSaAccOut x hLoX hNotL).trans (hS.hSf13CpiAcc x hLoX hNot5)).trans (congrFun (serializeTxWithCpi_mem ..) x)
    exact ⟨by omega, by have := hI.1; omega, hD_k, hM_k, hT_k, hL_k, hRdK⟩
  let mktPtrs := (op23Mkts metas kCnt hLen).map fun p => (p.1, AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) p.2))
  have hStepNext : k0 = df.dexKey → SvmMultiMktStep dData mktPtrs [fT, fL] sf13 sNext := fun hk0 => by
    have hPreStep := hInvI.hStep hk0
    have hZSi : ∀ f ∈ [fT, fL], SvmPflSlotsZeroClean f s_i := hPreStep.zClean
    have hZSa : ∀ f ∈ [fT, fL], SvmPflSlotsZeroClean f sa5 := fun f hf => by
      have hA := SvmMktStep.of_accMem mktI (sa5.readU64 (mDataI + MktOff.marketId)) hdV (hmV i hi)
        (fun f' hf' => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'; rcases hf' with rfl | rfl; exact hfTV; exact hfLV) hZSi hSaUnch
      exact hA.zClean f hf
    have hZSa' : SvmPflSlotsZeroClean fT sa5 ∧ SvmPflSlotsZeroClean fL sa5 := ⟨hZSa fT (by simp), hZSa fL (by simp)⟩
    have hStepCore : SvmMktStep dData mDataI mktI (sa5.readU64 (mDataI + MktOff.marketId)) [fT, fL] sa5 sNext ∧
        sNext.readU64 (mDataI + MktOff.marketId) = sa5.readU64 (mDataI + MktOff.marketId) := by
      have hA0 := hSaA0
      cases htl : (tLong != 0) <;> simp only [htl, Bool.false_eq_true, ↓reduceIte] at hCore
      · rcases hCore with ⟨_, hN⟩ | ⟨_, hC⟩
        · have hS' := tradeNettedCore_step mktI hdV (hmV i hi) hfLV hfTV hDMi hDL hDT hMiL hMiT (spansDisjoint_symm hTL) hSaRoom hZSa'.2 hZSa'.1
            (by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.2.2.2.2) (by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.1)
            (by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.1)
            ⟨by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.1, by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.2.1,
             by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.2.2.2.1, by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.2.2.1⟩ hN
          exact ⟨hS'.1.swap2, hS'.2.2⟩
        · have hNeed : tradeCoreStackNeed (sa5.readU8 (argsBuf + 8)) ≤ 2232 := by unfold tradeCoreStackNeed; split <;> omega
          have hS' := tradeCore_step mktI hdV (hmV i hi) hfLV hfTV hDMi hDL hDT hMiL hMiT (spansDisjoint_symm hTL) (hSaRoom.mono hNeed) hZSa'.2 hZSa'.1
            (by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.2.2.2.2) (by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.1)
            (by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.1)
            ⟨by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.1, by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.2.1,
             by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.2.2.2.1, by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.2.2.1⟩ hC
          exact ⟨hS'.1.swap2, hS'.2.2.2⟩
      · rcases hCore with ⟨_, hN⟩ | ⟨_, hC⟩
        · have hS' := tradeNettedCore_step mktI hdV (hmV i hi) hfTV hfLV hDMi hDT hDL hMiT hMiL hTL hSaRoom hZSa'.1 hZSa'.2
            (by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.2.2.2.2) (by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.1)
            (by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.1)
            ⟨by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.1, by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.2.1,
             by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.2.2.1, by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.2.2.2.1⟩ hN
          exact ⟨hS'.1, hS'.2.2⟩
        · have hNeed : tradeCoreStackNeed (sa5.readU8 (argsBuf + 8)) ≤ 2232 := by unfold tradeCoreStackNeed; split <;> omega
          have hS' := tradeCore_step mktI hdV (hmV i hi) hfTV hfLV hDMi hDT hDL hMiT hMiL hTL (hSaRoom.mono hNeed) hZSa'.1 hZSa'.2
            (by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.2.2.2.2) (by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.1)
            (by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.1)
            ⟨by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.1, by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.2.1,
             by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.2.2.1, by rw [u64_add_0] at hA0; rw [hA0]; exact hKpFacts.2.2.2.2.2.1⟩ hC
          exact ⟨hS'.1, hS'.2.2.2⟩
    have hInMkt : (mktI, mDataI) ∈ mktPtrs := by
      simp only [mktPtrs, op23Mkts, List.mem_map, Prod.mk.injEq]
      exact ⟨(mktI, 6 + i), ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩, rfl, rfl⟩
    have hOthMkt : ∀ {mk' mD'} (o : Ptr), (mk', mD') ∈ mktPtrs → mD' ≠ mDataI → o.toNat + 8 ≤ MktOff.size.toNat →
        sNext.readU64 (mD' + o) = sa5.readU64 (mD' + o) := fun {mk' mD'} o hMem' hNe hFit => by
      simp only [mktPtrs, op23Mkts, List.mem_map, Prod.mk.injEq] at hMem'
      rcases hMem' with ⟨⟨_, _⟩, ⟨j', _, hPr'⟩, rfl, rfl⟩
      rcases hPr' with ⟨rfl, rfl⟩
      have hJNe : j'.val ≠ i := fun e => hNe (congrArg (fun idx => AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + idx))) e)
      have hmJ' := hmV j'.val j'.isLt
      refine hmJ'.memEqOutside_readU64 (off := o) hFit hCoreSpec.1 fun x hx hTC => by
        have hxIn := hmJ'.inSpan_sub (off := o) (w := 8) hFit hx
        obtain ⟨mJ', hmJG', hmJL', _⟩ := hS.hMktPre j'.val j'.isLt
        obtain ⟨mI', hmIG', hmIL', _⟩ := hS.hMktPre i hi
        rcases tradeCoreFootprint_sub_accts (x := x) hdV (hmV i hi) hfTV hfLV hTC with h | h | h | h
        · exact spansDisjoint_elim' (hDataDisj (by omega) (by have := j'.isLt; omega) (by omega) hS.hNd0 (hS.hMktNd j'.val j'.isLt) (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide) (by unfold Chain.acctOrEmpty; rw [hmJG', hmJL'.2.1]; decide)) h hxIn
        · exact spansDisjoint_elim' (hDataDisj (by omega) (by have := j'.isLt; omega) (by omega) (hS.hMktNd i hi) (hS.hMktNd j'.val j'.isLt) (by unfold Chain.acctOrEmpty; rw [hmIG', hmIL'.2.1]; decide) (by unfold Chain.acctOrEmpty; rw [hmJG', hmJL'.2.1]; decide)) h hxIn
        · exact spansDisjoint_elim' (hDataDisj (by omega) (by have := j'.isLt; omega) (by omega) hS.hNd1 (hS.hMktNd j'.val j'.isLt) (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide) (by unfold Chain.acctOrEmpty; rw [hmJG', hmJL'.2.1]; decide)) h hxIn
        · exact spansDisjoint_elim' (hDataDisj (by omega) (by have := j'.isLt; omega) (by omega) hS.hNd3 (hS.hMktNd j'.val j'.isLt) (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide) (by unfold Chain.acctOrEmpty; rw [hmJG', hmJL'.2.1]; decide)) h hxIn
    have hOthAcc : ∀ {mk' mD'} (o : Ptr), (mk', mD') ∈ mktPtrs → mD' ≠ mDataI → o.toNat + 8 ≤ MktOff.size.toNat →
        sa5.readU64 (mD' + o) = s_i.readU64 (mD' + o) := fun {mk' mD'} o hMem' _ hFit => by
      simp only [mktPtrs, op23Mkts, List.mem_map, Prod.mk.injEq] at hMem'
      rcases hMem' with ⟨⟨_, _⟩, ⟨j', _, hPr'⟩, rfl, rfl⟩
      rcases hPr' with ⟨rfl, rfl⟩
      have hmJ' := hmV j'.val j'.isLt
      refine readU64_eq_of_memEqRange (hmJ'.off_noWrap (off := o) (w := 8) hFit (by decide)).2.1 fun x hx => ?_
      have h1 := (hmJ'.inSpan_sub (off := o) (w := 8) hFit hx).1
      have h2 := txSlot_dataPtr_ge_accLo df.percProgId hB (by have := j'.isLt; omega : 6 + j'.val < metas.length) (hS.hMktNd j'.val j'.isLt)
      exact hSaAcc x (by omega)
    have hNdMF' : (mktPtrs.map Prod.fst).Nodup := by simpa [mktPtrs, List.map_map, Function.comp_def] using hNdMF
    have hInj : ∀ {a b1 b2}, (a, b1) ∈ mktPtrs → (a, b2) ∈ mktPtrs → b1 = b2 := (nodup_map_inj mktPtrs hNdMF' hNdMP).1
    have hAccMulti : SvmMultiMktStep dData mktPtrs [fT, fL] s_i sa5 :=
      SvmMktStep.embed hNdMP hNdMF' hInMkt
        (readU64_eq_of_memEqRange ((hmV i hi).off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
          hSaAcc x (by have := ((hmV i hi).inSpan_sub (off := MktOff.marketId) (w := 8) (by decide) hx).1; have := txSlot_dataPtr_ge_accLo df.percProgId hB (by omega : 6 + i < metas.length) (hS.hMktNd i hi); omega))
        hOthAcc
        (SvmMktStep.of_accMem mktI (s_i.readU64 (mDataI + MktOff.marketId)) hdV (hmV i hi)
          (fun f' hf' => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'; rcases hf' with rfl | rfl; exact hfTV; exact hfLV) hZSi hSaUnch)
    have hCoreMulti : SvmMultiMktStep dData mktPtrs [fT, fL] sa5 sNext :=
      SvmMktStep.embed hNdMP hNdMF' hInMkt hStepCore.2 hOthMkt hStepCore.1
    exact (hPreStep.trans hNdMF' hInj hAccMulti).trans hNdMF' hInj hCoreMulti
  exact ⟨sNext, ⟨by omega, hNextSpLe, hNextRoom, hNextStk, hNextAccOut, hStepNext, hRest⟩⟩

theorem op23_dispatch_pres
    {df : DeploymentFacts} {pflKeys : List Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hPol : CpiPolicyAgave df.percProgId hCpi) (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainDexLifecycleInv df pflKeys c)
    {sPost : SvmState} (hGlob' : ChainGlobalInv df (commitTx c metas signers sPost))
    (hSideAny : ∃ ks, ChainAllMktsSideRawSumInv df (commitTx c metas signers sPost) ks)
    (hCoh' : ChainAllPflLegCoherent df (commitTx c metas signers sPost))
    (hRun : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    ChainDexLifecycleInv df pflKeys (commitTx c metas signers sPost) := by
  obtain ⟨kCnt, sf13, dPre, p1Pre, p3Pre, hS⟩ := op23_setup_min hPol hB hRun
  have hLen := hS.hLen; have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  let specs := txAccSpecs c metas signers
  let k0 := (metas[0]'(by omega)).key; let k1 := (metas[1]'(by omega)).key; let k3 := (metas[3]'(by omega)).key; let k5 := (metas[5]'(by omega)).key
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let fT := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fL := AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)
  let mkts := op23Mkts metas kCnt hLen
  let mktPtrs := mkts.map fun p => (p.1, AccountView.dataPtr (accPtr ACC_MEM_LO specs p.2))
  have hMkV : ∀ idx (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false) {sz : UInt64}
      (hFit : sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hi).key).data.size), SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) sz := fun idx hi hnd {sz} hFit =>
    txSlot_nd_spanValid (progId := df.percProgId) hB hi hnd hFit
  have hdV : DexPtrValid dData := hMkV 0 (by omega) hS.hNd0 (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide)
  have hfTV : PflPtrValid fT := hMkV 1 (by omega) hS.hNd1 (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide)
  have hfLV : PflPtrValid fL := hMkV 3 (by omega) hS.hNd3 (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide)
  have hmV : ∀ j (hj : j < kCnt), MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j))) := fun j hj => by
    obtain ⟨m, hmG, hmL, _⟩ := hS.hMktPre j hj; exact hMkV (6 + j) (by omega) (hS.hMktNd j hj) (by unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; decide)
  have hNdMap : ∀ {α β : Type} {f : α → β} {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup := by
    intro α β f l hNd hInj; induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hNd; simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, ih hNd.2 fun a ha b hb => hInj a (by simp [ha]) b (by simp [hb])⟩
      obtain ⟨y, hy, hEq⟩ := List.mem_map.mp h
      exact hNd.1 (hInj y (by simp [hy]) x (by simp) hEq ▸ hy)
  have hNdMF : (mkts.map Prod.fst).Nodup := by
    have hMap : mkts.map Prod.fst = (List.finRange kCnt).map fun j => (metas[6 + j.val]'(by have := j.isLt; omega)).key := by
      simp [mkts, op23Mkts, List.map_map, Function.comp_def]
    rw [hMap]; refine hNdMap (List.nodup_finRange kCnt) fun a _ b _ hEq => Classical.byContradiction fun hNe => by
      have hVNe : 6 + a.val ≠ 6 + b.val := fun h => hNe (Fin.ext (by omega))
      exact txAccSpecs_nonDup_key_ne c metas signers (by have := a.isLt; omega) (by have := b.isLt; omega) hVNe (hS.hMktNd a.val a.isLt) (hS.hMktNd b.val b.isLt) hEq
  have hNdMP : (mktPtrs.map Prod.snd).Nodup := by
    have hMap : mktPtrs.map Prod.snd = (List.finRange kCnt).map fun j => AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) := by
      simp [mktPtrs, mkts, op23Mkts, List.map_map, Function.comp_def]
    rw [hMap]; refine hNdMap (List.nodup_finRange kCnt) fun a _ b _ hEq => Classical.byContradiction fun hNe => by
      have hVNe : 6 + a.val ≠ 6 + b.val := fun h => hNe (Fin.ext (by omega))
      obtain ⟨mA, hmAG, hmAL, _⟩ := hS.hMktPre a.val a.isLt
      obtain ⟨mB, hmBG, hmBL, _⟩ := hS.hMktPre b.val b.isLt
      have hDis := txSlot_disj_data_any df.percProgId hB (i := 6 + a.val) (j := 6 + b.val) (by have := a.isLt; omega) (by have := b.isLt; omega) hVNe
        (hS.hMktNd a.val a.isLt) (hS.hMktNd b.val b.isLt) (li := MktOff.size) (lj := MktOff.size)
        (by unfold Chain.acctOrEmpty; rw [hmAG, hmAL.2.1]; decide) (by unfold Chain.acctOrEmpty; rw [hmBG, hmBL.2.1]; decide)
      have hInA : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + a.val))) MktOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + a.val))) :=
        ⟨Nat.le_refl _, by have : MktOff.size.toNat = 464 := rfl; have := (hmV a.val a.isLt).2; omega⟩
      have hInB : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + b.val))) MktOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + a.val))) := by
        rw [← hEq]; exact ⟨Nat.le_refl _, by have : MktOff.size.toNat = 464 := rfl; have := (hmV b.val b.isLt).2; omega⟩
      exact spansDisjoint_elim' hDis hInA hInB
  have hSf13Agree : ∀ {j : Nat} (hj : j < metas.length) (hnd : (specs[j]'(by rw [hSL]; exact hj)).isDup = false) (hne5 : j ≠ 5) {sz : UInt64},
      sz.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size →
      ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs j)) sz x → sf13.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun {j} hj hnd hne5 {sz} hFit x hx => by
    dsimp only [specs, k5] at hx ⊢
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
    have hLoX : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpan at hx; have := hI.1; omega
    have hNot5 : ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 40 ≤ x.toNat ∧
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + (c.acctOrEmpty (metas[5]'(by omega)).key).data.size + 10240) := by
      have hx0 : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 0) sz x := by rw [u64_add_0]; exact hx
      have hF := slot_inSlotFull_of_span (progId := df.percProgId) hB hj hnd (off := 0) (w := sz)
        (by rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add]; exact hFit) hx0
      exact fun h5 => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj hne5.symm hS.hNd5 hnd hF
        (by unfold inSlotFull inSpanNat; have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)
    exact (hS.hSf13CpiAcc x hLoX hNot5).trans (congrFun (serializeTxWithCpi_mem ..) x)
  have hStepBase : k0 = df.dexKey → SvmMultiMktStep dData mktPtrs [fT, fL] sf13 sf13 := fun hk0 => by
    apply SvmMultiMktStep.refl; intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (svm_pfl_pre_bridge hB (by omega) hS.hNd1 hS.hP1Get hS.hLiveP1.2.1
        (hSf13Agree (by omega) hS.hNd1 (by omega) (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide))).2.2.2.2.1
        (hInv.2.2.2.2.1 k1 p1Pre hS.hP1Get hS.hLiveP1 (hS.hDexP1.trans hk0)).2.1
    · exact (svm_pfl_pre_bridge hB (by omega) hS.hNd3 hS.hP3Get hS.hLiveP3.2.1
        (hSf13Agree (by omega) hS.hNd3 (by omega) (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide))).2.2.2.2.1
        (hInv.2.2.2.2.1 k3 p3Pre hS.hP3Get hS.hLiveP3 (hS.hDexP3.trans hk0)).2.1
  have hInv0 : Op23WdrLoopInv df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre hS 0 sf13 :=
    { hiLe := Nat.zero_le _, hSpLe := by rw [hS.hSf13Sp]; exact Nat.le_refl _,
      hRoom := ⟨by rw [hS.hSf13Sp]; have := hS.hkLe; have h912 : (STACK_MEM_HI - 912).toNat = 0x300000000 - 912 := by decide
                   change (kCnt - 0) * 2232 ≤ (STACK_MEM_HI - 912).toNat; omega,
                by rw [hS.hSf13Sp]; decide⟩,
      hStk := fun _ _ _ => rfl, hAccOut := fun _ _ _ => rfl, hStep := hStepBase, hLoop := hS.hLoop }
  have hRunTo : ∀ n, n ≤ kCnt → ∃ s_n, Op23WdrLoopInv df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre hS n s_n := by
    intro n hn; induction n with
    | zero => exact ⟨sf13, hInv0⟩
    | succ m ih => obtain ⟨s_m, hSm⟩ := ih (Nat.le_of_succ_le hn); exact op23_loop_step_wdr hB hS hNdMF hNdMP hn hSm
  obtain ⟨sEnd, hEnd'⟩ := hRunTo kCnt (Nat.le_refl kCnt)
  have hEndEq : sEnd = sPost := by
    have hLoopE := hEnd'.hLoop; unfold Program.settleMatcherOffersLoop at hLoopE
    have hModK : (UInt64.ofNat kCnt).toNat = kCnt := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hS.hkLe; omega)]
    by_cases hLt8 : UInt64.ofNat kCnt < MAX_LEGS
    · simp only [hLt8, ↓reduceDIte] at hLoopE; have hLoopE := bind_loadU64_ok hLoopE
      have hCtx24 : sEnd.readU64 ((STACK_MEM_HI - 576) + 24) = UInt64.ofNat kCnt := by
        refine (readU64_eq_of_memEqRange (by decide) fun x hx => hEnd'.hStk x
          (by have h576 : (STACK_MEM_HI - 576).toNat = 0x300000000 - 576 := by decide
              have h576_24 : (STACK_MEM_HI - 576 + 24).toNat = 0x300000000 - 552 := by decide
              have h8n : (8 : UInt64).toNat = 8 := rfl
              have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl; unfold inSpan at hx; omega)
          (by have h576 : (STACK_MEM_HI - 576).toNat = 0x300000000 - 576 := by decide
              have h576_24 : (STACK_MEM_HI - 576 + 24).toNat = 0x300000000 - 552 := by decide
              have h8n : (8 : UInt64).toNat = 8 := rfl
              have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl; unfold inSpan at hx; omega)).trans hS.hSf13Ctx24
      rw [hCtx24] at hLoopE
      rw [ite_eq_right (fun h => Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp h))] at hLoopE; cases hLoopE; rfl
    · simp only [hLt8, ↓reduceDIte] at hLoopE; cases hLoopE; rfl
  have hEnd : Op23WdrLoopInv df c metas signers ix sPost hCpi kCnt sf13 dPre p1Pre p3Pre hS kCnt sPost := hEndEq ▸ hEnd'
  have hLoopSub : ∀ x, Op23MinLoopFoot dData fT fL (fun j => accPtr ACC_MEM_LO specs (6 + j)) kCnt x →
      inSpan dData DexOff.size x ∨ inSpan fT PflOff.size x ∨ inSpan fL PflOff.size x ∨
      ∃ j, j < kCnt ∧ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j))) MktOff.size x := fun x hx => by
    rcases hx with hD | hT | hL | ⟨j, hj, hM⟩
    · exact Or.inl (dexTradeMut_sub hdV hD)
    · exact Or.inr (Or.inl (hT.subset_pfl hfTV))
    · exact Or.inr (Or.inr (Or.inl (hL.subset_pfl hfLV)))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, mktTradeMut_sub (hmV j hj) hM⟩))
  have hMetaEq : ∀ (j : Nat) (hj : j < metas.length) (hnd : (specs[j]'(by rw [hSL]; exact hj)).isDup = false), j ≠ 5 →
      ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO specs j) x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun j hj hnd hne5 x hx => by
    dsimp only [specs] at hx hnd ⊢
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hFull := inSlotHeaderOrData_sub_inSlotFull (by have := hI.2.1; omega) (inSlotOwnerDataLen_sub_inSlotHeaderOrData hx)
    have hLoX : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSlotFull inSpanNat at hFull; have := hI.1; omega
    have hNot5 : ¬ ((accPtr ACC_MEM_LO specs 5).toNat + 40 ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty k5).data.size + 10240) :=
      fun h5 => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj hne5.symm hS.hNd5 hnd hFull
        (by dsimp only [specs, k5] at h5; unfold inSlotFull inSpanNat; have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)
    have hNotL : ¬ Op23MinLoopFoot dData fT fL (fun j' => accPtr ACC_MEM_LO specs (6 + j')) kCnt x := fun hL => by
      have hDis : ∀ {j0 : Nat} (hj0 : j0 < metas.length) (hnd0 : (specs[j0]'(by rw [hSL]; exact hj0)).isDup = false) {sz0 : UInt64},
          sz0.toNat ≤ (c.acctOrEmpty (metas[j0]'hj0).key).data.size → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs j0)) sz0 x := fun {j0} hj0 hnd0 {sz0} _ hIn => by
        dsimp only [specs] at hIn
        have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0) (by have := (serializeTx_slot_info c metas signers ix df.percProgId hB hj0 hnd0).2.1; omega)
        by_cases hEq : j0 = j
        · subst hEq; unfold inSlotOwnerDataLen inSpanNat at hx; unfold inSpan at hIn
          rcases hx with hx | hx
          · have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0) 40 40 (by have := hI.2.1; omega); rw [h40] at hx; omega
          · have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0) 80 80 (by have := hI.2.1; omega); rw [h80] at hx; omega
        · exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj0 hj hEq hnd0 hnd hFull (by unfold inSlotFull inSpanNat; unfold inSpan at hIn; omega)
      rcases hL with hD | hT | hL' | ⟨j', hj', hM⟩
      · exact hDis (by omega) hS.hNd0 (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide) (dexTradeMut_sub hdV hD)
      · exact hDis (by omega) hS.hNd1 (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide) (hT.subset_pfl hfTV)
      · exact hDis (by omega) hS.hNd3 (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide) (hL'.subset_pfl hfLV)
      · obtain ⟨m', hmG', hmL', _⟩ := hS.hMktPre j' hj'
        exact hDis (by omega) (hS.hMktNd j' hj') (by unfold Chain.acctOrEmpty; rw [hmG', hmL'.2.1]; decide) (mktTradeMut_sub (hmV j' hj') hM)
    exact ((hEnd.hAccOut x hLoX hNotL).trans (hS.hSf13CpiAcc x hLoX hNot5)).trans (congrFun (serializeTxWithCpi_mem ..) x)
  have hPostSlotData : ∀ idx (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false) (hne5 : idx ≠ 5)
      {off len : Nat} {aPre : ChainAcct} (_ : c.accts (metas[idx]'hi).key = some aPre) (_ : off + len ≤ aPre.data.size)
      (hNM : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + UInt64.ofNat off) (UInt64.ofNat len) x →
        ¬ Op23MinLoopFoot dData fT fL (fun j => accPtr ACC_MEM_LO specs (6 + j)) kCnt x),
      ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + UInt64.ofNat off) (UInt64.ofNat len) x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun idx hi hnd hne5 {off len aPre} hGet hFit hNM x hx => by
    dsimp only [specs] at hx hNM ⊢
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
    have hOr : (c.acctOrEmpty (metas[idx]'hi).key).data.size = aPre.data.size := by unfold Chain.acctOrEmpty; rw [hGet]
    have hF := slot_inSlotFull_of_span (progId := df.percProgId) hB hi hnd (off := UInt64.ofNat off) (w := UInt64.ofNat len)
      (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hOr]; exact hFit) hx
    have hLoX : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSlotFull inSpanNat at hF; have := hI.1; omega
    have hNot5 : ¬ ((accPtr ACC_MEM_LO specs 5).toNat + 40 ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty k5).data.size + 10240) :=
      fun h5 => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 5) (j := idx) (by omega) hi hne5.symm hS.hNd5 hnd hF
        (by dsimp only [specs, k5] at h5; unfold inSlotFull inSpanNat; have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)
    exact ((hEnd.hAccOut x hLoX (hNM x hx)).trans (hS.hSf13CpiAcc x hLoX hNot5)).trans (congrFun (serializeTxWithCpi_mem ..) x)
  have hDisjNotLoop : ∀ idx (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false)
      (sz : UInt64) (_ : sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hi).key).data.size) {off len : Nat}
      (hSub : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + UInt64.ofNat off) (UInt64.ofNat len) x → inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) sz x)
      (hSelf : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + UInt64.ofNat off) (UInt64.ofNat len) x →
        (idx = 0 → ¬ DexTradeMut dData x) ∧ (idx = 1 → ¬ PflMutableFootprint fT x) ∧ (idx = 3 → ¬ PflMutableFootprint fL x) ∧
        (∀ j < kCnt, idx = 6 + j → ¬ MktTradeMut (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j))) x)),
      ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + UInt64.ofNat off) (UInt64.ofNat len) x →
        ¬ Op23MinLoopFoot dData fT fL (fun j => accPtr ACC_MEM_LO specs (6 + j)) kCnt x := fun idx hi hnd sz hFitSz {off len} hSub hSelf x hx hL => by
    have hDis : ∀ {j0 : Nat} (hj0 : j0 < metas.length) (hne : j0 ≠ idx) (hnd0 : (specs[j0]'(by rw [hSL]; exact hj0)).isDup = false) {sz0 : UInt64},
        sz0.toNat ≤ (c.acctOrEmpty (metas[j0]'hj0).key).data.size → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs j0)) sz0 x := fun {j0} hj0 hne hnd0 {sz0} hFit0 hIn0 =>
      spansDisjoint_elim' (txSlot_disj_data_any df.percProgId hB hj0 hi hne hnd0 hnd hFit0 hFitSz) hIn0 (hSub x hx)
    rcases hL with hD | hT | hL' | ⟨j, hj, hM⟩
    · by_cases e : idx = 0; · exact (hSelf x hx).1 e hD
      · exact hDis (by omega) (Ne.symm e) hS.hNd0 (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide) (dexTradeMut_sub hdV hD)
    · by_cases e : idx = 1; · exact (hSelf x hx).2.1 e hT
      · exact hDis (by omega) (Ne.symm e) hS.hNd1 (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide) (hT.subset_pfl hfTV)
    · by_cases e : idx = 3; · exact (hSelf x hx).2.2.1 e hL'
      · exact hDis (by omega) (Ne.symm e) hS.hNd3 (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide) (hL'.subset_pfl hfLV)
    · by_cases e : idx = 6 + j; · exact (hSelf x hx).2.2.2 j hj e hM
      · obtain ⟨m, hmG, hmL, _⟩ := hS.hMktPre j hj
        exact hDis (by omega) (Ne.symm e) (hS.hMktNd j hj) (by unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; decide) (mktTradeMut_sub (hmV j hj) hM)
  have hDFroz : sPost.readU32 (dData + 0) = MAGIC_DEX ∧ sPost.readU64 (dData + DexOff.nextMarketId) = acctDexNextMarketId dPre := by
    have hD_0 := hDisjNotLoop 0 (by omega) hS.hNd0 DexOff.size (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide) (off := 0) (len := 4)
      (fun x hx => hdV.inSpan_sub (off := 0) (w := 4) (by decide) (by rwa [show UInt64.ofNat 0 = (0 : UInt64) from rfl, show UInt64.ofNat 4 = (4 : UInt64) from rfl] at hx))
      (fun x hx => ⟨fun _ => dex_imm_not_mut hdV (off := 0) (len := 4) (by decide) x hx, fun h => by omega, fun h => by omega, fun _ _ h => by omega⟩)
    have hD_72 := hDisjNotLoop 0 (by omega) hS.hNd0 DexOff.size (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide) (off := 72) (len := 8)
      (fun x hx => hdV.inSpan_sub (off := DexOff.nextMarketId) (w := 8) (by decide) hx)
      (fun x hx => ⟨fun _ => dex_imm_not_mut hdV (off := 72) (len := 8) (by decide) x hx, fun h => by omega, fun h => by omega, fun _ _ h => by omega⟩)
    exact ⟨(readU32_eq_of_memEqRange (hdV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx =>
        hPostSlotData 0 (by omega) hS.hNd0 (by decide) (off := 0) (len := 4) hS.hDGet (by rw [hS.hLiveD.2.1]; decide) hD_0 x hx).trans
        ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB (by omega) hS.hNd0 hS.hDGet 0 (by rw [hS.hLiveD.2.1]; decide)).trans hS.hLiveD.2.2),
      (readU64_eq_of_memEqRange (hdV.off_noWrap (off := DexOff.nextMarketId) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        hPostSlotData 0 (by omega) hS.hNd0 (by decide) (off := 72) (len := 8) hS.hDGet (by rw [hS.hLiveD.2.1]; decide) hD_72 x hx).trans
        (serializeTx_slot_readU64_at c metas signers ix df.percProgId hB (by omega) hS.hNd0 hS.hDGet DexOff.nextMarketId (by rw [hS.hLiveD.2.1]; decide))⟩
  have hMktFrozAndSt : ∀ j (hj : j < kCnt),
      sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + 0) = MAGIC_MARKET ∧
      readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + MktOff.dex) = k0 ∧
      (∀ mPre, c.accts (metas[6 + j]'(by omega)).key = some mPre →
        sPost.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + MktOff.status) = acctMktStatus mPre) := fun j hj => by
    obtain ⟨mPre, hmG, hmL, hmD⟩ := hS.hMktPre j hj; have hmVj := hmV j hj
    have hMktSz464 : MktOff.size.toNat = 464 := rfl
    have hMSt4 : MktOff.status.toNat = 4 := rfl
    have hM_0 := hDisjNotLoop (6 + j) (by omega) (hS.hMktNd j hj) MktOff.size (by unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; decide) (off := 0) (len := 4)
      (fun x hx => hmVj.inSpan_sub (off := 0) (w := 4) (by decide) (by rwa [show UInt64.ofNat 0 = (0 : UInt64) from rfl, show UInt64.ofNat 4 = (4 : UInt64) from rfl] at hx))
      (fun x hx => ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun j' _ h => by
        have hEq : j' = j := by omega
        subst hEq; unfold inSpan at hx; have h4 : (UInt64.ofNat 4).toNat = 4 := rfl
        have hO : (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j')) + UInt64.ofNat 0).toNat = (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j'))).toNat := by
          rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0]
        rw [hO] at hx; have hSub : x.toNat - (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j'))).toNat < 4 := by omega
        have hEqX : AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j')) + UInt64.ofNat (0 + (x.toNat - (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j'))).toNat)) = x := by
          apply UInt64.toNat_inj.mp; rw [u64_add_ofNat_toNat_noWrap (by have := hmVj.2; omega)]; omega
        rw [← hEqX]; exact mkt_imm_not_mut hmVj (off := 0) (by omega) _ hSub⟩)
    have hM_16 := hDisjNotLoop (6 + j) (by omega) (hS.hMktNd j hj) MktOff.size (by unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; decide) (off := 16) (len := 32)
      (fun x hx => hmVj.inSpan_sub (off := MktOff.dex) (w := 32) (by decide) hx)
      (fun x hx => ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun j' _ h => by
        have hEq : j' = j := by omega
        subst hEq; unfold inSpan at hx; have h32 : (UInt64.ofNat 32).toNat = 32 := rfl
        have hO : (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j')) + UInt64.ofNat 16).toNat = (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j'))).toNat + 16 :=
          u64_add_ofNat_toNat_noWrap (by have := hmVj.2; omega)
        rw [hO] at hx; have hSub : x.toNat - ((AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j'))).toNat + 16) < 32 := by omega
        have hEqX : AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j')) + UInt64.ofNat (16 + (x.toNat - ((AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j'))).toNat + 16))) = x := by
          apply UInt64.toNat_inj.mp; rw [u64_add_ofNat_toNat_noWrap (by have := hmVj.2; omega)]; omega
        rw [← hEqX]; exact mkt_imm_not_mut hmVj (off := 16) (by omega) _ hSub⟩)
    have hM_4 := hDisjNotLoop (6 + j) (by omega) (hS.hMktNd j hj) MktOff.size (by unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; decide) (off := 4) (len := 1)
      (fun x hx => hmVj.inSpan_sub (off := MktOff.status) (w := 1) (by decide) (by rwa [show UInt64.ofNat 4 = MktOff.status from rfl, show UInt64.ofNat 1 = (1 : UInt64) from rfl] at hx))
      (fun x hx => ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun j' _ h => by
        have hEq : j' = j := by omega
        subst hEq; unfold inSpan at hx; have h1 : (UInt64.ofNat 1).toNat = 1 := rfl
        have hO : (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j')) + UInt64.ofNat 4).toNat = (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j'))).toNat + 4 :=
          u64_add_ofNat_toNat_noWrap (by have := hmVj.2; omega)
        rw [hO] at hx; have hEqX : x = AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j')) + UInt64.ofNat (4 + 0) := by
          apply UInt64.toNat_inj.mp; rw [u64_add_ofNat_toNat_noWrap (by have := hmVj.2; omega)]; omega
        rw [hEqX]; exact mkt_imm_not_mut hmVj (off := 4) (len := 1) (by omega) 0 (by omega)⟩)
    refine ⟨(readU32_eq_of_memEqRange (hmVj.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx =>
        hPostSlotData (6 + j) (by omega) (hS.hMktNd j hj) (by omega) (off := 0) (len := 4) hmG (by rw [hmL.2.1]; decide) hM_0 x hx).trans
        ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB (by omega) (hS.hMktNd j hj) hmG 0 (by rw [hmL.2.1]; decide)).trans hmL.2.2),
      (readPubkey_eq_of_memEqRange (hmVj.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx =>
        hPostSlotData (6 + j) (by omega) (hS.hMktNd j hj) (by omega) (off := 16) (len := 32) hmG (by rw [hmL.2.1]; decide) hM_16 x hx).trans
        ((serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB (by omega) (hS.hMktNd j hj) hmG MktOff.dex (by rw [hmL.2.1]; decide)).trans hmD),
      fun mPre' hmG' => by
        rw [hmG] at hmG'; cases hmG'
        have h1n : (UInt64.ofNat 1).toNat = 1 := rfl
        have hIn4 : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + MktOff.status) (UInt64.ofNat 1) (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + MktOff.status) :=
          ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by have := hmVj.2; omega)]; have := hmVj.2; omega⟩
        exact (hPostSlotData (6 + j) (by omega) (hS.hMktNd j hj) (by omega) (off := 4) (len := 1) hmG (by rw [hmL.2.1]; decide) hM_4 _ hIn4).trans
          (serializeTx_slot_readU8_at c metas signers ix df.percProgId hB (by omega) (hS.hMktNd j hj) hmG MktOff.status (by rw [hmL.2.1]; decide))⟩
  have hPflFroz : ∀ (jP : Nat) (hjP : jP < metas.length) (hndP : (specs[jP]'(by rw [hSL]; exact hjP)).isDup = false)
      (h13 : jP = 1 ∨ jP = 3) {pPre : ChainAcct} (hPGet : c.accts (metas[jP]'hjP).key = some pPre)
      (hLP : isLivePflAcct df.percProgId pPre) (hDP : acctPflDex pPre = k0),
      sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs jP) + 0) = MAGIC_PORTFOLIO ∧
      readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO specs jP) + PflOff.dex) = k0 := fun jP hjP hndP h13 pPre hPGet hLP hDP => by
    have hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs jP)) := by rcases h13 with rfl | rfl; exact hfTV; exact hfLV
    have hPflSz976 : PflOff.size.toNat = 976 := rfl
    have hPflDx24 : PflOff.dex.toNat = 24 := rfl
    have h4n : (UInt64.ofNat 4).toNat = 4 := rfl
    have h32n : (UInt64.ofNat 32).toNat = 32 := rfl
    have hP_0 := hDisjNotLoop jP hjP hndP PflOff.size (by unfold Chain.acctOrEmpty; rw [hPGet, hLP.2.1]; decide) (off := 0) (len := 4)
      (fun x hx => hfV.inSpan_sub (off := 0) (w := 4) (by decide) (by rwa [show UInt64.ofNat 0 = (0 : UInt64) from rfl, show UInt64.ofNat 4 = (4 : UInt64) from rfl] at hx))
      (fun x hx => ⟨fun h => by omega, fun h => by
        subst h; unfold inSpan at hx; have hO : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat 0).toNat = (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat := by rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0]
        rw [hO] at hx; have hSub : x.toNat - (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat < 4 := by omega
        have hEqX : AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat (x.toNat - (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat) = x := by
          apply UInt64.toNat_inj.mp; rw [u64_add_ofNat_toNat_noWrap (by have := hfV.2; omega)]; omega
        rw [← hEqX]; exact (pfl_imm_not_mut hfV).1 _ hSub, fun h => by
        subst h; unfold inSpan at hx; have hO : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + UInt64.ofNat 0).toNat = (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)).toNat := by rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0]
        rw [hO] at hx; have hSub : x.toNat - (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)).toNat < 4 := by omega
        have hEqX : AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + UInt64.ofNat (x.toNat - (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)).toNat) = x := by
          apply UInt64.toNat_inj.mp; rw [u64_add_ofNat_toNat_noWrap (by have := hfV.2; omega)]; omega
        rw [← hEqX]; exact (pfl_imm_not_mut hfV).1 _ hSub, fun _ _ h => by rcases h13 with rfl | rfl <;> omega⟩)
    have hP_24 := hDisjNotLoop jP hjP hndP PflOff.size (by unfold Chain.acctOrEmpty; rw [hPGet, hLP.2.1]; decide) (off := 24) (len := 32)
      (fun x hx => hfV.inSpan_sub (off := PflOff.dex) (w := 32) (by decide) hx)
      (fun x hx => ⟨fun h => by omega, fun h => by
        subst h; unfold inSpan at hx
        have hPd : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.dex).toNat = (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat + 24 := u64_add_toNat_noWrap (by have := hfV.2; omega)
        rw [show UInt64.ofNat 24 = PflOff.dex from rfl, hPd] at hx; have hSub : x.toNat - ((AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat + 24) < 32 := by omega
        have hEqX : AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.dex + UInt64.ofNat (x.toNat - ((AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat + 24)) = x := by
          apply UInt64.toNat_inj.mp; rw [u64_add_ofNat_toNat_noWrap (by rw [hPd]; have := hfV.2; omega), hPd]; omega
        rw [← hEqX]; exact (pfl_imm_not_mut hfV).2 _ hSub, fun h => by
        subst h; unfold inSpan at hx
        have hPd : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.dex).toNat = (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)).toNat + 24 := u64_add_toNat_noWrap (by have := hfV.2; omega)
        rw [show UInt64.ofNat 24 = PflOff.dex from rfl, hPd] at hx; have hSub : x.toNat - ((AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)).toNat + 24) < 32 := by omega
        have hEqX : AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.dex + UInt64.ofNat (x.toNat - ((AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)).toNat + 24)) = x := by
          apply UInt64.toNat_inj.mp; rw [u64_add_ofNat_toNat_noWrap (by rw [hPd]; have := hfV.2; omega), hPd]; omega
        rw [← hEqX]; exact (pfl_imm_not_mut hfV).2 _ hSub, fun _ _ h => by rcases h13 with rfl | rfl <;> omega⟩)
    exact ⟨(readU32_eq_of_memEqRange (hfV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx =>
        hPostSlotData jP hjP hndP (by rcases h13 with rfl | rfl <;> omega) (off := 0) (len := 4) hPGet (by rw [hLP.2.1]; decide) hP_0 x hx).trans
        ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB hjP hndP hPGet 0 (by rw [hLP.2.1]; decide)).trans hLP.2.2),
      (readPubkey_eq_of_memEqRange (hfV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx =>
        hPostSlotData jP hjP hndP (by rcases h13 with rfl | rfl <;> omega) (off := 24) (len := 32) hPGet (by rw [hLP.2.1]; decide) hP_24 x hx).trans
        ((serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hjP hndP hPGet PflOff.dex (by rw [hLP.2.1]; decide)).trans hDP)⟩
  have hNotPerc5Post : ∀ a', (commitTx c metas signers sPost).accts k5 = some a' →
      acctMagic a' ≠ MAGIC_MARKET ∧ acctMagic a' ≠ MAGIC_PORTFOLIO := fun a' ha' => by
    rw [commitTx_writable_at_slot c metas signers sPost hS.hWrt5 (j := 5) (by omega) rfl hS.hNd5] at ha'; cases ha'
    let a5 := readChainAcctFromSlot sPost k5 (accPtr ACC_MEM_LO specs 5) (c.acctOrEmpty k5).executable
    by_cases hSz4 : 4 ≤ a5.data.size
    · have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 5) (by omega) hS.hNd5
      have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hDP5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hI5.2.1; omega)
      have h5Add : ∀ b5 : Nat, b5 < 4 → (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat b5).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + b5 := fun b5 hb5 => by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hDP5]; have := hI5.2.1; omega), hDP5]
      have hSt5 : ∀ b < 4, sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat b) = sf13.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat b) := fun b hb => by
        refine hEnd.hAccOut _ (by rw [h5Add b hb]; have := hI5.1; omega) fun hL => ?_
        have hDis5 : ∀ {j0 : Nat} (hj0 : j0 < metas.length) (hne : j0 ≠ 5) (hnd0 : (specs[j0]'(by rw [hSL]; exact hj0)).isDup = false) {sz0 : UInt64},
            sz0.toNat ≤ (c.acctOrEmpty (metas[j0]'hj0).key).data.size → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs j0)) sz0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat b) := fun {j0} hj0 hne hnd0 {sz0} _ hIn => by
          have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0) (by have := (serializeTx_slot_info c metas signers ix df.percProgId hB hj0 hnd0).2.1; omega)
          exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj0 (by omega) hne hnd0 hS.hNd5 (x := _)
            (by unfold inSlotFull inSpanNat; rw [h5Add b hb]; have := hS.hMcLen; omega)
            (by dsimp only [specs] at hIn; unfold inSlotFull inSpanNat; unfold inSpan at hIn; omega)
        rcases hLoopSub _ hL with hD | hT | hL' | ⟨j, hj, hM⟩
        · exact hDis5 (by omega) (by omega) hS.hNd0 (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide) hD
        · exact hDis5 (by omega) (by omega) hS.hNd1 (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide) hT
        · exact hDis5 (by omega) (by omega) hS.hNd3 (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide) hL'
        · obtain ⟨m, hmG, hmL, _⟩ := hS.hMktPre j hj
          exact hDis5 (by omega) (by omega) (hS.hMktNd j hj) (by unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; decide) hM
      have hU32 := readU32_eq_of_mem_eq (by rw [hDP5]; have := hI5.2.1; omega) hSt5
      have hU32a : byteArrayReadU32 a5.data 0 = sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) := by
        let n5 := (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)).toNat
        have hSzEq : a5.data.size = n5 := readByteArray_size sPost _ n5
        have hB0 := byteArrayRead_readByteArray sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) n5 0 (by omega)
        have hB1 := byteArrayRead_readByteArray sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) n5 1 (by omega)
        have hB2 := byteArrayRead_readByteArray sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) n5 2 (by omega)
        have hB3 := byteArrayRead_readByteArray sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) n5 3 (by omega)
        have h1 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 1 = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat 1 := rfl
        have h2 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 2 = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat 2 := rfl
        have h3 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 3 = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat 3 := rfl
        unfold byteArrayReadU32 SvmState.readU32
        rw [show 0 + 1 = 1 from rfl, show 0 + 2 = 2 from rfl, show 0 + 3 = 3 from rfl]
        change (byteArrayRead (readByteArray sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) n5) 0).toUInt32 |||
            (byteArrayRead (readByteArray sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) n5) 1).toUInt32 <<< 8 |||
            (byteArrayRead (readByteArray sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) n5) 2).toUInt32 <<< 16 |||
            (byteArrayRead (readByteArray sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) n5) 3).toUInt32 <<< 24 = _
        rw [hB0, hB1, hB2, hB3, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0, ← h1, ← h2, ← h3]
      have hMag5 : acctMagic a5 = MAGIC_MRET := by
        have hMag := hS.hSf13McMag; rw [u64_add_0] at hMag; unfold acctMagic; rw [hU32a, hU32, hMag]
      exact ⟨fun h => absurd (hMag5.symm.trans h) (by decide), fun h => absurd (hMag5.symm.trans h) (by decide)⟩
    · have hB3 : byteArrayRead a5.data 3 = 0 := by unfold byteArrayRead; simp [show ¬ 3 < a5.data.size by omega]
      have hLt : (acctMagic a5).toNat < 2 ^ 24 := by
        unfold acctMagic byteArrayReadU32; rw [hB3]; exact u32_magic_lt_2p24
      exact ⟨fun h => by have := congrArg UInt32.toNat h; rw [this] at hLt; revert hLt; decide,
             fun h => by have := congrArg UInt32.toNat h; rw [this] at hLt; revert hLt; decide⟩
  have hDirtyMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), (specs[i]'(by rw [hSL]; exact hi)).isDup = false →
        Op23MinDirty metas kCnt hLen (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO specs i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx hND => by
    have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hNot5 : ¬ ((accPtr ACC_MEM_LO specs 5).toNat + 40 ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty k5).data.size + 10240) :=
      fun h5 => hND 5 (by omega) hS.hNd5 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by dsimp only [specs, k5] at h5 ⊢; unfold inSlotFull inSpanNat; omega)
    have hNotL : ¬ Op23MinLoopFoot dData fT fL (fun j => accPtr ACC_MEM_LO specs (6 + j)) kCnt x := fun hL => by
      have hInFull : ∀ {j0 : Nat} (hj0 : j0 < metas.length) (hnd0 : (specs[j0]'(by rw [hSL]; exact hj0)).isDup = false) {sz0 : UInt64},
          sz0.toNat ≤ (c.acctOrEmpty (metas[j0]'hj0).key).data.size → inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs j0)) sz0 x →
          inSlotFull (accPtr ACC_MEM_LO specs j0) (c.acctOrEmpty (metas[j0]'hj0).key).data.size x := fun {j0} hj0 hnd0 {sz0} hfit hIn =>
        slot_inSlotFull_of_span (progId := df.percProgId) hB hj0 hnd0 (off := 0) (w := sz0) (by rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add]; exact hfit) (by rwa [u64_add_0])
      rcases hLoopSub x hL with hD | hT | hL' | ⟨j, hj, hM⟩
      · exact hND 0 (by omega) hS.hNd0 (Or.inl rfl) (hInFull (by omega) hS.hNd0 (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide) hD)
      · exact hND 1 (by omega) hS.hNd1 (Or.inr (Or.inl rfl)) (hInFull (by omega) hS.hNd1 (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide) hT)
      · exact hND 3 (by omega) hS.hNd3 (Or.inr (Or.inr (Or.inl rfl))) (hInFull (by omega) hS.hNd3 (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide) hL')
      · obtain ⟨m, hmG, hmL, _⟩ := hS.hMktPre j hj
        exact hND (6 + j) (by omega) (hS.hMktNd j hj) (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨j, hj⟩, rfl⟩)))) (hInFull (by omega) (hS.hMktNd j hj) (by unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; decide) hM)
    exact ((hEnd.hAccOut x hx hNotL).trans (hS.hSf13CpiAcc x hx hNot5)).trans (congrFun (serializeTxWithCpi_mem ..) x)
  by_cases hk0df : k0 = df.dexKey
  · have hCleanPair := dirty_mem_clean_pair_noMag hB (Op23MinDirty metas kCnt hLen) hDirtyMem
    have hNe13 : k1 ≠ k3 := txAccSpecs_nonDup_key_ne c metas signers (by omega) (by omega) (by decide) hS.hNd1 hS.hNd3
    refine commitTx_svmMultiMkt_dexLifecycleInv hB hInv hGlob' hSideAny hCoh' (jD := 0) (hjD := by omega) hS.hNd0 hS.hWrt0 hk0df
      (by dsimp only [k0] at hk0df; rw [← hk0df]; exact hS.hDGet) hS.hLiveD
      mkts hNdMF
      (fun mk jM hMem => by
        simp only [mkts, op23Mkts, List.mem_map, Prod.mk.injEq] at hMem
        rcases hMem with ⟨j, _, rfl, rfl⟩
        obtain ⟨mPre, hmG, hmL, hmD⟩ := hS.hMktPre j.val j.isLt
        exact ⟨by have := j.isLt; omega, by omega, hS.hMktNd j.val j.isLt, hS.hMktWrt j.val j.isLt, rfl, mPre, hmG, hmL, hmD.trans hk0df⟩)
      [(k1, 1), (k3, 3)] (by simp [hNe13])
      (fun pk jP hMem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
        have hNotM : ∀ x, (x = 1 ∨ x = 3) → x ∉ mkts.map Prod.snd := fun x hx hIn => by
          obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hIn
          simp only [mkts, op23Mkts, List.mem_map] at hm
          rcases hm with ⟨j, _, rfl⟩; dsimp only at hx; rcases hx with h1 | h3 <;> omega
        rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by omega, by omega, hNotM 1 (Or.inl rfl), hS.hNd1, hS.hWrt1, rfl, p1Pre, hS.hP1Get, hS.hLiveP1, hS.hDexP1.trans hk0df⟩
        · exact ⟨by omega, by omega, hNotM 3 (Or.inr rfl), hS.hNd3, hS.hWrt3, rfl, p3Pre, hS.hP3Get, hS.hLiveP3, hS.hDexP3.trans hk0df⟩)
      ⟨hSf13Agree (by omega) hS.hNd0 (by omega) (by unfold Chain.acctOrEmpty; rw [hS.hDGet, hS.hLiveD.2.1]; decide),
       fun mk jM hMem x hx => by
         simp only [mkts, op23Mkts, List.mem_map, Prod.mk.injEq] at hMem
         rcases hMem with ⟨j, _, rfl, rfl⟩
         obtain ⟨mPre, hmG, hmL, _⟩ := hS.hMktPre j.val j.isLt
         exact hSf13Agree (by have := j.isLt; omega) (hS.hMktNd j.val j.isLt) (by omega) (by unfold Chain.acctOrEmpty; rw [hmG, hmL.2.1]; decide) x hx,
       fun pk jP hMem x hx => by
         simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
         rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
         · exact hSf13Agree (by omega) hS.hNd1 (by omega) (by unfold Chain.acctOrEmpty; rw [hS.hP1Get, hS.hLiveP1.2.1]; decide) x hx
         · exact hSf13Agree (by omega) hS.hNd3 (by omega) (by unfold Chain.acctOrEmpty; rw [hS.hP3Get, hS.hLiveP3.2.1]; decide) x hx⟩
      (fun j hj hj0MP x hx => by
        rcases hj0MP with rfl | hM | hP
        · exact hMetaEq 0 hj hS.hNd0 (by omega) x hx
        · obtain ⟨⟨_, _⟩, hm, rfl⟩ := List.mem_map.mp hM
          simp only [mkts, op23Mkts, List.mem_map, Prod.mk.injEq] at hm
          rcases hm with ⟨j', _, rfl, rfl⟩; exact hMetaEq (6 + j'.val) hj (hS.hMktNd j'.val j'.isLt) (by omega) x hx
        · obtain ⟨⟨_, _⟩, hp, rfl⟩ := List.mem_map.mp hP
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
          rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hMetaEq 1 hj hS.hNd1 (by omega) x hx
          · exact hMetaEq 3 hj hS.hNd3 (by omega) x hx)
      (hEnd.hStep hk0df) hDFroz
      (fun mk jM hMem => by
        simp only [mkts, op23Mkts, List.mem_map, Prod.mk.injEq] at hMem
        rcases hMem with ⟨j, _, rfl, rfl⟩
        have hF := hMktFrozAndSt j.val j.isLt; exact ⟨hF.1, hF.2.1.trans hk0df⟩)
      (fun pk jP hMem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hF := hPflFroz 1 (by omega) hS.hNd1 (Or.inl rfl) hS.hP1Get hS.hLiveP1 hS.hDexP1; exact ⟨hF.1, hF.2.trans hk0df⟩
        · have hF := hPflFroz 3 (by omega) hS.hNd3 (Or.inr rfl) hS.hP3Get hS.hLiveP3 hS.hDexP3; exact ⟨hF.1, hF.2.trans hk0df⟩)
      (fun mk jM mPost hMem hM' => by
        simp only [mkts, op23Mkts, List.mem_map, Prod.mk.injEq] at hMem
        rcases hMem with ⟨j, _, rfl, rfl⟩
        obtain ⟨mPre, hmG, hmL, hmD⟩ := hS.hMktPre j.val j.isLt
        obtain ⟨mPost', hPostM, _, _, _, hmByte, _, _, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
          sPost (metas[6 + j.val]'(by have := j.isLt; omega)).key mPre hB hmG (6 + j.val) (by have := j.isLt; omega) rfl (hS.hMktNd j.val j.isLt) (hS.hMktWrt j.val j.isLt)
          (fun x hx => hMetaEq (6 + j.val) (by have := j.isLt; omega) (hS.hMktNd j.val j.isLt) (by omega) x (Or.inl hx))
          (fun x hx => hMetaEq (6 + j.val) (by have := j.isLt; omega) (hS.hMktNd j.val j.isLt) (by omega) x (Or.inr hx))
        rw [hPostM] at hM'; cases hM'
        have hS4 : (byteArrayRead mPost.data MktOff.status.toNat : UInt8) = sPost.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + MktOff.status) :=
          hmByte MktOff.status.toNat (by rw [hmL.2.1]; decide)
        change acctMktStatus mPost = _ ∨ _ ∨ _
        unfold acctMktStatus at *; rw [hS4, (hMktFrozAndSt j.val j.isLt).2.2 mPre hmG]
        exact hInv.2.2.2.2.2.1 _ mPre hmG hmL (hmD.trans hk0df))
      (fun k a hkd hkm hkp => by
        by_cases hk5 : k = k5
        · subst hk5
          exact ⟨fun hA hO => False.elim (hS.hOwn5Ne (by unfold Chain.acctOrEmpty; rw [hA]; exact hO)),
                 fun hA' _ hMag => False.elim (hMag.elim (hNotPerc5Post a hA').1 (hNotPerc5Post a hA').2)⟩
        · exact hCleanPair k a (by
            rintro (rfl | rfl | rfl | rfl | ⟨j, rfl⟩)
            · exact hkd hk0df
            · exact hkp (by simp [k1])
            · exact hkp (by simp [k3])
            · exact hk5 rfl
            · exact hkm (by simp [mkts, op23Mkts])))
  · obtain ⟨dPost, hdPost, hdPOwn, hdPSz, _, _, _, hdPU32, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
      sPost k0 dPre hB hS.hDGet 0 (by omega) rfl hS.hNd0 hS.hWrt0
      (fun x hx => hMetaEq 0 (by omega) hS.hNd0 (by omega) x (Or.inl hx)) (fun x hx => hMetaEq 0 (by omega) hS.hNd0 (by omega) x (Or.inr hx))
    obtain ⟨p1Post, hp1Post, hp1POwn, hp1PSz, _, _, _, hp1PU32, _, hp1PPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
      sPost k1 p1Pre hB hS.hP1Get 1 (by omega) rfl hS.hNd1 hS.hWrt1
      (fun x hx => hMetaEq 1 (by omega) hS.hNd1 (by omega) x (Or.inl hx)) (fun x hx => hMetaEq 1 (by omega) hS.hNd1 (by omega) x (Or.inr hx))
    obtain ⟨p3Post, hp3Post, hp3POwn, hp3PSz, _, _, _, hp3PU32, _, hp3PPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
      sPost k3 p3Pre hB hS.hP3Get 3 (by omega) rfl hS.hNd3 hS.hWrt3
      (fun x hx => hMetaEq 3 (by omega) hS.hNd3 (by omega) x (Or.inl hx)) (fun x hx => hMetaEq 3 (by omega) hS.hNd3 (by omega) x (Or.inr hx))
    have hLDPost : isLiveDexAcct df.percProgId dPost := ⟨hdPOwn.trans hS.hLiveD.1, hdPSz.trans hS.hLiveD.2.1,
      by unfold acctMagic; rw [hdPU32 0 (by rw [hS.hLiveD.2.1]; decide)]; exact hDFroz.1⟩
    have hP1F := hPflFroz 1 (by omega) hS.hNd1 (Or.inl rfl) hS.hP1Get hS.hLiveP1 hS.hDexP1
    have hP3F := hPflFroz 3 (by omega) hS.hNd3 (Or.inr rfl) hS.hP3Get hS.hLiveP3 hS.hDexP3
    have hLP1Post : isLivePflAcct df.percProgId p1Post := ⟨hp1POwn.trans hS.hLiveP1.1, hp1PSz.trans hS.hLiveP1.2.1,
      by unfold acctMagic; rw [hp1PU32 0 (by rw [hS.hLiveP1.2.1]; decide)]; exact hP1F.1⟩
    have hLP3Post : isLivePflAcct df.percProgId p3Post := ⟨hp3POwn.trans hS.hLiveP3.1, hp3PSz.trans hS.hLiveP3.2.1,
      by unfold acctMagic; rw [hp3PU32 0 (by rw [hS.hLiveP3.2.1]; decide)]; exact hP3F.1⟩
    have hP1DxP : acctPflDex p1Post = k0 := by unfold acctPflDex; rw [hp1PPk PflOff.dex.toNat (by rw [hS.hLiveP1.2.1]; decide)]; exact hP1F.2
    have hP3DxP : acctPflDex p3Post = k0 := by unfold acctPflDex; rw [hp3PPk PflOff.dex.toNat (by rw [hS.hLiveP3.2.1]; decide)]; exact hP3F.2
    obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1
    have hNe1D : k1 ≠ df.dexKey := fun e => by rw [← e, hS.hP1Get] at hD0; cases hD0; exact isLivePflAcct_not_dex hS.hLiveP1 hLD0
    have hNe3D : k3 ≠ df.dexKey := fun e => by rw [← e, hS.hP3Get] at hD0; cases hD0; exact isLivePflAcct_not_dex hS.hLiveP3 hLD0
    have hNe5D : k5 ≠ df.dexKey := fun e => hS.hOwn5Ne (by dsimp only [k5] at e; unfold Chain.acctOrEmpty; rw [e, hD0]; exact hLD0.1)
    have hMPostFacts : ∀ (j : Fin kCnt) (mPre : ChainAcct),
        c.accts (metas[6 + j.val]'(by have := j.isLt; omega)).key = some mPre →
        ∃ mPost, (commitTx c metas signers sPost).accts (metas[6 + j.val]'(by have := j.isLt; omega)).key = some mPost ∧
          isLiveMktAcct df.percProgId mPost ∧ acctMktDex mPost = k0 ∧
          (metas[6 + j.val]'(by have := j.isLt; omega)).key ≠ df.dexKey := fun j mPre hmG' => by
      obtain ⟨mPre0, hmG, hmL, _⟩ := hS.hMktPre j.val j.isLt
      rw [hmG] at hmG'; cases hmG'
      obtain ⟨mPost, hmPost, hmPOwn, hmPSz, _, _, _, hmPU32, _, hmPPk⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
        sPost (metas[6 + j.val]'(by have := j.isLt; omega)).key mPre hB hmG (6 + j.val) (by have := j.isLt; omega) rfl (hS.hMktNd j.val j.isLt) (hS.hMktWrt j.val j.isLt)
        (fun x hx => hMetaEq (6 + j.val) (by have := j.isLt; omega) (hS.hMktNd j.val j.isLt) (by omega) x (Or.inl hx))
        (fun x hx => hMetaEq (6 + j.val) (by have := j.isLt; omega) (hS.hMktNd j.val j.isLt) (by omega) x (Or.inr hx))
      have hMF := hMktFrozAndSt j.val j.isLt
      have hLM : isLiveMktAcct df.percProgId mPost := ⟨hmPOwn.trans hmL.1, hmPSz.trans hmL.2.1,
        by unfold acctMagic; rw [hmPU32 0 (by rw [hmL.2.1]; decide)]; exact hMF.1⟩
      have hMDx : acctMktDex mPost = k0 := by unfold acctMktDex; rw [hmPPk MktOff.dex.toNat (by rw [hmL.2.1]; decide)]; exact hMF.2.1
      have hNeJD : (metas[6 + j.val]'(by have := j.isLt; omega)).key ≠ df.dexKey := fun e => by
        rw [← e, hmG] at hD0; cases hD0; exact isLiveMktAcct_not_dex hmL hLD0
      exact ⟨mPost, hmPost, hLM, hMDx, hNeJD⟩
    refine dexLifecycleInv_of_nonDf_dirty hB hInv hGlob' (Op23MinDirty metas kCnt hLen) (fun _ => False) (fun x hx hD _ => hDirtyMem x hx hD) ?_ ?_ ?_
    · intro k a hMod hA
      rcases hMod with rfl | rfl | rfl | rfl | ⟨j, rfl⟩
      · rw [hS.hDGet] at hA; cases hA; exact ⟨fun h => isLiveDexAcct_not_mkt hS.hLiveD h.1, fun h => isLiveDexAcct_not_pfl hS.hLiveD h.1, isLiveDexAcct_not_closed hS.hLiveD, hk0df⟩
      · rw [hS.hP1Get] at hA; cases hA; exact ⟨fun h => isLivePflAcct_not_mkt hS.hLiveP1 h.1, fun h => hk0df (hS.hDexP1.symm.trans h.2), isLivePflAcct_not_closed hS.hLiveP1, hNe1D⟩
      · rw [hS.hP3Get] at hA; cases hA; exact ⟨fun h => isLivePflAcct_not_mkt hS.hLiveP3 h.1, fun h => hk0df (hS.hDexP3.symm.trans h.2), isLivePflAcct_not_closed hS.hLiveP3, hNe3D⟩
      · exact ⟨fun h => hS.hOwn5Ne (by unfold Chain.acctOrEmpty; rw [hA]; exact h.1.1), fun h => hS.hOwn5Ne (by unfold Chain.acctOrEmpty; rw [hA]; exact h.1.1),
          fun h => hS.hOwn5Ne (by unfold Chain.acctOrEmpty; rw [hA]; exact h.1), hNe5D⟩
      · obtain ⟨mPre, hmG, hmL, hmD⟩ := hS.hMktPre j.val j.isLt
        obtain ⟨_, _, _, _, hNeJD⟩ := hMPostFacts j mPre hmG
        rw [hmG] at hA; cases hA
        exact ⟨fun h => hk0df (hmD.symm.trans h.2), fun h => isLiveMktAcct_not_pfl hmL h.1, isLiveMktAcct_not_closed hmL, hNeJD⟩
    · intro k a hMod hA hOwn _
      rcases hMod with rfl | rfl | rfl | rfl | ⟨j, rfl⟩
      · rw [hS.hDGet] at hA; cases hA; exact ⟨dPost, hdPost, hLDPost.1, by rw [hLDPost.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_mkt hLDPost (isLiveDexMktBool_eq_true_iff.mp h).1,
          fun _ => Bool.eq_false_iff.mpr fun h => isLiveDexAcct_not_pfl hLDPost (isLiveDexPflBool_eq_true_iff.mp h).1⟩
      · rw [hS.hP1Get] at hA; cases hA; exact ⟨p1Post, hp1Post, hLP1Post.1, by rw [hLP1Post.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => isLivePflAcct_not_mkt hLP1Post (isLiveDexMktBool_eq_true_iff.mp h).1,
          fun _ => Bool.eq_false_iff.mpr fun h => hk0df (hP1DxP.symm.trans (isLiveDexPflBool_eq_true_iff.mp h).2)⟩
      · rw [hS.hP3Get] at hA; cases hA; exact ⟨p3Post, hp3Post, hLP3Post.1, by rw [hLP3Post.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => isLivePflAcct_not_mkt hLP3Post (isLiveDexMktBool_eq_true_iff.mp h).1,
          fun _ => Bool.eq_false_iff.mpr fun h => hk0df (hP3DxP.symm.trans (isLiveDexPflBool_eq_true_iff.mp h).2)⟩
      · exact False.elim (hS.hOwn5Ne (by unfold Chain.acctOrEmpty; rw [hA]; exact hOwn))
      · obtain ⟨mPre, hmG, _, _⟩ := hS.hMktPre j.val j.isLt
        obtain ⟨mPost, hmPost, hLM, hMDx, _⟩ := hMPostFacts j mPre hmG
        rw [hmG] at hA; cases hA
        exact ⟨mPost, hmPost, hLM.1, by rw [hLM.2.2]; decide,
          fun _ => Bool.eq_false_iff.mpr fun h => hk0df (hMDx.symm.trans (isLiveDexMktBool_eq_true_iff.mp h).2),
          fun _ => Bool.eq_false_iff.mpr fun h => isLiveMktAcct_not_pfl hLM (isLiveDexPflBool_eq_true_iff.mp h).1⟩
    · intro k a' hMod hA'
      rcases hMod with rfl | rfl | rfl | rfl | ⟨j, rfl⟩
      · rw [hdPost] at hA'; cases hA'; exact ⟨fun h => isLiveDexAcct_not_mkt hLDPost h.1, fun h => isLiveDexAcct_not_pfl hLDPost h.1, hk0df⟩
      · rw [hp1Post] at hA'; cases hA'; exact ⟨fun h => isLivePflAcct_not_mkt hLP1Post h.1, fun h => hk0df (hP1DxP.symm.trans h.2), hNe1D⟩
      · rw [hp3Post] at hA'; cases hA'; exact ⟨fun h => isLivePflAcct_not_mkt hLP3Post h.1, fun h => hk0df (hP3DxP.symm.trans h.2), hNe3D⟩
      · exact ⟨fun h => (hNotPerc5Post a' hA').1 h.1.2.2, fun h => (hNotPerc5Post a' hA').2 h.1.2.2, hNe5D⟩
      · obtain ⟨mPre, hmG, _, _⟩ := hS.hMktPre j.val j.isLt
        obtain ⟨mPost, hmPost, hLM, hMDx, hNeJD⟩ := hMPostFacts j mPre hmG
        rw [hmPost] at hA'; cases hA'; exact ⟨fun h => hk0df (hMDx.symm.trans h.2), fun h => isLiveMktAcct_not_pfl hLM h.1, hNeJD⟩

/-! ### SECTION 3: WHOLE-PROGRAM 21-OPCODE DISPATCH & `PercolatorAgaveTrace` PRESERVATION -/

private theorem defaultCpi_of_ne_op23' {hCpi : VerifyCpiHandler} {ix : ByteArray}
    (hOpMode : hCpi = defaultCpiHandler ∨ (1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher))
    (hNe : byteArrayRead ix 0 ≠ IxOp.tradeWithMatcher) : hCpi = defaultCpiHandler :=
  hOpMode.elim id fun ⟨_, hEq⟩ => absurd hEq hNe

private theorem acctMagic_zero_of_allZero' {a : ChainAcct}
    (hZ : ∀ i, i < a.data.size → byteArrayRead a.data i = 0) : acctMagic a = 0 := by
  have hByte : ∀ j : Nat, byteArrayRead a.data j = 0 := fun j => by
    by_cases hj : j < a.data.size; exact hZ j hj; unfold byteArrayRead; simp [hj]
  unfold acctMagic byteArrayReadU32; rw [hByte 0, hByte 1, hByte 2, hByte 3]; decide

/-- **Whole-Program 21-Opcode + Dead-Op Dispatch Preservation (`dispatch_preserves_dexLifecycleInv`)**:
    For ANY transaction targeting compiled `Percolator.Program.dispatch` under `AgaveTxBounds` and
    W2 `CpiPolicyAgave`, `ChainDexLifecycleInv` is preserved (growing `pflKeys` cleanly on `Op 5`). -/
theorem dispatch_preserves_dexLifecycleInv
    {df : DeploymentFacts} {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {pflKeys : List Pubkey}
    (hNoVault : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave df.percProgId hCpi)
    (hOpMode : hCpi = defaultCpiHandler ∨ (1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher))
    (hInv : ChainDexLifecycleInv df pflKeys c) :
    let c' := executeChainTxnWithCpi c df.percProgId Program.dispatch metas signers ix hCpi
    ∃ pflKeys', (∀ k ∈ pflKeys, k ∈ pflKeys') ∧ ChainDexLifecycleInv df pflKeys' c' := by
  dsimp only [executeChainTxnWithCpi]
  cases hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) with
  | err _ _ => exact ⟨pflKeys, fun _ h => h, hInv⟩
  | ok u sPost =>
    cases u
    have hGlob' : ChainGlobalInv df (commitTx c metas signers sPost) := by
      have ⟨w⟩ := HandlerFrames.dispatch_chainStepSummary df tcb c metas signers ix hCpi hNoVault hB hPol hOpMode
      simpa [executeChainTxnWithCpi, hDisp] using w.preserves_globalInv hInv.1
    have hSideCoh : ∃ ks, ChainAllMktsSideRawSumInv df (commitTx c metas signers sPost) ks ∧
        ChainAllPflLegCoherent df (commitTx c metas signers sPost) := by
      have ⟨ks, hSC⟩ := Op23LegCoherent.dispatch_preserves_sideRawSumInv_and_legCoherent hB hPol hOpMode (dexLifecycleInv_to_sideCohState hInv)
      simp only [executeChainTxnWithCpi, hDisp] at hSC
      exact ⟨ks, hSC.1, hSC.2.1⟩
    obtain ⟨ks, hSideKs, hCoh'⟩ := hSideCoh
    have hSideAny : ∃ ks, ChainAllMktsSideRawSumInv df (commitTx c metas signers sPost) ks := ⟨ks, hSideKs⟩
    have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
    unfold Program.dispatch at hDisp
    rcases (bind_ok_iff ..).mp hDisp with ⟨⟨n, acc0, ixSl, progId⟩, _, hParse, hRest⟩
    rw [hv.parseIxOnly_valid] at hParse; cases hParse
    rcases (bind_ok_iff ..).mp hRest with ⟨u1, _, hReq, hRest⟩; cases u1
    unfold SolanaM.require at hReq
    split at hReq
    · rename_i hLenGe1
      simp only [SolanaM.pure] at hReq; cases hReq
      have hIxPos : 1 ≤ ix.size := by
        have hSzLt : ix.size < 2 ^ 64 := by have := hB.2.2; omega
        have h1 := of_decide_eq_true hLenGe1
        simpa [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' hSzLt] using h1
      rcases (bind_ok_iff ..).mp hRest with ⟨op, s2, hLoadOp, hBranch⟩
      have hOpEq : op = byteArrayRead ix 0 ∧ s2 = serializeTxWithCpi c metas signers ix df.percProgId hCpi := by
        unfold loadU8 at hLoadOp; cases hLoadOp
        have hb := serializeTx_ix_byte c metas signers ix df.percProgId hB.2.2 (i := 0) hIxPos
        refine ⟨?_, rfl⟩
        change (serializeTxWithCpi c metas signers ix df.percProgId hCpi).mem _ = _
        rw [u64_add_0, serializeTxWithCpi_mem]; simpa [u64_add_0] using hb
      rcases hOpEq with ⟨rfl, rfl⟩
      by_cases h0 : byteArrayRead ix 0 == IxOp.initDex
      · rw [ite_eq_left h0] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h0]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, op0_dispatch_pres hB hInv hGlob' hBranch⟩
      rw [ite_eq_right h0] at hBranch
      by_cases h2 : byteArrayRead ix 0 == IxOp.createMarket
      · rw [ite_eq_left h2] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h2]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, (op2_dispatch_pres hB hInv hGlob' hBranch).1⟩
      rw [ite_eq_right h2] at hBranch
      by_cases h4 : byteArrayRead ix 0 == IxOp.updateOracle
      · rw [ite_eq_left h4] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h4]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, op4_dispatch_pres hB hInv hGlob' hBranch⟩
      rw [ite_eq_right h4] at hBranch
      by_cases h5 : byteArrayRead ix 0 == IxOp.initPortfolio
      · rw [ite_eq_left h5] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h5]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact op5_dispatch_pres hB hInv hGlob' hBranch
      rw [ite_eq_right h5] at hBranch
      by_cases h6 : byteArrayRead ix 0 == IxOp.depositCollateral
      · rw [ite_eq_left h6] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h6]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, op6_dispatch_pres hB hInv hGlob' hBranch⟩
      rw [ite_eq_right h6] at hBranch
      by_cases h7 : byteArrayRead ix 0 == IxOp.withdrawCollateral
      · rw [ite_eq_left h7] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h7]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, op7_dispatch_pres hB hInv hGlob' hBranch⟩
      rw [ite_eq_right h7] at hBranch
      by_cases h8 : byteArrayRead ix 0 == IxOp.depositInsurance
      · rw [ite_eq_left h8] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h8]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, op8_dispatch_pres hB hInv hGlob' hBranch⟩
      rw [ite_eq_right h8] at hBranch
      by_cases h9 : byteArrayRead ix 0 == IxOp.withdrawInsurance
      · rw [ite_eq_left h9] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h9]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, op9_dispatch_pres hB hInv hGlob' hBranch⟩
      rw [ite_eq_right h9] at hBranch
      by_cases h10 : byteArrayRead ix 0 == IxOp.refreshLeg
      · rw [ite_eq_left h10] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h10]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, op10_dispatch_pres hB hInv hGlob' hSideAny hCoh' hBranch⟩
      rw [ite_eq_right h10] at hBranch
      by_cases h11 : byteArrayRead ix 0 == IxOp.trade
      · rw [ite_eq_left h11] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h11]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, op11_dispatch_pres hB hInv hGlob' hSideAny hCoh' hBranch⟩
      rw [ite_eq_right h11] at hBranch
      by_cases h12 : byteArrayRead ix 0 == IxOp.liquidate
      · rw [ite_eq_left h12] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h12]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, op12_dispatch_pres hB hInv hGlob' hSideAny hCoh' hBranch⟩
      rw [ite_eq_right h12] at hBranch
      by_cases h13 : byteArrayRead ix 0 == IxOp.clearDeadLeg
      · rw [ite_eq_left h13] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h13]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, op13_dispatch_pres hB hInv hGlob' hSideAny hCoh' hBranch⟩
      rw [ite_eq_right h13] at hBranch
      by_cases h14 : byteArrayRead ix 0 == IxOp.startWindDown
      · rw [ite_eq_left h14] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h14]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, (op14_dispatch_pres hB hInv hGlob' hBranch).1⟩
      rw [ite_eq_right h14] at hBranch
      by_cases h16 : byteArrayRead ix 0 == IxOp.resolveMarket
      · rw [ite_eq_left h16] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h16]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, op16_dispatch_pres hB hInv hGlob' hBranch⟩
      rw [ite_eq_right h16] at hBranch
      by_cases h17 : byteArrayRead ix 0 == IxOp.claimResolved
      · rw [ite_eq_left h17] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h17]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, op17_dispatch_pres hB hInv hGlob' hSideAny hCoh' hBranch⟩
      rw [ite_eq_right h17] at hBranch
      by_cases h19 : byteArrayRead ix 0 == IxOp.closeAccount
      · rw [ite_eq_left h19] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h19]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, op19_dispatch_pres hB hInv hGlob' hBranch⟩
      rw [ite_eq_right h19] at hBranch
      by_cases h21 : byteArrayRead ix 0 == IxOp.claimReward
      · rw [ite_eq_left h21] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h21]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, op18_dispatch_pres hB hInv hGlob' hBranch⟩
      rw [ite_eq_right h21] at hBranch
      by_cases h22 : byteArrayRead ix 0 == IxOp.setPortfolioMatcher
      · rw [ite_eq_left h22] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h22]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, op22_dispatch_pres hB hInv hGlob' hBranch⟩
      rw [ite_eq_right h22] at hBranch
      by_cases h23 : byteArrayRead ix 0 == IxOp.tradeWithMatcher
      · rw [ite_eq_left h23] at hBranch
        exact ⟨pflKeys, fun _ h => h, op23_dispatch_pres hPol hB hInv hGlob' hSideAny hCoh' hBranch⟩
      rw [ite_eq_right h23] at hBranch
      by_cases h24 : byteArrayRead ix 0 == IxOp.depositBuffer
      · rw [ite_eq_left h24] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h24]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, op24_dispatch_pres hB hInv hGlob' hBranch⟩
      rw [ite_eq_right h24] at hBranch
      by_cases h25 : byteArrayRead ix 0 == IxOp.withdrawBuffer
      · rw [ite_eq_left h25] at hBranch
        have hDef := defaultCpi_of_ne_op23' hOpMode (by rw [beq_iff_eq.mp h25]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact ⟨pflKeys, fun _ h => h, op25_dispatch_pres hB hInv hGlob' hBranch⟩
      rw [ite_eq_right h25] at hBranch
      unfold SolanaM.fail at hBranch; cases hBranch
    · simp only [SolanaM.fail] at hReq; cases hReq

/-- **Single-Step `PercolatorAgaveStep` Preservation (`agaveStep_preserves_dexLifecycleInv`)**:
    Preserves `ChainDexLifecycleInv` across ALL 5 Agave constructors (`tick`, `externalTx`,
    `targetTx`, `inboundCpi`, `matcherTx`). -/
theorem agaveStep_preserves_dexLifecycleInv
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c1 c2 : Chain} {signers : List Pubkey} {pflKeys : List Pubkey}
    (hStep : PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c1 c2 signers)
    (hInv : ChainDexLifecycleInv df pflKeys c1) :
    ∃ pflKeys', (∀ k ∈ pflKeys, k ∈ pflKeys') ∧ ChainDexLifecycleInv df pflKeys' c2 := by
  have hGlob' : ChainGlobalInv df c2 := by
    obtain ⟨w⟩ := PercolatorAgaveStep.stepSummary (HandlerFrames.dispatch_chainStepSummary df tcb) hAvoid hStep
    exact w.preserves_globalInv hInv.1
  cases hStep with
  | tick _ hAccts =>
    refine ⟨pflKeys, fun _ h => h, dexLifecycleInv_of_df_data_eq hInv hGlob'
      (fun k a h _ => ⟨a, by rw [hAccts]; exact h, rfl, rfl⟩)
      (fun k a h hO hM => ⟨a, by rw [hAccts]; exact h, hO, hM, fun hf => hf, fun hf => hf⟩)
      (fun k a' h _ => ⟨a', by rw [hAccts] at h; exact h, rfl, rfl⟩)⟩
  | externalTx extProgId hNe hExt =>
    obtain ⟨d0, hD0, hLD0, _⟩ := hInv.2.2.2.1
    have hKeep : ∀ k a, c1.accts k = some a → a.owner = df.percProgId →
        ∃ a', c2.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := fun k a h1 hOwn1 => by
      obtain ⟨lam', _, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hOwn1
      exact ⟨{ a with lamports := lam' }, hPost, rfl, rfl⟩
    have hBack : ∀ k a', c2.accts k = some a' → a'.owner = df.percProgId → acctMagic a' ≠ 0 →
        ∃ a, c1.accts k = some a ∧ a.owner = a'.owner ∧ a.data = a'.data := fun k a' h2 hOwn2 hMagNz => by
      cases h1 : c1.accts k with
      | none => exact absurd (acctMagic_zero_of_allZero' (hExt.assignZeroInit df.percProgId k a' hNe.symm (Or.inl h1) h2 hOwn2)) hMagNz
      | some a1 =>
        by_cases hOwn1 : a1.owner = df.percProgId
        · obtain ⟨_, _, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hOwn1
          rw [hPost] at h2; cases h2; exact ⟨a1, rfl, rfl, rfl⟩
        · exact absurd (acctMagic_zero_of_allZero' (hExt.assignZeroInit df.percProgId k a' hNe.symm (Or.inr ⟨a1, h1, hOwn1⟩) h2 hOwn2)) hMagNz
    refine ⟨pflKeys, fun _ h => h, dexLifecycleInv_of_df_data_eq hInv hGlob' ?_ ?_ ?_⟩
    · intro k a hA hC
      refine hKeep k a hA ?_
      rcases hC with ⟨hM, _⟩ | ⟨hP, _⟩ | hCl | rfl
      · exact hM.1
      · exact hP.1
      · exact hCl.1
      · rw [hA] at hD0; cases hD0; exact hLD0.1
    · intro k a hA hO hM
      obtain ⟨a', hA', hO', hDt'⟩ := hKeep k a hA hO
      have he := acct_eq_data_fields (progId := df.percProgId) hO' hDt'
      exact ⟨a', hA', hO'.trans hO, he.magic.symm ▸ hM,
        fun hf => Bool.eq_false_iff.mpr fun ht => Bool.eq_false_iff.mp hf
          (let hp := isLiveDexMktBool_eq_true_iff.mp ht; isLiveDexMktBool_eq_true_iff.mpr ⟨he.liveMkt.mp hp.1, he.mktDex ▸ hp.2⟩),
        fun hf => Bool.eq_false_iff.mpr fun ht => Bool.eq_false_iff.mp hf
          (let hp := isLiveDexPflBool_eq_true_iff.mp ht; isLiveDexPflBool_eq_true_iff.mpr ⟨he.livePfl.mp hp.1, he.pflDex ▸ hp.2⟩)⟩
    · intro k a' hA' hC'
      rcases hC' with ⟨hM', _⟩ | ⟨hP', _⟩ | rfl
      · exact hBack k a' hA' hM'.1 (by rw [hM'.2.2]; decide)
      · exact hBack k a' hA' hP'.1 (by rw [hP'.2.2]; decide)
      · obtain ⟨a', hA'', hO'', hD''⟩ := hKeep df.dexKey d0 hD0 hLD0.1
        rw [hA''] at hA'; cases hA'; exact ⟨d0, hD0, hO''.symm, hD''.symm⟩
  | targetTx metas signers ix hB hSign =>
    exact dispatch_preserves_dexLifecycleInv tcb (fun hMem => (hSign df.vaultPdaKey hMem).2 tcb.vaultPdaIsOffCurve)
      hB (defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId) (Or.inl rfl) hInv
  | inboundCpi metas signers ix hB hSign =>
    exact dispatch_preserves_dexLifecycleInv tcb (vaultPda_not_in_extendedSigners hAvoid hSign)
      hB (defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId) (Or.inl rfl) hInv
  | matcherTx metas signers ix hCpi hPol hOp23 hB hSign =>
    exact dispatch_preserves_dexLifecycleInv tcb (vaultPda_not_in_extendedSigners hAvoid hSign)
      hB hPol (Or.inr hOp23) hInv

/-- **Whole-Trace `PercolatorAgaveTrace` Preservation (`agaveTrace_preserves_dexLifecycleInv`)**:
    Inductively preserves `ChainDexLifecycleInv` across ANY `PercolatorAgaveTrace`. -/
theorem agaveTrace_preserves_dexLifecycleInv
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {pflKeys0 : List Pubkey}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainDexLifecycleInv df pflKeys0 c0) :
    ∃ pflKeysN, (∀ k ∈ pflKeys0, k ∈ pflKeysN) ∧ ChainDexLifecycleInv df pflKeysN cN := by
  induction hTr with
  | refl => exact ⟨pflKeys0, fun _ h => h, hInv0⟩
  | step _ hStep ih =>
    rcases ih with ⟨pflKeys1, hSub1, hInv1⟩
    rcases agaveStep_preserves_dexLifecycleInv hAvoid hStep hInv1 with ⟨pflKeys2, hSub2, hInv2⟩
    exact ⟨pflKeys2, fun k hk => hSub2 k (hSub1 k hk), hInv2⟩

/-! ### SECTION 4: GENESIS REACHABILITY & WIND-DOWN READY BRIDGE HEADLINES (#28) -/

/-- **Genesis Establishment via `Op 0 InitDex` (`op0_initDex_establishes_dexLifecycleInv`)**:
    Starting from any clean pre-dex chain `cPre` with no live markets or portfolios of `df`,
    executing compiled `Program.dispatch` (`Op 0`) establishes `ChainDexLifecycleInv df [] cPost`. -/
theorem op0_initDex_establishes_dexLifecycleInv
    {df : DeploymentFacts} {cPre : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hVt : df.vaultTokKey = df.vaultPdaKey)
    (hCleanPre : ∀ k a, cPre.accts k = some a → ¬ isLiveMktAcct df.percProgId a)
    (hCleanPflPre : ∀ k a, cPre.accts k = some a → isLivePflAcct df.percProgId a → PflTotalLockedMmExact a)
    (hNoP : ∀ k p, cPre.accts k = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → False)
    (hB : AgaveTxBounds cPre metas signers ix)
    (hOp0 : 12 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.initDex)
    (hMetasLen : 6 ≤ metas.length)
    (hKey0 : (metas[0]'(by omega)).key = df.dexKey)
    (hKey2 : (metas[2]'(by omega)).key = df.quoteMintKey)
    (hKey3 : (metas[3]'(by omega)).key = df.vaultPdaKey)
    (hRun : Program.dispatch ACC_MEM_LO (serializeTx cPre metas signers ix df.percProgId) = .ok () sPost) :
    ChainDexLifecycleInv df [] (executeChainTxnWithCpi cPre df.percProgId Program.dispatch metas signers ix defaultCpiHandler) := by
  have hv := serializeTx_valid_input_of_bounds cPre metas signers ix df.percProgId hB
  let sPre := serializeTx cPre metas signers ix df.percProgId
  let specs := txAccSpecs cPre metas signers
  have hExecEq : executeChainTxnWithCpi cPre df.percProgId Program.dispatch metas signers ix defaultCpiHandler =
      commitTx cPre metas signers sPost := by
    unfold executeChainTxnWithCpi; dsimp only; rw [serializeTxWithCpi_default, hRun]
  have hCall : Program.handleInitDex ACC_MEM_LO sPre = .ok () sPost := by
    unfold Program.dispatch at hRun
    rw [bind_ok_iff] at hRun; rcases hRun with ⟨⟨n, acc0, ixSl, pid⟩, s1, hP, hRest⟩
    rw [hv.parseIxOnly_valid] at hP; cases hP
    rw [bind_ok_iff] at hRest; rcases hRest with ⟨⟨⟩, s1', hReq, hRest⟩
    rcases (require_ok_iff _ _ () _ _).mp hReq with ⟨_, rfl⟩
    rw [bind_ok_iff] at hRest; rcases hRest with ⟨op, s2, hLd, hBr⟩
    rw [loadU8_ok_iff] at hLd; rcases hLd with ⟨rfl, rfl⟩
    have hByte : sPre.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 0) = IxOp.initDex := by
      rw [u64_add_0]; unfold SvmState.readU8
      simpa [u64_add_0, hOp0.2] using serializeTx_ix_byte cPre metas signers ix df.percProgId hB.2.2 (i := 0) (by omega)
    rw [hByte] at hBr; simpa using hBr
  obtain ⟨hGlob', ⟨dPost, hdGet', hLD', _, _, _, hd5B', hdNxt', _⟩, _⟩ :=
    Promises.initDex_establishes_chainGlobalInv df cPre metas signers ix sPost hVt hCleanPre hCleanPflPre hB hOp0 hMetasLen hKey0 hKey2 hKey3 hRun
  have hSideCoh := Op23LegCoherent.op0_initDex_establishes_sideRawSumInv_and_legCoherent (df := df)
    (fun k m hM hLM _ => hCleanPre k m hM hLM) hNoP hB hCall
  have hNoLivePPost : ∀ pk p, (commitTx cPre metas signers sPost).accts pk = some p →
      isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → False := fun pk p hP hLP hDP =>
    List.not_mem_nil (hSideCoh.1.2.1 pk p hP hLP hDP)
  have hNoLiveMPost : ∀ mk m, (commitTx cPre metas signers sPost).accts mk = some m → ¬ isLiveMktAcct df.percProgId m := by
    have hCall' := hCall
    unfold Program.handleInitDex at hCall'
    rcases (bind_ok_iff ..).mp hCall' with ⟨⟨dex, admin, mint, vaultPda, tokProg, sysProg, ixSl, progId⟩, _, hP, hCall'⟩
    obtain ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5⟩ := hv.parseStrict6_ok hP
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length ∧ 4 < metas.length ∧ 5 < metas.length :=
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have ⟨_, hCall'⟩ := bind_require_ok hCall'
    rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall' with ⟨_, _, hCall'⟩
    rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall' with ⟨_, hW3, hCall'⟩
    rcases bind_pureM_ok (PureM.isSigner _) hCall' with ⟨_, _, hCall'⟩; have ⟨_, hCall'⟩ := bind_require_ok hCall'
    rcases bind_pureM_ok (pureM_prog_checkFreshAccount _ _ _) hCall' with ⟨_, hChk0, hCall'⟩
    rcases bind_pureM_ok (pureM_prog_checkTokenProg _) hCall' with ⟨_, hChkTok, hCall'⟩
    rcases bind_pureM_ok (pureM_prog_checkSysProg _) hCall' with ⟨_, hChkSys, hCall'⟩
    obtain ⟨hWrt0, dPre, hdPre, _, hdSz, _⟩ := slot_checked_fresh4 hB h0 hnd0 (by decide) hChk0
    have hWrt3 := metaIsWritable_of_slot_writable cPre metas signers ix df.percProgId hB h3 hnd3 ((prog_requireWritable_ok_iff ..).mp hW3).1
    have hCall' := bind_loadU8_ok hCall'; have hCall' := bind_loadU8_ok hCall'; have hCall' := bind_loadU8_ok hCall'; have hCall' := bind_loadU64_ok hCall'
    have ⟨_, hCall'⟩ := bind_require_ok hCall'
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall' with ⟨_, _, hCall'⟩
    rcases bind_pureM_ok (PureM.dataLen _) hCall' with ⟨_, _, hCall'⟩; have ⟨_, hCall'⟩ := bind_require_ok hCall'
    have hCall' := bind_loadU8_ok hCall'; have ⟨_, hCall'⟩ := bind_require_ok hCall'
    have hCall' := bind_loadU8_ok hCall'; have ⟨_, hCall'⟩ := bind_require_ok hCall'
    have hTokEq := ((prog_checkTokenProg_ok_iff ..).mp hChkTok).1
    have hSysEq := ((prog_checkSysProg_ok_iff ..).mp hChkSys).1
    have hFacts : (∀ a2, (commitTx cPre metas signers sPost).accts (metas[0]'h0).key = some a2 → a2.data.size = 136) ∧
        (∀ a2, (commitTx cPre metas signers sPost).accts (metas[3]'h3).key = some a2 → a2.data.size = 165) ∧
        ((∀ k a, ¬ (k = (metas[0]'h0).key ∨ k = (metas[3]'h3).key) → cPre.accts k = some a →
          ∃ a', (commitTx cPre metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
         (∀ k a', ¬ (k = (metas[0]'h0).key ∨ k = (metas[3]'h3).key) → cPre.accts k = none →
          (commitTx cPre metas signers sPost).accts k = some a' → a'.data.size = 0)) := by
      rcases ite_sol_cases hCall' with hFrz | hNoFrz
      · have hFrz := bind_loadU32_ok hFrz
        have hf := op0_post_freeze_facts (df := df) hB h0 h1 h2 h3 h4 h5 hnd0 hnd1 hnd2 hnd3 hnd4 hnd5 hdPre hdSz hWrt0 hWrt3 hTokEq hSysEq _ _ _ _ (bind_require_ok hFrz).2
        exact ⟨hf.1, hf.2.1, hf.2.2.2⟩
      · have hf := op0_post_freeze_facts (df := df) hB h0 h1 h2 h3 h4 h5 hnd0 hnd1 hnd2 hnd3 hnd4 hnd5 hdPre hdSz hWrt0 hWrt3 hTokEq hSysEq _ _ _ _ hNoFrz
        exact ⟨hf.1, hf.2.1, hf.2.2.2⟩
    intro mk m hM hLM
    by_cases hDk : mk = (metas[0]'h0).key ∨ mk = (metas[3]'h3).key
    · rcases hDk with rfl | rfl
      · exact absurd hLM.2.1 (by rw [hFacts.1 m hM]; decide)
      · exact absurd hLM.2.1 (by rw [hFacts.2.1 m hM]; decide)
    · cases hPre : cPre.accts mk with
      | none => exact absurd hLM.2.1 (by rw [hFacts.2.2.2 mk m hDk hPre hM]; decide)
      | some a =>
        obtain ⟨a', hA', hO', hD'⟩ := hFacts.2.2.1 mk a hDk hPre
        rw [hA'] at hM; cases hM
        exact hCleanPre mk a hPre ⟨hO' ▸ hLM.1, hD' ▸ hLM.2.1, by unfold acctMagic; rw [← hD']; exact hLM.2.2⟩
  rw [hExecEq] at hGlob' hdGet' ⊢
  refine ⟨hGlob', hSideCoh.1, hSideCoh.2.1,
    ⟨dPost, hdGet', hLD', by rw [hdNxt']; decide,
      fun mk m hM hLM _ => False.elim (hNoLiveMPost mk m hM hLM),
      fun mk1 _ m1 _ hM1 hLM1 _ => False.elim (hNoLiveMPost mk1 m1 hM1 hLM1)⟩,
    fun pk p hP hLP hDP => False.elim (hNoLivePPost pk p hP hLP hDP),
    fun mk m hM hLM _ => False.elim (hNoLiveMPost mk m hM hLM),
    [], dPost, hdGet', hLD', List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h),
    fun mk m hM hLM _ => False.elim (hNoLiveMPost mk m hM hLM),
    fun _ h => False.elim (List.not_mem_nil h), ?_, ?_, ?_, ?_, ?_,
    fun mk m hM hLM _ => False.elim (hNoLiveMPost mk m hM hLM)⟩
  all_goals
    simp only [sumListMap]
    exact Nat.zero_le _

/-- **`Op 2 CreateMarket` Establishment (`op2_createMarket_establishes_lifecycleInv`)**:
    Starting from `ChainDexLifecycleInv df pflKeys cPre`, executing compiled `Program.dispatch` (`Op 2`)
    with `(metas[0]'h0).key = df.dexKey` establishes `ChainMarketLifecycleInv df (metas[1]'h1).key pflKeys cPost`
    with `acctMktStatus mPost = STATUS_ACTIVE`. -/
theorem op2_createMarket_establishes_lifecycleInv
    {df : DeploymentFacts} {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {pflKeys : List Pubkey} {cPre : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hInv : ChainDexLifecycleInv df pflKeys cPre)
    (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds cPre metas signers ix)
    (hOp2 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.createMarket)
    (hMetasLen : 4 ≤ metas.length)
    (hKey0 : (metas[0]'(by omega)).key = df.dexKey)
    (hRun : Program.dispatch ACC_MEM_LO (serializeTx cPre metas signers ix df.percProgId) = .ok () sPost) :
    let mktKey := (metas[1]'(by omega)).key
    let cPost := executeChainTxnWithCpi cPre df.percProgId Program.dispatch metas signers ix defaultCpiHandler
    ChainMarketLifecycleInv df mktKey pflKeys cPost ∧
    ∃ mPost, cPost.accts mktKey = some mPost ∧ isLiveMktAcct df.percProgId mPost ∧
      acctMktDex mPost = df.dexKey ∧ acctMktStatus mPost = STATUS_ACTIVE := by
  have hv := serializeTx_valid_input_of_bounds cPre metas signers ix df.percProgId hB
  let sPre := serializeTx cPre metas signers ix df.percProgId
  let specs := txAccSpecs cPre metas signers
  have hExecEq : executeChainTxnWithCpi cPre df.percProgId Program.dispatch metas signers ix defaultCpiHandler =
      commitTx cPre metas signers sPost := by
    unfold executeChainTxnWithCpi; dsimp only; rw [serializeTxWithCpi_default, hRun]
  have hCall : Program.handleCreateMarket ACC_MEM_LO sPre = .ok () sPost := by
    unfold Program.dispatch at hRun
    rw [bind_ok_iff] at hRun; rcases hRun with ⟨⟨n, acc0, ixSl, pid⟩, s1, hP, hRest⟩
    rw [hv.parseIxOnly_valid] at hP; cases hP
    rw [bind_ok_iff] at hRest; rcases hRest with ⟨⟨⟩, s1', hReq, hRest⟩
    rcases (require_ok_iff _ _ () _ _).mp hReq with ⟨_, rfl⟩
    rw [bind_ok_iff] at hRest; rcases hRest with ⟨op, s2, hLd, hBr⟩
    rw [loadU8_ok_iff] at hLd; rcases hLd with ⟨rfl, rfl⟩
    have hByte : sPre.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 0) = IxOp.createMarket := by
      rw [u64_add_0]; unfold SvmState.readU8
      simpa [u64_add_0, hOp2.2] using serializeTx_ix_byte cPre metas signers ix df.percProgId hB.2.2 (i := 0) (by omega)
    rw [hByte] at hBr; simp only [show (IxOp.createMarket == IxOp.initDex) = false by decide, ↓reduceIte,
      beq_self_eq_true] at hBr; exact hBr
  have hGlob' : ChainGlobalInv df (commitTx cPre metas signers sPost) := by
    obtain ⟨sum, _, _, hStay, hNoNone⟩ := HandlerFramesA.op2_createMarket_summary df tcb cPre metas signers ix sPost hVaultNotSig hB hCall
    exact ({ core := sum, noNoneToLiveMkt := hNoNone, liveMktStayOrClose := hStay } : PercolatorStepSummary df cPre _ signers).preserves_globalInv hInv.1
  obtain ⟨hInv', _, _, hMkt⟩ := op2_dispatch_pres hB hInv hGlob' hCall
  obtain ⟨mPost, hmPost, hLM, hDM, hSt⟩ := hMkt (by omega) (by omega) hKey0
  rw [hExecEq]
  exact ⟨⟨hInv', mPost, hmPost, hLM, hDM, Or.inl hSt⟩, mPost, hmPost, hLM, hDM, hSt⟩

/-- **Trace Preservation of `ChainMarketLifecycleInv` (`agaveTrace_preserves_lifecycleInv`)**:
    Across ANY `PercolatorAgaveTrace c0 → cN` starting from `ChainMarketLifecycleInv df mktKey pflKeys0 c0`,
    whenever `mktKey` remains live in `cN` with `STATUS_ACTIVE` or `STATUS_WINDDOWN`,
    `ChainMarketLifecycleInv df mktKey pflKeysN cN` holds (`acctMktDex` is discharged automatically via `liveMkt_birthFrozen_over_trace`). -/
theorem agaveTrace_preserves_lifecycleInv
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {mktKey : Pubkey} {c0 cN : Chain} {pflKeys0 : List Pubkey}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainMarketLifecycleInv df mktKey pflKeys0 c0)
    (hLiveN : ∃ mN, cN.accts mktKey = some mN ∧ isLiveMktAcct df.percProgId mN ∧
      (acctMktStatus mN = STATUS_ACTIVE ∨ acctMktStatus mN = STATUS_WINDDOWN)) :
    ∃ pflKeysN, (∀ k ∈ pflKeys0, k ∈ pflKeysN) ∧ ChainMarketLifecycleInv df mktKey pflKeysN cN := by
  obtain ⟨pflKeysN, hSub, hDexInvN⟩ := agaveTrace_preserves_dexLifecycleInv hAvoid hTr hInv0.1
  obtain ⟨m0, hm0, hLM0, hDM0, _⟩ := hInv0.2
  obtain ⟨mN, hmN, hLMN, hStN⟩ := hLiveN
  have hFrz := Promises.liveMkt_birthFrozen_over_trace (HandlerFrames.dispatch_chainStepSummary df tcb) hAvoid hTr hm0 hLM0 hmN hLMN
  have hDMN : acctMktDex mN = df.dexKey := by
    unfold acctMktDex at hDM0 ⊢
    rw [Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hFrz (MktOff.dex.toNat + j) (by unfold MktBirthFrozenOff; have : MktOff.dex.toNat = 16 := rfl; omega)]
    exact hDM0
  exact ⟨pflKeysN, hSub, hDexInvN, mN, hmN, hLMN, hDMN, hStN⟩

private theorem solanaM_bind_eq_of_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s s1 : SvmState} (h : m s = .ok a s1) : (m >>= f) s = f a s1 := by
  change SolanaM.bind m f s = _; unfold SolanaM.bind; rw [h]

private theorem op14_dispatch_eq_handle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hOp14 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) :
    Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix progId) =
    Program.handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix progId) := by
  let sPre := serializeTx c metas signers ix progId
  have hv := serializeTx_valid_input_of_bounds c metas signers ix progId hB
  unfold Program.dispatch
  rw [solanaM_bind_eq_of_ok hv.parseIxOnly_valid]; dsimp only
  have hGe : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr
    (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.2.2; omega)]; exact hOp14.1)
  have hReq : SolanaM.require (UInt64.ofNat ix.size ≥ 1) Err.invalidInstructionData sPre = .ok () sPre := by
    simp [SolanaM.require, hGe]; rfl
  have hb := serializeTx_ix_byte c metas signers ix progId hB.2.2 (i := 0) hOp14.1
  have hLd : loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) 0 sPre = .ok IxOp.startWindDown sPre := by
    unfold loadU8; change (pure (sPre.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 0)) : SolanaM UInt8) sPre = _
    rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at hb; rw [u64_add_0]
    change sPre.mem _ = _ at hb; rw [hOp14.2] at hb
    unfold SvmState.readU8; rw [hb]; rfl
  rw [solanaM_bind_eq_of_ok hReq, solanaM_bind_eq_of_ok hLd]
  simp only [show (IxOp.startWindDown == IxOp.initDex) = false by decide,
    show (IxOp.startWindDown == IxOp.createMarket) = false by decide,
    show (IxOp.startWindDown == IxOp.updateOracle) = false by decide,
    show (IxOp.startWindDown == IxOp.initPortfolio) = false by decide,
    show (IxOp.startWindDown == IxOp.depositCollateral) = false by decide,
    show (IxOp.startWindDown == IxOp.withdrawCollateral) = false by decide,
    show (IxOp.startWindDown == IxOp.depositInsurance) = false by decide,
    show (IxOp.startWindDown == IxOp.withdrawInsurance) = false by decide,
    show (IxOp.startWindDown == IxOp.refreshLeg) = false by decide,
    show (IxOp.startWindDown == IxOp.trade) = false by decide,
    show (IxOp.startWindDown == IxOp.liquidate) = false by decide,
    show (IxOp.startWindDown == IxOp.clearDeadLeg) = false by decide,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl

/-- **Constructive `Op 14 StartWindDown` Chain Step (`op14_startWindDown_chain_step`)**:
    Starting from `ChainMarketLifecycleInv df mktKey pflKeys c` on a stale `STATUS_ACTIVE` market,
    compiled `Program.dispatch` (`Op 14`) **UNCONDITIONALLY SUCCEEDS**, transitions `mktKey` to
    `STATUS_WINDDOWN`, and preserves `ChainMarketLifecycleInv df mktKey pflKeys cPost`. -/
theorem op14_startWindDown_chain_step
    {df : DeploymentFacts} {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {mktKey : Pubkey} {pflKeys : List Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hInv : ChainMarketLifecycleInv df mktKey pflKeys c)
    (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hOp14 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown)
    (hLen : 1 ≤ metas.length)
    (hNd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hKey0 : (metas[0]'(by omega)).key = mktKey)
    (hWrt0 : metaIsWritable metas mktKey = true)
    (hActive : ∀ m, c.accts mktKey = some m → acctMktStatus m = STATUS_ACTIVE)
    (hGeLast : ∀ m, c.accts mktKey = some m → c.slot ≥ acctMktLastOracleSlot m)
    (hStale : ∀ m, c.accts mktKey = some m → c.slot - acctMktLastOracleSlot m > acctMktMaxStaleness m) :
    ∃ sPost mPost,
      Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost ∧
      (commitTx c metas signers sPost).accts mktKey = some mPost ∧
      isLiveMktAcct df.percProgId mPost ∧ acctMktDex mPost = df.dexKey ∧ acctMktStatus mPost = STATUS_WINDDOWN ∧
      ChainMarketLifecycleInv df mktKey pflKeys (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  obtain ⟨mPre, hmPre, hLMPre, hDMPre, _⟩ := hInv.2
  have h0 : 0 < metas.length := by omega
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hNDm0 : sPre.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) = ABI.nonDupMarker := by
    have hS := hv.slotsValid 0 (by rw [hSL]; exact h0); unfold ValidAccSlot at hS
    simp only [hNd0, Bool.false_eq_true, ↓reduceIte] at hS; exact hS.1
  have hP1 : Input.parseStrict1 ACC_MEM_LO PErr.aliasedAccounts sPre =
      .ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0,
           { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8, len := UInt64.ofNat ix.size },
           afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) sPre := by
    unfold Input.parseStrict1
    rw [bind_ok_iff]; refine ⟨_, sPre, hv.parse1_valid (by rw [hSL]; exact h0), ?_⟩
    rw [bind_ok_iff]; exact ⟨(), sPre, (AccountView.requireNonDup_ok_iff ..).mpr ⟨hNDm0, rfl⟩, rfl⟩
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hNd0
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = mPre := by unfold Chain.acctOrEmpty; rw [hKey0, hmPre]
  have hSz0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = 464 := by rw [hOr0, hLMPre.2.1]; rfl
  have hDP0 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; exact Nat.lt_of_le_of_lt (by omega) hI0.2.1)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hMktNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat + MktOff.size.toNat < 2 ^ 64 := by
    have : MktOff.size.toNat = 464 := rfl; rw [hDP0]; have := hI0.2.1; rw [hSz0, hMax] at this; omega
  have hSep : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat := by
    have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    rw [hDP0]; have := hI0.1; omega
  have hWrtS : sPre.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accIsWritableOffset) ≠ 0 :=
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB h0 hNd0).mpr (by rw [hKey0]; exact hWrt0)
  have hOwnS : accOwner sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) = readPubkey sPre (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) := by
    unfold accOwner; rw [hI0.2.2.2.2.1, hOr0, hLMPre.1, serializeTx_progId_eq c metas signers ix df.percProgId hB]
  have hLenS : sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) = MktOff.size := by
    rw [hI0.2.2.2.2.2.2.1, hOr0, hLMPre.2.1]; rfl
  have hMagS : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) = MAGIC_MARKET := by
    rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl]
    exact (serializeTx_slot_readU32_at c metas signers ix df.percProgId hB h0 hNd0 (hKey0 ▸ hmPre) 0 (by rw [hLMPre.2.1]; decide)).trans hLMPre.2.2
  have hStS : sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.status) = STATUS_ACTIVE :=
    (serializeTx_slot_readU8_at c metas signers ix df.percProgId hB h0 hNd0 (hKey0 ▸ hmPre) MktOff.status (by rw [hLMPre.2.1]; decide)).trans (hActive mPre hmPre)
  have hLastS : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.lastOracleSlot) = acctMktLastOracleSlot mPre :=
    serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h0 hNd0 (hKey0 ▸ hmPre) MktOff.lastOracleSlot (by rw [hLMPre.2.1]; decide)
  have hMaxS : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.maxStaleness) = acctMktMaxStaleness mPre :=
    serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h0 hNd0 (hKey0 ▸ hmPre) MktOff.maxStaleness (by rw [hLMPre.2.1]; decide)
  have hSpPre : sPre.stackSp = STACK_MEM_HI := (serializeTx_resets_runtime c metas signers ix df.percProgId).1
  have hSlotPre : sPre.slot = c.slot := (serializeTx_resets_runtime c metas signers ix df.percProgId).2.2.2.1
  obtain ⟨sPost, hHdl, _⟩ := op14_startWindDown_succeeds hP1 hWrtS hOwnS hLenS hMagS hStS
    (by rw [hSpPre]; decide) (by rw [hSpPre]; exact Nat.le_refl _) (by rw [hSpPre]; decide) hSep hMktNW
    (by rw [hSlotPre, hLastS]; exact hGeLast mPre hmPre) (by rw [hSlotPre, hLastS, hMaxS]; exact hStale mPre hmPre)
  have hDisp : Program.dispatch ACC_MEM_LO sPre = .ok () sPost :=
    (op14_dispatch_eq_handle hB hOp14).trans hHdl
  have hGlob' : ChainGlobalInv df (commitTx c metas signers sPost) := by
    obtain ⟨sum, hStay, hNoNone⟩ := HandlerFramesB.op14_startWindDown_summary df tcb c metas signers ix sPost hVaultNotSig hB hHdl
    exact ({ core := sum, noNoneToLiveMkt := hNoNone, liveMktStayOrClose := hStay } : PercolatorStepSummary df c _ signers).preserves_globalInv hInv.1.1
  obtain ⟨hInv', h0', mPre', mPost, hmPre', hmPost, hLM', hDM', hSt'⟩ := op14_dispatch_pres hB hInv.1 hGlob' hHdl
  rw [hKey0, hmPre] at hmPre'; cases hmPre'; rw [hKey0] at hmPost
  exact ⟨sPost, mPost, hDisp, hmPost, hLM', hDM'.trans hDMPre, hSt', hInv', mPost, hmPost, hLM', hDM'.trans hDMPre, Or.inr hSt'⟩

private theorem op14_preserves_windDownAux
    {df : DeploymentFacts} {mktKey : Pubkey} {pflKeys : List Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hInv : ChainMarketLifecycleInv df mktKey pflKeys c) (hB : AgaveTxBounds c metas signers ix)
    (hOp14 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) (hLen : 1 ≤ metas.length)
    (hNd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hKey0 : (metas[0]'(by omega)).key = mktKey) (hWrt0 : metaIsWritable metas mktKey = true)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost)
    (hDB : ChainDataBounded c) (hNoOv : ChainMktRawMarginNoOv df mktKey c) (hSib : ChainMktSiblingTrailFresh df mktKey c) :
    let c' := commitTx c metas signers sPost
    ChainDataBounded c' ∧ ChainMktRawMarginNoOv df mktKey c' ∧ ChainMktSiblingTrailFresh df mktKey c' := by
  let sPre := serializeTx c metas signers ix df.percProgId; let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  obtain ⟨mPre, hmPre, hLMPre, hDMPre, _⟩ := hInv.2; have h0 : 0 < metas.length := by omega
  have hHdl : Program.handleStartWindDown ACC_MEM_LO sPre = .ok () sPost :=
    (op14_dispatch_eq_handle hB hOp14).symm.trans hDisp
  unfold Program.handleStartWindDown at hHdl
  rcases (bind_ok_iff ..).mp hHdl with ⟨⟨mkt, ixSl, progId⟩, _, hP, hHdl⟩
  obtain ⟨rfl, _, rfl, rfl, rfl, _⟩ := hv.parseStrict1_ok hP
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hHdl with ⟨_, _, hHdl⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hHdl with ⟨_, _, hHdl⟩
  have hHdl := bind_loadU8_ok hHdl; have ⟨_, hHdl⟩ := bind_require_ok hHdl
  rcases (bind_ok_iff ..).mp hHdl with ⟨curSlot, sClk, hClk, hHdl⟩
  have ⟨_, hClkMem, _⟩ := getClockSlot_step curSlot sPre sClk ⟨by change 41 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩ hClk
  have hHdl := bind_loadU64_ok hHdl; have hHdl := bind_loadU64_ok hHdl; have ⟨_, hHdl⟩ := bind_require_ok hHdl
  rw [storeU8_ok_iff] at hHdl; subst sPost
  let p0 := accPtr ACC_MEM_LO specs 0; let mData := AccountView.dataPtr p0
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hNd0
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hHi0 : p0.toNat + 88 + (c.acctOrEmpty mktKey).data.size + 10240 < 2 ^ 64 := hMaxP ▸ (hKey0 ▸ hI0.2.1)
  have hPD0 : mData.toNat = p0.toNat + 88 := dataPtr_toNat_of_lt (a := p0) (by dsimp only [p0, specs] at hHi0 ⊢; omega)
  have hOr0 : c.acctOrEmpty mktKey = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hOrSz : (c.acctOrEmpty mktKey).data.size = 464 := by rw [hOr0, hLMPre.2.1]; rfl
  have h4 := ptr_add (b := mData) MktOff.status 4 (by rw [hPD0]; omega)
  have h4p : (mData + MktOff.status).toNat = p0.toNat + 92 := by rw [h4, hPD0]
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → x ≠ mData + MktOff.status →
      (sClk.writeU8 (mData + MktOff.status) STATUS_WINDDOWN).mem x = sPre.mem x := fun x hx hNe => by
    have hLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    rw [mem_writeU8_ne _ _ x _ hNe, hClkMem x (by omega)]
  have hClean : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), (specs[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        (metas[i]'hi).key = mktKey → ¬ inSlotFull (accPtr ACC_MEM_LO specs i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      (sClk.writeU8 (mData + MktOff.status) STATUS_WINDDOWN).mem x = sPre.mem x := fun x hx hNo =>
    hMem x hx fun h => hNo 0 h0 hNd0 hKey0 (by unfold inSlotFull inSpanNat; rw [hKey0, h, h4p, hOrSz]; dsimp only [p0, specs] at hHi0 ⊢; omega)
  have hKeep := fun (k : Pubkey) (a : ChainAcct) (hne : k ≠ mktKey) (hA : c.accts k = some a) =>
    commitTx_unchanged_of_not_dirtyKey_some c metas signers ix df.percProgId _ (· = mktKey) hB hClean hne hA
  have hNone0 := fun (k : Pubkey) (a' : ChainAcct) (hne : k ≠ mktKey) (hN : c.accts k = none)
      (hP : (commitTx c metas signers (sClk.writeU8 (mData + MktOff.status) STATUS_WINDDOWN)).accts k = some a') =>
    (commitTx_noNoneToLive_of_not_dirtyKey c metas signers ix df.percProgId _ (· = mktKey) hB hClean hne hN hP).1
  have hHdr0 : ∀ x, inSlotOwnerDataLen p0 x → (sClk.writeU8 (mData + MktOff.status) STATUS_WINDDOWN).mem x = sPre.mem x := fun x hx => by
    dsimp only [p0, mData, specs] at hHi0 hPD0 h4 hx ⊢
    have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 40 40 (by omega)
    have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 80 80 (by omega)
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSlotOwnerDataLen inSpanNat at hx; rcases hx with h | h <;> (first | rw [h40] at h | rw [h80] at h) <;> have := hI0.1 <;> omega
    exact hMem x hLo fun h => by unfold inSlotOwnerDataLen inSpanNat at hx; rcases hx with hx | hx <;> (first | rw [h40] at hx | rw [h80] at hx) <;> (have ht := congrArg UInt64.toNat h; rw [h4, hPD0] at ht; omega)
  obtain ⟨mPost, hmPost, _, hmPSz, _, hmPByte, _, _, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId
    (sClk.writeU8 (mData + MktOff.status) STATUS_WINDDOWN) mktKey mPre hB hmPre 0 h0 hKey0 hNd0 (hKey0.symm ▸ hWrt0) (fun x hx => hHdr0 x (Or.inl hx)) (fun x hx => hHdr0 x (Or.inr hx))
  have hmU64Eq : ∀ (o : UInt64), 8 ≤ o.toNat → o.toNat + 8 ≤ 464 → byteArrayReadU64 mPost.data o.toNat = byteArrayReadU64 mPre.data o.toNat := fun o ho1 ho2 =>
    Spec.byteArrayReadU64_eq_of_bytes fun j hj => by
      have hMktSz464 : MktOff.size.toNat = 464 := rfl
      have hi0 : o.toNat + j < mPre.data.size := by rw [hLMPre.2.1]; omega
      have hPD0' : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 := hPD0
      have h4' : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.status).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 92 := h4p
      have hxi := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (k := o.toNat + j)
        (by rw [hPD0']; dsimp only [p0, specs] at hHi0; rw [hOrSz] at hHi0; omega)
      have hxLo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + UInt64.ofNat (o.toNat + j)).toNat := by
        rw [hxi, hPD0']; have := hI0.1; omega
      have hxNe : mData + UInt64.ofNat (o.toNat + j) ≠ mData + MktOff.status := fun h => by
        have ht := congrArg UInt64.toNat h; dsimp only [mData, p0, specs] at ht; rw [hxi, h4'] at ht; omega
      rw [hmPByte _ hi0]; dsimp only [mData, p0, specs] at hxNe ⊢
      rw [hMem _ hxLo hxNe]
      dsimp only [sPre]; rw [← hKey0] at hOr0; rw [← hOr0]; exact hI0.2.2.2.2.2.2.2.2.2 _ (by rw [hOr0]; exact hi0)
  have hPflSame : ∀ pKey p, (commitTx c metas signers _).accts pKey = some p → isLivePflAcct df.percProgId p → c.accts pKey = some p := fun pKey p hP hLP => by
    have hNe : pKey ≠ mktKey := fun hEq => by subst hEq; rw [hmPost] at hP; cases hP; exact absurd (hmPSz.trans hLMPre.2.1) (by rw [hLP.2.1]; decide)
    cases hOld : c.accts pKey with
    | none => exact absurd (hNone0 pKey p hNe hOld hP) (by rw [hLP.2.1]; decide)
    | some a => rw [hKeep pKey a hNe hOld] at hP; cases hP; rfl
  have hOpenSame : ∀ pKey slotIdx, legOpenBool df (commitTx c metas signers _) mktKey pKey slotIdx = true → legOpenBool df c mktKey pKey slotIdx = true := fun pKey slotIdx hOp => by
    obtain ⟨p, hP, hLP, hDP, hAct, hMkt, hSide, hRaw⟩ := legOpenBool_eq_true_iff.mp hOp
    exact legOpenBool_eq_true_iff.mpr ⟨p, hPflSame pKey p hP hLP, hLP, hDP, hAct, hMkt, hSide, hRaw⟩
  have hMaxLen : MAX_PERMITTED_DATA_LENGTH = 10 * 1024 * 1024 := rfl
  refine ⟨fun k a hA => ?_, fun m pKey p slotIdx hM hP hLP hDP hSlot hOpen => ?_, fun pKey p slotIdx hP hLP hDP hSlot hOpen j hj hne hAJ hSJ => ?_⟩
  · by_cases hk : k = mktKey
    · subst hk; rw [hmPost] at hA; cases hA; rw [hmPSz, hLMPre.2.1, hMaxLen]; decide
    · cases hOld : c.accts k with
      | none => rw [hNone0 k a hk hOld hA, hMaxLen]; decide
      | some a0 => rw [hKeep k a0 hk hOld] at hA; cases hA; exact hDB k a hOld
  · rw [hmPost] at hM; cases hM
    have hOv := hNoOv mPre pKey p slotIdx hmPre (hPflSame pKey p hP hLP) hLP hDP hSlot (hOpenSame pKey slotIdx hOpen)
    have hMP : acctMktMarkPrice mPost = acctMktMarkPrice mPre := hmU64Eq MktOff.markPrice (by decide) (by decide)
    have hMm : acctMktMmBps mPost = acctMktMmBps mPre := hmU64Eq MktOff.mmBps (by decide) (by decide)
    have hIm : acctMktImBps mPost = acctMktImBps mPre := hmU64Eq MktOff.imBps (by decide) (by decide)
    have hMn : acctMktMinMm mPost = acctMktMinMm mPre := hmU64Eq MktOff.minMm (by decide) (by decide)
    simpa only [hMP, hMm, hIm, hMn] using hOv
  · have hP0 := hPflSame pKey p hP hLP
    obtain ⟨mB, hmB, hFr⟩ := hSib pKey p slotIdx hP0 hLP hDP hSlot (hOpenSame pKey slotIdx hOpen) j hj hne hAJ hSJ
    have hPS := hInv.1.2.2.2.2.1 pKey p hP0 hLP hDP
    obtain ⟨p', hP', _, _, hAct, hLegMkt, _, _⟩ := legOpenBool_eq_true_iff.mp (hOpenSame pKey slotIdx hOpen)
    rw [hP0] at hP'; cases hP'
    have hMidS := (hPS.2.2 slotIdx hSlot hAct).2.2.2.2 mktKey mPre hmPre hLMPre hDMPre hLegMkt
    have hNeMk : acctLegMarket p j ≠ mktKey := fun hEq => hne ((hPS.2.2 j hj hAJ).2.1 slotIdx hSlot hAct
      (((hPS.2.2 j hj hAJ).2.2.2.2 mktKey mPre hmPre hLMPre hDMPre hEq).trans hMidS.symm).symm).symm
    have hFr' : CrossMarginWindDown.ChainLegTrailFresh (commitTx c metas signers (sClk.writeU8 (mData + MktOff.status) STATUS_WINDDOWN)) df.percProgId p mB j := by
      have hSl : (commitTx c metas signers (sClk.writeU8 (mData + MktOff.status) STATUS_WINDDOWN)).slot = c.slot := rfl
      unfold CrossMarginWindDown.ChainLegTrailFresh at hFr ⊢
      rcases hFr with ⟨hLrs, ⟨hZ, hF⟩ | hBk⟩
      · exact ⟨hSl ▸ hLrs, Or.inl ⟨hZ, { hF with postOracOk := by rw [hSl]; exact hF.postOracOk }⟩⟩
      · exact ⟨hSl ▸ hLrs, Or.inr hBk⟩
    exact ⟨mB, hKeep _ mB hNeMk hmB, hFr'⟩

/-- **Wind-Down Entry Readiness Bridge (`lifecycleInv_winddown_entry_gives_crossMarginWindDownReady`)**:
    Upon entering `STATUS_WINDDOWN` (via EITHER `Op 14 StartWindDown` OR buffer-depletion transition
    along any `PercolatorAgaveTrace`), `ChainMarketLifecycleInv` directly establishes
    `CrossMarginWindDownReadyInv df mktKey pflKeys cW`. -/
theorem lifecycleInv_winddown_entry_gives_crossMarginWindDownReady
    {df : DeploymentFacts} {mktKey : Pubkey} {pflKeys : List Pubkey} {cW : Chain}
    (hDB : ChainDataBounded cW) (hInv : ChainMarketLifecycleInv df mktKey pflKeys cW)
    (hWD : ∀ m, cW.accts mktKey = some m → acctMktStatus m = STATUS_WINDDOWN)
    (hNoOv : ChainMktRawMarginNoOv df mktKey cW) (hSib : ChainMktSiblingTrailFresh df mktKey cW) :
    CrossMarginWindDownReadyInv df mktKey pflKeys cW :=
  lifecycleInv_to_crossMarginWindDownReady hDB hInv hWD hNoOv hSib

/-- **End-to-End Genesis → Trace → `Op 14` → `CrossMarginWindDownReadyInv` Reachability**:
    Starting from `Op 0 InitDex` + `Op 2 CreateMarket` followed by ANY `PercolatorAgaveTrace`
    leaving `mktKey` active and stale, compiled `Op 14 StartWindDown` succeeds and establishes
    `CrossMarginWindDownReadyInv df mktKey pflKeysN cW`. -/
theorem crossMarginWindDownReadyInv_reachable_from_genesis
    {df : DeploymentFacts} {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cPre2 cN : Chain}
    {m0 : List TxAccMeta} {s0 : List Pubkey} {ix0 : ByteArray} {sp0 : SvmState}
    (hVt : df.vaultTokKey = df.vaultPdaKey)
    (hClean0 : ∀ k a, c0.accts k = some a → ¬ isLiveMktAcct df.percProgId a)
    (hCleanPfl0 : ∀ k a, c0.accts k = some a → isLivePflAcct df.percProgId a → PflTotalLockedMmExact a)
    (hNoP0 : ∀ k p, c0.accts k = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → False)
    (hB0 : AgaveTxBounds c0 m0 s0 ix0) (hOp0 : 12 ≤ ix0.size ∧ byteArrayRead ix0 0 = IxOp.initDex)
    (hLen0 : 6 ≤ m0.length)
    (hK0_0 : (m0[0]'(by omega)).key = df.dexKey) (hK0_2 : (m0[2]'(by omega)).key = df.quoteMintKey)
    (hK0_3 : (m0[3]'(by omega)).key = df.vaultPdaKey)
    (hRun0 : Program.dispatch ACC_MEM_LO (serializeTx c0 m0 s0 ix0 df.percProgId) = .ok () sp0)
    (hTr0 : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas
      (executeChainTxnWithCpi c0 df.percProgId Program.dispatch m0 s0 ix0 defaultCpiHandler) cPre2)
    {m2 : List TxAccMeta} {s2 : List Pubkey} {ix2 : ByteArray} {sp2 : SvmState}
    (hVaultNotSig2 : df.vaultPdaKey ∉ s2) (hB2 : AgaveTxBounds cPre2 m2 s2 ix2)
    (hOp2 : 1 ≤ ix2.size ∧ byteArrayRead ix2 0 = IxOp.createMarket) (hLen2 : 4 ≤ m2.length)
    (hK2_0 : (m2[0]'(by omega)).key = df.dexKey)
    (hRun2 : Program.dispatch ACC_MEM_LO (serializeTx cPre2 m2 s2 ix2 df.percProgId) = .ok () sp2)
    (hTrN : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas
      (executeChainTxnWithCpi cPre2 df.percProgId Program.dispatch m2 s2 ix2 defaultCpiHandler) cN)
    {mN : ChainAcct}
    (hLiveN : cN.accts (m2[1]'(by omega)).key = some mN ∧ isLiveMktAcct df.percProgId mN ∧ acctMktStatus mN = STATUS_ACTIVE)
    {m14 : List TxAccMeta} {s14 : List Pubkey} {ix14 : ByteArray}
    (hVaultNotSig14 : df.vaultPdaKey ∉ s14) (hB14 : AgaveTxBounds cN m14 s14 ix14)
    (hOp14 : 1 ≤ ix14.size ∧ byteArrayRead ix14 0 = IxOp.startWindDown) (hLen14 : 1 ≤ m14.length)
    (hNd14 : ((txAccSpecs cN m14 s14)[0]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hK14 : (m14[0]'(by omega)).key = (m2[1]'(by omega)).key) (hWrt14 : metaIsWritable m14 (m2[1]'(by omega)).key = true)
    (hGeLast : cN.slot ≥ acctMktLastOracleSlot mN) (hStale : cN.slot - acctMktLastOracleSlot mN > acctMktMaxStaleness mN)
    (hDB : ChainDataBounded cN)
    (hNoOv : ChainMktRawMarginNoOv df (m2[1]'(by omega)).key cN)
    (hSib : ChainMktSiblingTrailFresh df (m2[1]'(by omega)).key cN) :
    ∃ sp14 pflKeysN,
      Program.dispatch ACC_MEM_LO (serializeTx cN m14 s14 ix14 df.percProgId) = .ok () sp14 ∧
      CrossMarginWindDownReadyInv df (m2[1]'(by omega)).key pflKeysN (commitTx cN m14 s14 sp14) := by
  have hDex0 := op0_initDex_establishes_dexLifecycleInv hVt hClean0 hCleanPfl0 hNoP0 hB0 hOp0 hLen0 hK0_0 hK0_2 hK0_3 hRun0
  obtain ⟨pflKeys2, _, hDex2⟩ := agaveTrace_preserves_dexLifecycleInv hAvoid hTr0 hDex0
  have hMkt2 := (op2_createMarket_establishes_lifecycleInv tcb hDex2 hVaultNotSig2 hB2 hOp2 hLen2 hK2_0 hRun2).1
  obtain ⟨pflKeysN, _, hInvN⟩ := agaveTrace_preserves_lifecycleInv hAvoid hTrN hMkt2 ⟨mN, hLiveN.1, hLiveN.2.1, Or.inl hLiveN.2.2⟩
  obtain ⟨sp14, mPost, hDisp, hmPost, _, _, hSt, hInvW⟩ := op14_startWindDown_chain_step tcb hInvN hVaultNotSig14 hB14 hOp14 hLen14
    hNd14 hK14 hWrt14 (fun m hm => by rw [hLiveN.1] at hm; cases hm; exact hLiveN.2.2)
    (fun m hm => by rw [hLiveN.1] at hm; cases hm; exact hGeLast) (fun m hm => by rw [hLiveN.1] at hm; cases hm; exact hStale)
  have ⟨hDB', hNoOv', hSib'⟩ := op14_preserves_windDownAux hInvN hB14 hOp14 hLen14 hNd14 hK14 hWrt14 hDisp hDB hNoOv hSib
  refine ⟨sp14, pflKeysN, hDisp, lifecycleInv_winddown_entry_gives_crossMarginWindDownReady
    hDB' hInvW (fun m hm => by rw [hmPost] at hm; cases hm; exact hSt) hNoOv' hSib'⟩

end Percolator.Verify.WindDownReachabilityFinal
