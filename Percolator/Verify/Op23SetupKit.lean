/-
  Percolator.Verify.Op23SetupKit — Shared Op 23 (`Program.handleTradeWithMatcher`)
  prefix parsing, account validation, offer-prep loop, & post-CPI stack setup.
  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import Percolator.Verify.SvmProofKit

namespace Percolator.Verify.Op23SetupKit

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.SvmProofKit

private theorem step_readU64_eq {base o : Ptr} (hnw : (base + o).toNat + 8 ≤ 2 ^ 64) {stA stB : SvmState}
    (hEq : ∀ x : UInt64, (base + o).toNat ≤ x.toNat → x.toNat < (base + o).toNat + 8 → stA.mem x = stB.mem x) :
    stA.readU64 (base + o) = stB.readU64 (base + o) :=
  readU64_eq_of_memEqRange hnw fun x hx => hEq x hx.1 (by have := hx.2; have : (8 : UInt64).toNat = 8 := rfl; omega)

theorem prepMatcherOffersLoop_spec
    {sOrig : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput sOrig ACC_MEM_LO specs ixLen)
    (dex : AccountView) (progId ixPtr mktArr reqBuf ctxBuf k curSlot : Ptr)
    (hK : k.toNat ≤ 8) (hLen : 6 + k.toNat ≤ specs.length)
    (hMktArrLo : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hReqBufLo : reqBuf.toNat + 416 ≤ STACK_MEM_HI.toNat)
    (hCtxLo : ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hDisjCM : ctxBuf.toNat + 56 ≤ mktArr.toNat ∨ mktArr.toNat + 64 ≤ ctxBuf.toNat)
    (hDisjCR : ctxBuf.toNat + 56 ≤ reqBuf.toNat ∨ reqBuf.toNat + 416 ≤ ctxBuf.toNat)
    (hDisjMR : mktArr.toNat + 64 ≤ reqBuf.toNat ∨ reqBuf.toNat + 416 ≤ mktArr.toNat)
    (i : UInt64) (hi : i.toNat ≤ k.toNat) (ret : Ptr) (s s' : SvmState)
    (hAccEq : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = sOrig.mem x)
    (hCtx0 : s.readU64 (ctxBuf + 0) = AccountView.keyPtr dex)
    (hCtx8 : s.readU64 (ctxBuf + 8) = progId)
    (hCtx16 : s.readU64 (ctxBuf + 16) = ixPtr)
    (hCtx24 : s.readU64 (ctxBuf + 24) = mktArr)
    (hCtx32 : s.readU64 (ctxBuf + 32) = reqBuf)
    (hCtx40 : s.readU64 (ctxBuf + 40) = k)
    (hCtx48 : s.readU64 (ctxBuf + 48) = curSlot)
    (hIxOk : ACC_MEM_LO.toNat ≤ ixPtr.toNat ∧ ixPtr.toNat + 2 + k.toNat * 18 < 2 ^ 64)
    (hProgOk : ACC_MEM_LO.toNat ≤ progId.toNat ∧ progId.toNat + 32 ≤ 2 ^ 64)
    (hDexOk : ACC_MEM_LO.toNat ≤ dex.toNat ∧ dex.toNat + 88 ≤ 2 ^ 64)
    (hPrev : ∀ j0 : Nat, j0 < i.toNat →
      let m0 := accPtr ACC_MEM_LO specs (6 + j0)
      s.readU64 (mktArr + UInt64.ofNat (j0 * 8)) = m0 ∧
      ACC_MEM_LO.toNat ≤ m0.toNat ∧ m0.toNat + 88 + MktOff.size.toNat < 2 ^ 64)
    (hok : Program.prepMatcherOffersLoop (accPtr ACC_MEM_LO specs (6 + i.toNat)) ctxBuf i s = .ok ret s') :
    ret = accPtr ACC_MEM_LO specs (6 + k.toNat) ∧
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    AccMemUnchanged s s' ∧
    (∀ x : UInt64, (x.toNat < reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ x.toNat) →
      (x.toNat < mktArr.toNat + i.toNat * 8 ∨ mktArr.toNat + 64 ≤ x.toNat) → s'.mem x = s.mem x) ∧
    (∀ x : UInt64, ctxBuf.toNat ≤ x.toNat → x.toNat < ctxBuf.toNat + 56 → s'.mem x = s.mem x) ∧
    (∀ j : Nat, i.toNat ≤ j → (hj : j < k.toNat) →
      let m := accPtr ACC_MEM_LO specs (6 + j)
      let hjS : 6 + j < specs.length := by omega
      (specs[6 + j]'hjS).isDup = false ∧
      (specs[6 + j]'hjS).isWritable ≠ 0 ∧
      accOwner sOrig m = readPubkey sOrig progId ∧
      sOrig.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
      sOrig.readU32 (AccountView.dataPtr m + 0) = MAGIC_MARKET ∧
      readPubkey sOrig (AccountView.dataPtr m + MktOff.dex) = accKey sOrig dex ∧
      s'.readU64 (mktArr + UInt64.ofNat (j * 8)) = m ∧
      (let mode := sOrig.readU8 (ixPtr + UInt64.ofNat (2 + j * 18))
       (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧
       0 < (sOrig.readU64 (ixPtr + UInt64.ofNat (2 + j * 18) + 2)).toNat) ∧
      (∀ j0 : Nat, j0 < j →
        sOrig.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j0)) + MktOff.marketId) ≠
        sOrig.readU64 (AccountView.dataPtr m + MktOff.marketId))) := by
  have hHiLt := STACK_MEM_HI.toNat_lt
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  unfold Program.prepMatcherOffersLoop at hok
  by_cases hLt8 : i < MAX_LEGS
  · simp only [hLt8, ↓reduceDIte] at hok
    have hok := bind_loadU64_ok hok; rw [hCtx40] at hok
    by_cases hLtK : i < k
    · simp only [hLtK, ↓reduceIte] at hok
      have hiLtK : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hLtK
      have hiS : 6 + i.toNat < specs.length := by omega
      let m := accPtr ACC_MEM_LO specs (6 + i.toNat)
      have hok := bind_loadU64_ok hok; rw [hCtx0] at hok; have hok := bind_loadU64_ok hok; rw [hCtx8] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx16] at hok; have hok := bind_loadU64_ok hok; rw [hCtx24] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx32] at hok; have hok := bind_rawLoadU8_ok hok
      have ⟨hNdB, hok⟩ := bind_require_ok hok
      have hSlotLo : ACC_MEM_LO.toNat ≤ m.toNat := by rw [hv.accPtr_toNat (Nat.le_of_lt hiS)]; have := hv.aboveAccLo; omega
      have hNd : (specs[6 + i.toNat]'hiS).isDup = false :=
        nonDup_of_marker_on_validInput hv hiS (by rw [← hAccEq m hSlotLo]; exact beq_iff_eq.mp hNdB)
      have hV := hv.slotsValid (6 + i.toNat) hiS; unfold ValidAccSlot at hV; simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hV
      obtain ⟨_, _, hSlotNW⟩ := validSlot_nonDup_bounds hv hiS hNd
      change m.toNat + 88 + (specs[6 + i.toNat]'hiS).dataLen.toNat + 10240 < 2 ^ 64 at hSlotNW
      have hEqRd64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → s.readU64 p = sOrig.readU64 p :=
        fun p h1 h2 => readU64_eq_of_memEqRange h2 fun x hx => hAccEq x (by unfold inSpan at hx; omega)
      have hEqPk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey s p = readPubkey sOrig p :=
        fun p h1 h2 => readPubkey_eq_of_memEqRange h2 fun x hx => hAccEq x (by unfold inSpan at hx; omega)
      rcases bind_pureM_ok (pureM_prog_requireWritable _) hok with ⟨_, hWrtOk, hok⟩
      have hWrt : (specs[6 + i.toNat]'hiS).isWritable ≠ 0 := fun h0 => by
        have hW := ((prog_requireWritable_ok_iff _ _ _).mp hWrtOk).1
        have h2 : (m + ABI.accIsWritableOffset).toNat = m.toNat + 2 := u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)
        exact hW ((hAccEq (m + ABI.accIsWritableOffset) (by omega)).trans (hV.2.2.1.trans h0))
      rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hok with ⟨_, hCh, hok⟩
      rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp hCh with ⟨hOwnS, hLenS, hMagS, _⟩
      have hOwnPtr : (AccountView.ownerPtr m).toNat = m.toNat + 40 := ownerPtr_toNat_of_lt (by omega)
      have hDL80 : (m + ABI.accDataLenOffset).toNat = m.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hDP88 : (AccountView.dataPtr m).toNat = m.toNat + 88 := dataPtr_toNat_of_lt (by omega)
      have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hOwnEq : accOwner sOrig m = readPubkey sOrig progId := by
        unfold accOwner; rw [← hEqPk (AccountView.ownerPtr m) (by omega) (by omega)]; exact hOwnS.trans (hEqPk _ hProgOk.1 hProgOk.2)
      have hLenEq : sOrig.readU64 (m + ABI.accDataLenOffset) = MktOff.size := by rw [← hEqRd64 _ (by omega) (by omega)]; exact hLenS
      have hMagEq : sOrig.readU32 (AccountView.dataPtr m + 0) = MAGIC_MARKET := by
        rw [← readU32_eq_of_memEqRange (s1 := s) (s2 := sOrig) (by rw [u64_add_0]; omega) fun x hx =>
          hAccEq x (by unfold inSpan at hx; rw [u64_add_0] at hx; omega)]; exact hMagS
      have hSpecDL : (specs[6 + i.toNat]'hiS).dataLen = MktOff.size := by rw [← hV.2.2.2.2.2.2.2.1]; exact hLenEq
      have hMktNW : m.toNat + 88 + MktOff.size.toNat < 2 ^ 64 := by rw [← hSpecDL]; omega
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hok with ⟨_, hDexOkM, hok⟩
      have hDexEq : readPubkey sOrig (AccountView.dataPtr m + MktOff.dex) = accKey sOrig dex := by
        have hS := ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hDexOkM).1
        have hKD : (AccountView.keyPtr dex).toNat = dex.toNat + 8 := keyPtr_toNat_of_lt (by omega)
        have hMD : (AccountView.dataPtr m + MktOff.dex).toNat = m.toNat + 88 + MktOff.dex.toNat := by
          rw [u64_add_toNat_noWrap (by rw [hDP88]; have : MktOff.dex.toNat = 16 := rfl; have : MktOff.size.toNat = 464 := rfl; omega), hDP88]
        unfold accKey; rw [← hEqPk _ (by omega) (by have : MktOff.dex.toNat = 16 := rfl; have : MktOff.size.toNat = 464 := rfl; omega), ← hS, hEqPk _ (by omega) (by omega)]
      have hok := bind_loadU64_ok hok; rcases (bind_ok_iff ..).mp hok with ⟨_, sDist, hDistOk, hok⟩
      have ⟨hDistEq, hDistMid⟩ := checkDistinctMarketIdLoop_spec mktArr _ 0 i s sDist (by omega) hDistOk; subst sDist
      have hDistMidOrig : ∀ j0 : Nat, j0 < i.toNat →
          sOrig.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j0)) + MktOff.marketId) ≠
          sOrig.readU64 (AccountView.dataPtr m + MktOff.marketId) := fun j0 hj0 => by
        have ⟨hArr0, hLo0, hNW0⟩ := hPrev j0 hj0; have hNeS := hDistMid j0 (Nat.zero_le _) hj0; rw [hArr0] at hNeS
        have hMktSz : MktOff.size.toNat = 464 := rfl; have hMidOff : MktOff.marketId.toNat = 8 := rfl
        have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs (6 + j0)) (by omega)
        have hM0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j0)) + MktOff.marketId).toNat = (accPtr ACC_MEM_LO specs (6 + j0)).toNat + 88 + 8 := by
          rw [u64_add_toNat_noWrap (by rw [hDP0]; omega), hDP0, hMidOff]
        have hMi : (AccountView.dataPtr m + MktOff.marketId).toNat = m.toNat + 88 + 8 := by
          rw [u64_add_toNat_noWrap (by rw [hDP88]; omega), hDP88, hMidOff]
        rw [← hEqRd64 _ (by omega) (by omega), ← hEqRd64 _ (by omega) (by omega)]; exact hNeS
      have hi8 : (i * 8).toNat = i.toNat * 8 := by rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hMktI : (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 := by rw [u64_add_toNat_noWrap (by rw [hi8]; omega), hi8]
      obtain ⟨s1, hok, sp1, cp1, id1, rMktI, mMktI⟩ := storeU64_bind_step (by omega) hok
      have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      have ⟨hModeQty, hok⟩ := bind_require_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      have hi48 : (i * 48).toNat = i.toNat * 48 := by rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hROff : (reqBuf + 32 + i * 48).toNat = reqBuf.toNat + 32 + i.toNat * 48 := by
        have h32 : (reqBuf + 32).toNat = reqBuf.toNat + 32 := u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
        rw [u64_add_toNat_noWrap (by omega), h32, hi48]
      have hROffAdd : ∀ c : UInt64, c.toNat ≤ 48 → (reqBuf + 32 + i * 48 + c).toNat = reqBuf.toNat + 32 + i.toNat * 48 + c.toNat :=
        fun c hc => by rw [u64_add_toNat_noWrap (by omega), hROff]
      obtain ⟨s2, hok, sp2, cp2, id2, _, m2⟩ := storeU8_bind_step hok
      obtain ⟨s3, hok, sp3, cp3, id3, _, m3⟩ := storeU8_bind_step hok
      obtain ⟨s4, hok, sp4, cp4, id4, _, m4⟩ := storeU8_bind_step hok
      obtain ⟨s5, hok, sp5, cp5, id5, _, m5⟩ := storeU64_bind_step (by rw [hROffAdd 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega) hok
      obtain ⟨s6, hok, sp6, cp6, id6, _, m6⟩ := storeU64_bind_step (by rw [hROffAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega) hok
      obtain ⟨s7, hok, sp7, cp7, id7, _, m7⟩ := storeU64_bind_step (by rw [hROffAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega) hok
      have hok := bind_loadU64_ok hok
      obtain ⟨s8, hok, sp8, cp8, id8, _, m8⟩ := storeU64_bind_step (by rw [hROffAdd 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      obtain ⟨s9, hok, sp9, cp9, id9, _, m9⟩ := storeU64_bind_step (by rw [hROffAdd 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) hok
      have hS9Frame : ∀ x : UInt64, (x.toNat < reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ x.toNat) → s9.mem x = s1.mem x := fun x hx => by
        have h0n : (0 : UInt64).toNat = 0 := rfl; have h1n : (1 : UInt64).toNat = 1 := rfl; have h2n : (2 : UInt64).toNat = 2 := rfl
        have h8n : (8 : UInt64).toNat = 8 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl
        have h24n : (24 : UInt64).toNat = 24 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl; have h40n : (40 : UInt64).toNat = 40 := rfl
        rw [m9 x (by unfold inSpanNat; rw [hROffAdd 40 (by decide)]; omega), m8 x (by unfold inSpanNat; rw [hROffAdd 32 (by decide)]; omega),
            m7 x (by unfold inSpanNat; rw [hROffAdd 24 (by decide)]; omega), m6 x (by unfold inSpanNat; rw [hROffAdd 16 (by decide)]; omega),
            m5 x (by unfold inSpanNat; rw [hROffAdd 8 (by decide)]; omega), m4 x (fun h => by have := congrArg UInt64.toNat h; rw [hROffAdd 2 (by decide)] at this; omega),
            m3 x (fun h => by have := congrArg UInt64.toNat h; rw [hROffAdd 1 (by decide)] at this; omega), m2 x (fun h => by have := congrArg UInt64.toNat h; rw [hROffAdd 0 (by decide)] at this; omega)]
      have hS9Acc : AccMemUnchanged s s9 := fun x hx => by rw [hS9Frame x (Or.inr (by omega)), mMktI x (by unfold inSpanNat; omega)]
      have hS9Orig : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s9.mem x = sOrig.mem x := fun x hx => (hS9Acc x (by omega)).trans (hAccEq x hx)
      rw [bind_ok_iff] at hok; rcases hok with ⟨nxt, s10, hNxt, hok⟩; have hs10 := PureM.nextCursor m s9 nxt s10 hNxt; subst s10
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
      have hNxtEq : nxt = accPtr ACC_MEM_LO specs (6 + (i + 1).toNat) := by
        have hNxtOrig := hv.nextCursor_at hiS; rw [nextCursor_ok_iff] at hNxt hNxtOrig
        have hEqU8 : s9.readU8 m = sOrig.readU8 m := hS9Orig m hSlotLo
        have hEqDL : s9.readU64 (m + ABI.accDataLenOffset) = sOrig.readU64 (m + ABI.accDataLenOffset) := readU64_eq_of_mem_eq fun o ho =>
          hS9Orig _ (by have h80 : (m + ABI.accDataLenOffset).toNat = m.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega); rw [u64_add_ofNat_toNat_noWrap (by omega), h80]; omega)
        rw [hi1, ← Nat.add_assoc, hNxt.2, hEqU8, hEqDL, ← hNxtOrig.2]
      subst hNxtEq
      have hS9Ctx : ∀ x : UInt64, ctxBuf.toNat ≤ x.toNat → x.toNat < ctxBuf.toNat + 56 → s9.mem x = s.mem x := fun x hx1 hx2 => by
        rw [hS9Frame x (by rcases hDisjCR with h | h <;> omega), mMktI x (by unfold inSpanNat; rcases hDisjCM with h | h <;> omega)]
      have hCtxRd : ∀ o : UInt64, o.toNat + 8 ≤ 56 → s9.readU64 (ctxBuf + o) = s.readU64 (ctxBuf + o) := fun o ho =>
        step_readU64_eq (by rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx1 hx2 =>
          hS9Ctx x (by rw [u64_add_toNat_noWrap (by omega)] at hx1; omega) (by rw [u64_add_toNat_noWrap (by omega)] at hx2; omega)
      have hPrev9 : ∀ j0 : Nat, j0 < (i + 1).toNat →
          let m0 := accPtr ACC_MEM_LO specs (6 + j0)
          s9.readU64 (mktArr + UInt64.ofNat (j0 * 8)) = m0 ∧ ACC_MEM_LO.toNat ≤ m0.toNat ∧ m0.toNat + 88 + MktOff.size.toNat < 2 ^ 64 := fun j0 hj0 => by
        by_cases hEqJ : j0 = i.toNat
        · subst hEqJ; have hOf : UInt64.ofNat (i.toNat * 8) = i * 8 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hi8])
          exact ⟨by rw [hOf]; exact (readU64_eq_of_mem_eq fun b hb => hS9Frame _ (by rw [u64_add_ofNat_toNat_noWrap (by omega), hMktI]; rcases hDisjMR with h | h <;> omega)).trans rMktI, hSlotLo, hMktNW⟩
        · have ⟨hArr0, hLo0, hNW0⟩ := hPrev j0 (by omega)
          have hRd9 : s9.readU64 (mktArr + UInt64.ofNat (j0 * 8)) = s.readU64 (mktArr + UInt64.ofNat (j0 * 8)) := readU64_eq_of_mem_eq fun b hb => by
            have hA : (mktArr + UInt64.ofNat (j0 * 8) + UInt64.ofNat b).toNat = mktArr.toNat + j0 * 8 + b := by
              rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega), u64_add_ofNat_toNat_noWrap (by omega)]
            rw [hS9Frame _ (by rcases hDisjMR with h | h <;> omega), mMktI _ (by unfold inSpanNat; omega)]
          exact ⟨hRd9.trans hArr0, hLo0, hNW0⟩
      have hRec := prepMatcherOffersLoop_spec hv dex progId ixPtr mktArr reqBuf ctxBuf k curSlot hK hLen hMktArrLo hReqBufLo hCtxLo hDisjCM hDisjCR hDisjMR
        (i + 1) (by omega) ret s9 s' hS9Orig ((hCtxRd 0 (by decide)).trans hCtx0) ((hCtxRd 8 (by decide)).trans hCtx8)
        ((hCtxRd 16 (by decide)).trans hCtx16) ((hCtxRd 24 (by decide)).trans hCtx24) ((hCtxRd 32 (by decide)).trans hCtx32)
        ((hCtxRd 40 (by decide)).trans hCtx40) ((hCtxRd 48 (by decide)).trans hCtx48) hIxOk hProgOk hDexOk hPrev9 hok
      rcases hRec with ⟨hRet, hSpR, hCpR, hIdR, hAccR, hReqR, hCtxR, hAllR⟩
      refine ⟨hRet, hSpR.trans (sp9.trans (sp8.trans (sp7.trans (sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1)))))))),
        hCpR.trans (cp9.trans (cp8.trans (cp7.trans (cp6.trans (cp5.trans (cp4.trans (cp3.trans (cp2.trans cp1)))))))),
        hIdR.trans (id9.trans (id8.trans (id7.trans (id6.trans (id5.trans (id4.trans (id3.trans (id2.trans id1)))))))),
        fun x hx => (hAccR x hx).trans (hS9Acc x hx),
        fun x hx1 hx2 => (hReqR x hx1 (by rw [hi1]; omega)).trans ((hS9Frame x hx1).trans (mMktI x (by unfold inSpanNat; omega))),
        fun x hx1 hx2 => (hCtxR x hx1 hx2).trans (hS9Ctx x hx1 hx2), fun j hj1 hj2 => ?_⟩
      by_cases hEqJ : j = i.toNat
      · subst hEqJ
        have hMktEq : s'.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) = m := by
          have hOf : UInt64.ofNat (i.toNat * 8) = i * 8 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hi8])
          rw [hOf]
          exact (readU64_eq_of_mem_eq fun b hb => by
            have hA : (mktArr + i * 8 + UInt64.ofNat b).toNat = mktArr.toNat + i.toNat * 8 + b := by rw [u64_add_ofNat_toNat_noWrap (by omega), hMktI]
            exact hReqR _ (by rcases hDisjMR with h | h <;> omega) (Or.inl (by rw [hi1]; omega))).trans
            ((readU64_eq_of_mem_eq fun b hb => hS9Frame _ (by rw [u64_add_ofNat_toNat_noWrap (by omega), hMktI]; rcases hDisjMR with h | h <;> omega)).trans rMktI)
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hModeQty
        have hIxOff : (2 + i * 18).toNat = 2 + i.toNat * 18 := by
          have h18 : (i * 18).toNat = i.toNat * 18 := by rw [UInt64.toNat_mul, show (18 : UInt64).toNat = 18 from rfl, Nat.mod_eq_of_lt (by omega)]
          rw [u64_add_toNat_noWrap (by have : (2 : UInt64).toNat = 2 := rfl; omega), show (2 : UInt64).toNat = 2 from rfl, h18]
        have hIxOf : UInt64.ofNat (2 + i.toNat * 18) = 2 + i * 18 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hIxOff])
        have hModeOrig : sOrig.readU8 (ixPtr + UInt64.ofNat (2 + i.toNat * 18)) = s1.readU8 (ixPtr + (2 + i * 18)) := by
          rw [hIxOf]; unfold SvmState.readU8
          have hP : (ixPtr + (2 + i * 18)).toNat = ixPtr.toNat + 2 + i.toNat * 18 := by rw [u64_add_toNat_noWrap (by omega), hIxOff]; omega
          rw [mMktI _ (by unfold inSpanNat; omega), hAccEq _ (by omega)]
        have hQtyOrig : sOrig.readU64 (ixPtr + UInt64.ofNat (2 + i.toNat * 18) + 2) = s1.readU64 (ixPtr + (2 + i * 18 + 2)) := by
          rw [hIxOf, u64_add_assoc]
          have hP : (ixPtr + (2 + i * 18 + 2)).toNat = ixPtr.toNat + 2 + i.toNat * 18 + 2 := by
            have hA : (2 + i * 18 + 2).toNat = 2 + i.toNat * 18 + 2 := by rw [u64_add_toNat_noWrap (by have : (2 : UInt64).toNat = 2 := rfl; omega), hIxOff, show (2 : UInt64).toNat = 2 from rfl]
            rw [u64_add_toNat_noWrap (by omega), hA]; omega
          apply readU64_eq_of_mem_eq; intro b hb
          have hB : (ixPtr + (2 + i * 18 + 2) + UInt64.ofNat b).toNat = ixPtr.toNat + 2 + i.toNat * 18 + 2 + b := by rw [u64_add_ofNat_toNat_noWrap (by omega), hP]
          rw [mMktI _ (by unfold inSpanNat; omega), hAccEq _ (by omega)]
        refine ⟨hNd, hWrt, hOwnEq, hLenEq, hMagEq, hDexEq, hMktEq, ⟨?_, ?_⟩, hDistMidOrig⟩
        · rw [hModeOrig]; rcases hModeQty.1 with (h0 | h1') | h4; exact Or.inl h0; exact Or.inr (Or.inl h1'); exact Or.inr (Or.inr h4)
        · rw [hQtyOrig]; exact UInt64.lt_iff_toNat_lt.mp hModeQty.2
      · exact hAllR j (by rw [hi1]; omega) hj2
    · simp only [hLtK, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
      have hEqIK : i.toNat = k.toNat := by have hNotLt : ¬ i.toNat < k.toNat := fun h => hLtK (UInt64.lt_iff_toNat_lt.mpr h); omega
      rw [hEqIK]; exact ⟨rfl, rfl, rfl, rfl, memEqOutside_refl _ _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun j hj1 hj2 => by omega⟩
  · simp only [hLt8, ↓reduceDIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
    have hEqIK : i.toNat = k.toNat := by have hNotLt : ¬ i.toNat < 8 := fun h => hLt8 (UInt64.lt_iff_toNat_lt.mpr h); omega
    rw [hEqIK]; exact ⟨rfl, rfl, rfl, rfl, memEqOutside_refl _ _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun j hj1 hj2 => by omega⟩
termination_by (MAX_LEGS.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hLt8; have h8 : MAX_LEGS.toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
  have _hadd : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Unpack `validateMatcherHeader` + `freshCtx`/`argsBuf`/`ctxBuf` stack setup between `cpiCallMatcher` and `settleMatcherOffersLoop`. -/
theorem op23_post_cpi_setup
    {sCpi sPost : SvmState} {mcData pidPtr mktArr ixPtr ctxBuf k afterMkt trailCnt dData fT fL expSeq : Ptr}
    (hCtxBufVal : ctxBuf = STACK_MEM_HI - 576)
    (hCpiSp : sCpi.stackSp = ctxBuf - 256)
    (hRest : (do
      Program.validateMatcherHeader mcData expSeq
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 pidPtr; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 k
      storeU64 freshCtx 24 afterMkt; storeU64 freshCtx 32 trailCnt
      let argsBuf ← stackAlloc 40; storeU64 argsBuf 32 freshCtx
      storeU64 ctxBuf 0 ixPtr; storeU64 ctxBuf 8 mktArr; storeU64 ctxBuf 16 mcData
      storeU64 ctxBuf 24 k; storeU64 ctxBuf 32 argsBuf
      Program.settleMatcherOffersLoop dData fT fL ctxBuf 0) sCpi = .ok () sPost) :
    ∃ sf13 : SvmState,
      sCpi.readU32 (mcData + 0) = MAGIC_MRET ∧
      sf13.stackSp = STACK_MEM_HI - 912 ∧
      (∀ x : UInt64, 0x300000000 - 520 ≤ x.toNat → sf13.mem x = sCpi.mem x) ∧
      sf13.readU64 (ctxBuf + 0) = ixPtr ∧ sf13.readU64 (ctxBuf + 8) = mktArr ∧
      sf13.readU64 (ctxBuf + 16) = mcData ∧ sf13.readU64 (ctxBuf + 24) = k ∧
      sf13.readU64 (ctxBuf + 32) = STACK_MEM_HI - 912 ∧
      sf13.readU64 ((STACK_MEM_HI - 912) + 32) = STACK_MEM_HI - 872 ∧
      sf13.readU64 ((STACK_MEM_HI - 872) + 0) = pidPtr ∧
      sf13.readU64 ((STACK_MEM_HI - 872) + 8) = mktArr ∧
      sf13.readU64 ((STACK_MEM_HI - 872) + 16) = k ∧
      sf13.readU64 ((STACK_MEM_HI - 872) + 24) = afterMkt ∧
      sf13.readU64 ((STACK_MEM_HI - 872) + 32) = trailCnt ∧
      Program.settleMatcherOffersLoop dData fT fL ctxBuf 0 sf13 = .ok () sPost := by
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, sVal, hValH, hRest⟩
  rcases kernel_validateMatcherHeader_spec _ _ sCpi sVal hValH with ⟨hsVal, hMcMagCpi, _, _⟩; subst sVal
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨freshCtx, sf1, hAf1, hRest⟩; rw [stackAlloc_ok_iff] at hAf1; rcases hAf1 with ⟨hFreshEq, hsf1⟩
  have hFreshVal : freshCtx = STACK_MEM_HI - 872 := by rw [hFreshEq, hCpiSp, hCtxBufVal]; decide
  have hFreshNat : freshCtx.toNat = 0x300000000 - 872 := by rw [hFreshVal]; decide
  have hCtxNat : ctxBuf.toNat = 0x300000000 - 576 := by rw [hCtxBufVal]; decide
  have hFreshAdd : ∀ c : UInt64, c.toNat ≤ 40 → (freshCtx + c).toNat = (0x300000000 - 872) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hFreshNat]
  have hCtxAdd : ∀ c : UInt64, c.toNat ≤ 56 → (ctxBuf + c).toNat = (0x300000000 - 576) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hCtxNat]
  have h0n : (0 : UInt64).toNat = 0 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
  obtain ⟨sf2, hRest, sp2, _, _, r2, m2⟩ := storeU64_bind_step (by rw [hFreshAdd 0 (by decide)]; omega) hRest
  obtain ⟨sf3, hRest, sp3, _, _, r3, m3⟩ := storeU64_bind_step (by rw [hFreshAdd 8 (by decide)]; omega) hRest
  obtain ⟨sf4, hRest, sp4, _, _, r4, m4⟩ := storeU64_bind_step (by rw [hFreshAdd 16 (by decide)]; omega) hRest
  obtain ⟨sf5, hRest, sp5, _, _, r5, m5⟩ := storeU64_bind_step (by rw [hFreshAdd 24 (by decide)]; omega) hRest
  obtain ⟨sf6, hRest, sp6, _, _, r6, m6⟩ := storeU64_bind_step (by rw [hFreshAdd 32 (by decide)]; omega) hRest
  have hSf6Sp : sf6.stackSp = freshCtx := by rw [sp6, sp5, sp4, sp3, sp2, hsf1]
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨argsBuf, sf7, hAf7, hRest⟩; rw [stackAlloc_ok_iff] at hAf7; rcases hAf7 with ⟨hArgsEq, hsf7⟩
  have hArgsVal : argsBuf = STACK_MEM_HI - 912 := by rw [hArgsEq, hSf6Sp, hFreshVal]; decide
  have hArgsNat : argsBuf.toNat = 0x300000000 - 912 := by rw [hArgsVal]; decide
  have hArgsAdd32 : (argsBuf + 32).toNat = (0x300000000 - 912) + 32 := by rw [u64_add_toNat_noWrap (by omega), hArgsNat]; rfl
  obtain ⟨sf8, hRest, sp8, _, _, r8, m8⟩ := storeU64_bind_step (by rw [hArgsAdd32]; omega) hRest
  obtain ⟨sf9, hRest, sp9, _, _, r9, m9⟩ := storeU64_bind_step (by rw [hCtxAdd 0 (by decide)]; omega) hRest
  obtain ⟨sf10, hRest, sp10, _, _, r10, m10⟩ := storeU64_bind_step (by rw [hCtxAdd 8 (by decide)]; omega) hRest
  obtain ⟨sf11, hRest, sp11, _, _, r11, m11⟩ := storeU64_bind_step (by rw [hCtxAdd 16 (by decide)]; omega) hRest
  obtain ⟨sf12, hRest, sp12, _, _, r12, m12⟩ := storeU64_bind_step (by rw [hCtxAdd 24 (by decide)]; omega) hRest
  obtain ⟨sf13, hRest, sp13, _, _, r13, m13⟩ := storeU64_bind_step (by rw [hCtxAdd 32 (by decide)]; omega) hRest
  have hSf13To6 : ∀ x : UInt64, 0x300000000 - 872 ≤ x.toNat → x.toNat < 0x300000000 - 576 → sf13.mem x = sf6.mem x := fun x hx1 hx2 => by
    rw [m13 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), m12 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega),
        m11 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega), m10 x (by unfold inSpanNat; rw [hCtxAdd 8 (by decide)]; omega),
        m9 x (by unfold inSpanNat; rw [hCtxAdd 0 (by decide)]; omega), m8 x (by unfold inSpanNat; rw [hArgsAdd32]; omega), hsf7]
  refine ⟨sf13, hMcMagCpi, by rw [sp13, sp12, sp11, sp10, sp9, sp8, hsf7]; exact hArgsVal,
    fun x hx => by
      rw [m13 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), m12 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega),
          m11 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega), m10 x (by unfold inSpanNat; rw [hCtxAdd 8 (by decide)]; omega),
          m9 x (by unfold inSpanNat; rw [hCtxAdd 0 (by decide)]; omega), m8 x (by unfold inSpanNat; rw [hArgsAdd32]; omega), hsf7,
          m6 x (by unfold inSpanNat; rw [hFreshAdd 32 (by decide)]; omega), m5 x (by unfold inSpanNat; rw [hFreshAdd 24 (by decide)]; omega),
          m4 x (by unfold inSpanNat; rw [hFreshAdd 16 (by decide)]; omega), m3 x (by unfold inSpanNat; rw [hFreshAdd 8 (by decide)]; omega),
          m2 x (by unfold inSpanNat; rw [hFreshAdd 0 (by decide)]; omega), hsf1],
    (step_readU64_eq (by rw [hCtxAdd 0 (by decide)]; omega) fun x hx1 hx2 => by rw [hCtxAdd 0 (by decide)] at hx1 hx2; rw [m13 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), m12 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega), m11 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega), m10 x (by unfold inSpanNat; rw [hCtxAdd 8 (by decide)]; omega)]).trans r9,
    (step_readU64_eq (by rw [hCtxAdd 8 (by decide)]; omega) fun x hx1 hx2 => by rw [hCtxAdd 8 (by decide)] at hx1 hx2; rw [m13 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), m12 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega), m11 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega)]).trans r10,
    (step_readU64_eq (by rw [hCtxAdd 16 (by decide)]; omega) fun x hx1 hx2 => by rw [hCtxAdd 16 (by decide)] at hx1 hx2; rw [m13 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), m12 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega)]).trans r11,
    (step_readU64_eq (by rw [hCtxAdd 24 (by decide)]; omega) fun x hx1 hx2 => by rw [hCtxAdd 24 (by decide)] at hx1 hx2; rw [m13 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega)]).trans r12,
    by rw [r13, hArgsVal],
    by rw [← hArgsVal, (step_readU64_eq (by rw [hArgsAdd32]; omega) fun x hx1 hx2 => by rw [hArgsAdd32] at hx1 hx2; rw [m13 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), m12 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega), m11 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega), m10 x (by unfold inSpanNat; rw [hCtxAdd 8 (by decide)]; omega), m9 x (by unfold inSpanNat; rw [hCtxAdd 0 (by decide)]; omega)]).trans r8, hFreshVal],
    by rw [← hFreshVal]; exact (step_readU64_eq (by rw [hFreshAdd 0 (by decide)]; omega) fun x hx1 hx2 => by rw [hFreshAdd 0 (by decide)] at hx1 hx2; rw [hSf13To6 x (by omega) (by omega), m6 x (by unfold inSpanNat; rw [hFreshAdd 32 (by decide)]; omega), m5 x (by unfold inSpanNat; rw [hFreshAdd 24 (by decide)]; omega), m4 x (by unfold inSpanNat; rw [hFreshAdd 16 (by decide)]; omega), m3 x (by unfold inSpanNat; rw [hFreshAdd 8 (by decide)]; omega)]).trans r2,
    by rw [← hFreshVal]; exact (step_readU64_eq (by rw [hFreshAdd 8 (by decide)]; omega) fun x hx1 hx2 => by rw [hFreshAdd 8 (by decide)] at hx1 hx2; rw [hSf13To6 x (by omega) (by omega), m6 x (by unfold inSpanNat; rw [hFreshAdd 32 (by decide)]; omega), m5 x (by unfold inSpanNat; rw [hFreshAdd 24 (by decide)]; omega), m4 x (by unfold inSpanNat; rw [hFreshAdd 16 (by decide)]; omega)]).trans r3,
    by rw [← hFreshVal]; exact (step_readU64_eq (by rw [hFreshAdd 16 (by decide)]; omega) fun x hx1 hx2 => by rw [hFreshAdd 16 (by decide)] at hx1 hx2; rw [hSf13To6 x (by omega) (by omega), m6 x (by unfold inSpanNat; rw [hFreshAdd 32 (by decide)]; omega), m5 x (by unfold inSpanNat; rw [hFreshAdd 24 (by decide)]; omega)]).trans r4,
    by rw [← hFreshVal]; exact (step_readU64_eq (by rw [hFreshAdd 24 (by decide)]; omega) fun x hx1 hx2 => by rw [hFreshAdd 24 (by decide)] at hx1 hx2; rw [hSf13To6 x (by omega) (by omega), m6 x (by unfold inSpanNat; rw [hFreshAdd 32 (by decide)]; omega)]).trans r5,
    by rw [← hFreshVal]; exact (step_readU64_eq (by rw [hFreshAdd 32 (by decide)]; omega) fun x hx1 hx2 => by rw [hFreshAdd 32 (by decide)] at hx1 hx2; exact hSf13To6 x (by omega) (by omega)).trans r6,
    hRest⟩

/-- Unpack the 3 `stackAlloc` (`mktArr`, `reqBuf`, `ctxBuf`) + 12 stores before `prepMatcherOffersLoop`. -/
theorem op23_req_ctx_setup {α : Type}
    {s sClk sPost : SvmState} {hCpi : VerifyCpiHandler}
    {k8 : UInt8} {k curSlot lpData reqSeq dexKeyPtr pidPtr ixPtr : Ptr} {cont : Ptr → Ptr → Ptr → SolanaM α} {r : α}
    (hClkSp : sClk.stackSp = STACK_MEM_HI - 40) (hClkCpi : sClk.cpiHandler = hCpi)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = s.mem x)
    (hOk : (do
      let mktArr ← stackAlloc 64
      let reqBuf ← stackAlloc 416
      let ctxBuf ← stackAlloc 56
      storeU8 reqBuf 0 2; storeU8 reqBuf 1 k8
      storeU64 reqBuf 8 (← loadU64 lpData PflOff.capital)
      storeU64 reqBuf 16 curSlot; storeU64 reqBuf 24 reqSeq
      storeU64 ctxBuf 0 dexKeyPtr; storeU64 ctxBuf 8 pidPtr
      storeU64 ctxBuf 16 ixPtr; storeU64 ctxBuf 24 mktArr
      storeU64 ctxBuf 32 reqBuf; storeU64 ctxBuf 40 k; storeU64 ctxBuf 48 curSlot
      cont mktArr reqBuf ctxBuf) sClk = .ok r sPost) :
    let mktArr : Ptr := STACK_MEM_HI - 104
    let reqBuf : Ptr := STACK_MEM_HI - 520
    let ctxBuf : Ptr := STACK_MEM_HI - 576
    ∃ st12 : SvmState,
      st12.stackSp = ctxBuf ∧ st12.cpiHandler = hCpi ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → st12.mem x = s.mem x) ∧
      st12.mem reqBuf = 2 ∧
      st12.readU64 (ctxBuf + 0) = dexKeyPtr ∧ st12.readU64 (ctxBuf + 8) = pidPtr ∧
      st12.readU64 (ctxBuf + 16) = ixPtr ∧ st12.readU64 (ctxBuf + 24) = mktArr ∧
      st12.readU64 (ctxBuf + 32) = reqBuf ∧ st12.readU64 (ctxBuf + 40) = k ∧
      st12.readU64 (ctxBuf + 48) = curSlot ∧ cont mktArr reqBuf ctxBuf st12 = .ok r sPost := by
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨mktArr, sa1, hA1, hOk⟩; rw [stackAlloc_ok_iff] at hA1; rcases hA1 with ⟨hMktArrEq, hsa1⟩
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨reqBuf, sa2, hA2, hOk⟩; rw [stackAlloc_ok_iff] at hA2; rcases hA2 with ⟨hReqBufEq, hsa2⟩
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨ctxBuf, sa3, hA3, hOk⟩; rw [stackAlloc_ok_iff] at hA3; rcases hA3 with ⟨hCtxBufEq, hsa3⟩
  have hMktArrVal : mktArr = STACK_MEM_HI - 104 := by rw [hMktArrEq, hClkSp]; decide
  have hReqBufVal : reqBuf = STACK_MEM_HI - 520 := by rw [hReqBufEq, hsa1]; dsimp only; rw [hMktArrVal]; decide
  have hCtxBufVal : ctxBuf = STACK_MEM_HI - 576 := by rw [hCtxBufEq, hsa2]; dsimp only; rw [hReqBufVal]; decide
  subst hMktArrVal hReqBufVal hCtxBufVal
  have hReqBufNat : (STACK_MEM_HI - 520).toNat = 0x300000000 - 520 := by decide
  have hCtxBufNat : (STACK_MEM_HI - 576).toNat = 0x300000000 - 576 := by decide
  have hAccLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hReqAdd : ∀ c : UInt64, c.toNat ≤ 32 → (STACK_MEM_HI - 520 + c).toNat = (0x300000000 - 520) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hReqBufNat]
  have hCtxAdd : ∀ c : UInt64, c.toNat ≤ 56 → (STACK_MEM_HI - 576 + c).toNat = (0x300000000 - 576) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hCtxBufNat]
  have h0n : (0 : UInt64).toNat = 0 := rfl; have h1n : (1 : UInt64).toNat = 1 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl; have h40n : (40 : UInt64).toNat = 40 := rfl; have h48n : (48 : UInt64).toNat = 48 := rfl
  obtain ⟨st1, hOk, sp1, cp1, _, r1, m1⟩ := storeU8_bind_step hOk
  obtain ⟨st2, hOk, sp2, cp2, _, _, m2⟩ := storeU8_bind_step hOk
  have hOk := bind_loadU64_ok hOk
  obtain ⟨st3, hOk, sp3, cp3, _, _, m3⟩ := storeU64_bind_step (by rw [hReqAdd 8 (by decide)]; omega) hOk
  obtain ⟨st4, hOk, sp4, cp4, _, _, m4⟩ := storeU64_bind_step (by rw [hReqAdd 16 (by decide)]; omega) hOk
  obtain ⟨st5, hOk, sp5, cp5, _, _, m5⟩ := storeU64_bind_step (by rw [hReqAdd 24 (by decide)]; omega) hOk
  obtain ⟨st6, hOk, sp6, cp6, _, r6, m6⟩ := storeU64_bind_step (by rw [hCtxAdd 0 (by decide)]; omega) hOk
  obtain ⟨st7, hOk, sp7, cp7, _, r7, m7⟩ := storeU64_bind_step (by rw [hCtxAdd 8 (by decide)]; omega) hOk
  obtain ⟨st8, hOk, sp8, cp8, _, r8, m8⟩ := storeU64_bind_step (by rw [hCtxAdd 16 (by decide)]; omega) hOk
  obtain ⟨st9, hOk, sp9, cp9, _, r9, m9⟩ := storeU64_bind_step (by rw [hCtxAdd 24 (by decide)]; omega) hOk
  obtain ⟨st10, hOk, sp10, cp10, _, r10, m10⟩ := storeU64_bind_step (by rw [hCtxAdd 32 (by decide)]; omega) hOk
  obtain ⟨st11, hOk, sp11, cp11, _, r11, m11⟩ := storeU64_bind_step (by rw [hCtxAdd 40 (by decide)]; omega) hOk
  obtain ⟨st12, hOk, sp12, cp12, _, r12, m12⟩ := storeU64_bind_step (by rw [hCtxAdd 48 (by decide)]; omega) hOk
  have hSt12Ge520 : ∀ x : UInt64, 0x300000000 - 520 ≤ x.toNat → st12.mem x = st5.mem x := fun x hx => by
    rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega), m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega),
        m10 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), m9 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega),
        m8 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega), m7 x (by unfold inSpanNat; rw [hCtxAdd 8 (by decide)]; omega),
        m6 x (by unfold inSpanNat; rw [hCtxAdd 0 (by decide)]; omega)]
  refine ⟨st12, by rw [sp12, sp11, sp10, sp9, sp8, sp7, sp6, sp5, sp4, sp3, sp2, sp1, hsa3],
    by rw [cp12, cp11, cp10, cp9, cp8, cp7, cp6, cp5, cp4, cp3, cp2, cp1, hsa3, hsa2, hsa1]; exact hClkCpi,
    fun x hx => by
      rw [hSt12Ge520 x (by omega), m5 x (by unfold inSpanNat; rw [hReqAdd 24 (by decide)]; omega),
          m4 x (by unfold inSpanNat; rw [hReqAdd 16 (by decide)]; omega), m3 x (by unfold inSpanNat; rw [hReqAdd 8 (by decide)]; omega),
          m2 x (fun he => by have := congrArg UInt64.toNat he; rw [hReqAdd 1 (by decide)] at this; omega),
          m1 x (fun he => by have := congrArg UInt64.toNat he; rw [hReqAdd 0 (by decide)] at this; omega), hsa3, hsa2, hsa1]; exact hClkAcc x hx,
    by rw [hSt12Ge520 _ (by omega), m5 _ (by unfold inSpanNat; rw [hReqAdd 24 (by decide), hReqBufNat]; omega),
           m4 _ (by unfold inSpanNat; rw [hReqAdd 16 (by decide), hReqBufNat]; omega), m3 _ (by unfold inSpanNat; rw [hReqAdd 8 (by decide), hReqBufNat]; omega),
           m2 _ (fun he => by have := congrArg UInt64.toNat he; rw [hReqAdd 1 (by decide), hReqBufNat] at this; omega)]; rw [← u64_add_0 (STACK_MEM_HI - 520)]; exact r1,
    (step_readU64_eq (by rw [hCtxAdd 0 (by decide)]; omega) fun x hx1 hx2 => by rw [hCtxAdd 0 (by decide)] at hx1 hx2; rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega), m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega), m10 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), m9 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega), m8 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega), m7 x (by unfold inSpanNat; rw [hCtxAdd 8 (by decide)]; omega)]).trans r6,
    (step_readU64_eq (by rw [hCtxAdd 8 (by decide)]; omega) fun x hx1 hx2 => by rw [hCtxAdd 8 (by decide)] at hx1 hx2; rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega), m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega), m10 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), m9 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega), m8 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega)]).trans r7,
    (step_readU64_eq (by rw [hCtxAdd 16 (by decide)]; omega) fun x hx1 hx2 => by rw [hCtxAdd 16 (by decide)] at hx1 hx2; rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega), m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega), m10 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega), m9 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega)]).trans r8,
    (step_readU64_eq (by rw [hCtxAdd 24 (by decide)]; omega) fun x hx1 hx2 => by rw [hCtxAdd 24 (by decide)] at hx1 hx2; rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega), m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega), m10 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega)]).trans r9,
    (step_readU64_eq (by rw [hCtxAdd 32 (by decide)]; omega) fun x hx1 hx2 => by rw [hCtxAdd 32 (by decide)] at hx1 hx2; rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega), m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega)]).trans r10,
    (step_readU64_eq (by rw [hCtxAdd 40 (by decide)]; omega) fun x hx1 hx2 => by rw [hCtxAdd 40 (by decide)] at hx1 hx2; rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega)]).trans r11,
    r12, hOk⟩

/-- Named post-setup body of `Program.handleTradeWithMatcher` (identical by `rfl` to the tail after `storeU64 ctxBuf 48 curSlot`). -/
def op23_tail_body (specs : List SerializedAccSpec) (ixLen k reqSeq : UInt64) : SolanaM Unit := do
  let afterMkts ← Program.prepMatcherOffersLoop (accPtr ACC_MEM_LO specs 6) (STACK_MEM_HI - 576) 0
  if UInt64.ofNat specs.length ≥ 7 + k then do
    SolanaM.require ((← rawLoadU8 afterMkts) == ABI.nonDupMarker) PErr.aliasedAccounts
    Program.cpiCallMatcher (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) afterMkts (accPtr ACC_MEM_LO specs 3) (STACK_MEM_HI - 520) (((32 + k * 48) <<< 8) ||| 3)
  else
    Program.cpiCallMatcher (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) 0 0 (STACK_MEM_HI - 520) (((32 + k * 48) <<< 8) ||| 1)
  Program.validateMatcherHeader (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)) reqSeq
  let trailCnt := if UInt64.ofNat specs.length > 6 + k then UInt64.ofNat specs.length - (6 + k) else 0
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen); storeU64 freshCtx 8 (STACK_MEM_HI - 104); storeU64 freshCtx 16 k
  storeU64 freshCtx 24 afterMkts; storeU64 freshCtx 32 trailCnt
  let argsBuf ← stackAlloc 40; storeU64 argsBuf 32 freshCtx
  storeU64 (STACK_MEM_HI - 576) 0 (afterAccsPtr ACC_MEM_LO specs + 8); storeU64 (STACK_MEM_HI - 576) 8 (STACK_MEM_HI - 104)
  storeU64 (STACK_MEM_HI - 576) 16 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)); storeU64 (STACK_MEM_HI - 576) 24 k; storeU64 (STACK_MEM_HI - 576) 32 argsBuf
  Program.settleMatcherOffersLoop (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)) (STACK_MEM_HI - 576) 0

/-- Op 23 parsing + header/matcher/clock validation prefix shared across all consumers. -/
theorem op23_parse_prefix_spec
    {progId : Pubkey} {hCpi : VerifyCpiHandler}
    {s sPost : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    (hCpiEq : s.cpiHandler = hCpi)
    (hProgIdEq : readPubkey s (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) = progId)
    (hSpEq : s.stackSp = STACK_MEM_HI)
    (hOk : Program.handleTradeWithMatcher ACC_MEM_LO s = .ok () sPost) :
    ∃ (k : UInt64)
      (hkPos : 1 ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hLen6k : 6 + k.toNat ≤ specs.length),
      k = (s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toUInt64 ∧
      2 + k.toNat * 18 ≤ ixLen.toNat ∧
      (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false ∧
      (specs[2]'(by omega)).isDup = false ∧ (specs[3]'(by omega)).isDup = false ∧
      (specs[4]'(by omega)).isDup = false ∧ (specs[5]'(by omega)).isDup = false ∧
      s.readU8 (accPtr ACC_MEM_LO specs 2 + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU8 (accPtr ACC_MEM_LO specs 0 + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (accPtr ACC_MEM_LO specs 1 + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (accPtr ACC_MEM_LO specs 3 + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (accPtr ACC_MEM_LO specs 5 + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s (accPtr ACC_MEM_LO specs 0) = progId ∧
      s.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) = MAGIC_DEX ∧
      accOwner s (accPtr ACC_MEM_LO specs 1) = progId ∧
      s.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + 0) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.dex) = accKey s (accPtr ACC_MEM_LO specs 0) ∧
      readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.owner) = accKey s (accPtr ACC_MEM_LO specs 2) ∧
      accOwner s (accPtr ACC_MEM_LO specs 3) = progId ∧
      s.readU64 (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 0) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.dex) = accKey s (accPtr ACC_MEM_LO specs 0) ∧
      readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.matcherCtx) ≠ Pubkey.zero ∧
      accKey s (accPtr ACC_MEM_LO specs 5) = readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.matcherCtx) ∧
      accOwner s (accPtr ACC_MEM_LO specs 5) = accKey s (accPtr ACC_MEM_LO specs 4) ∧
      s.readU8 (accPtr ACC_MEM_LO specs 4 + ABI.accIsExecutableOffset) ≠ 0 ∧
      accKey s (accPtr ACC_MEM_LO specs 4) ≠ progId ∧
      16 + k.toNat * 16 ≤ (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat ∧
      ∃ curSlot st12,
        st12.stackSp = STACK_MEM_HI - 576 ∧ st12.cpiHandler = hCpi ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → st12.mem x = s.mem x) ∧
        st12.mem (STACK_MEM_HI - 520) = 2 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 0) = AccountView.keyPtr (accPtr ACC_MEM_LO specs 0) ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 8) = afterAccsPtr ACC_MEM_LO specs + 8 + ixLen ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 16) = afterAccsPtr ACC_MEM_LO specs + 8 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 24) = STACK_MEM_HI - 104 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 32) = STACK_MEM_HI - 520 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 40) = k ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 48) = curSlot ∧
        op23_tail_body specs ixLen k (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 8) + 1) st12 = .ok () sPost := by
  unfold Program.handleTradeWithMatcher at hOk
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨⟨n, dex, ix, progIdPtr⟩, s0, hP, hOk⟩; rw [hv.parseIxOnly_valid] at hP; cases hP; dsimp only at hOk
  have ⟨hN7Ix20, hOk⟩ := bind_require_ok hOk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hN7Ix20
  have hOk := bind_loadU8_ok hOk; let k : UInt64 := (s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toUInt64
  have ⟨hkBnd, hOk⟩ := bind_require_ok hOk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hkBnd
  have hkPos : 1 ≤ k.toNat := by have : (1 : UInt64).toNat = 1 := rfl; exact UInt64.le_iff_toNat_le.mp hkBnd.1
  have hkLe : k.toNat ≤ 8 := by have : MAX_LEGS.toNat = 8 := rfl; exact UInt64.le_iff_toNat_le.mp hkBnd.2
  have ⟨hNGe, hOk⟩ := bind_require_ok hOk; simp only [decide_eq_true_eq] at hNGe
  have ⟨hIxGe, hOk⟩ := bind_require_ok hOk; simp only [decide_eq_true_eq] at hIxGe
  have hLen6k : 6 + k.toNat ≤ specs.length := by
    have h6k : (6 + k).toNat = 6 + k.toNat := u64_add_toNat_noWrap (by have : (6 : UInt64).toNat = 6 := rfl; omega)
    have hOf : (UInt64.ofNat specs.length).toNat = specs.length := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
    have hLe := UInt64.le_iff_toNat_le.mp hNGe; rw [h6k, hOf] at hLe; omega
  have hIx2k : 2 + k.toNat * 18 ≤ ixLen.toNat := by
    have h18 : (k * 18).toNat = k.toNat * 18 := by rw [UInt64.toNat_mul, show (18 : UInt64).toNat = 18 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h2 : (2 + k * 18).toNat = 2 + k.toNat * 18 := by rw [u64_add_toNat_noWrap (by rw [h18]; have : (2 : UInt64).toNat = 2 := rfl; omega), h18]; rfl
    have hLe := UInt64.le_iff_toNat_le.mp hIxGe; rw [h2] at hLe; omega
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN0, hOk⟩; rw [hv.nextCursor_at (by omega), show (0 + 1 : Nat) = 1 from rfl] at hN0; cases hN0
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN1, hOk⟩; rw [hv.nextCursor_at (by omega), show (1 + 1 : Nat) = 2 from rfl] at hN1; cases hN1
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN2, hOk⟩; rw [hv.nextCursor_at (by omega), show (2 + 1 : Nat) = 3 from rfl] at hN2; cases hN2
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN3, hOk⟩; rw [hv.nextCursor_at (by omega), show (3 + 1 : Nat) = 4 from rfl] at hN3; cases hN3
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN4, hOk⟩; rw [hv.nextCursor_at (by omega), show (4 + 1 : Nat) = 5 from rfl] at hN4; cases hN4
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN5, hOk⟩; rw [hv.nextCursor_at (by omega), show (5 + 1 : Nat) = 6 from rfl] at hN5; cases hN5
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd0Ok, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd1Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd2Ok, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd3Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd4Ok, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd5Ok, hOk⟩
  have hNd0 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd0Ok).1
  have hNd1 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd1Ok).1
  have hNd2 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd2Ok).1
  have hNd3 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd3Ok).1
  have hNd4 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd4Ok).1
  have hNd5 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd5Ok).1
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hOk with ⟨_, hSig2Ok, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt0Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt1Ok, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt3Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt5Ok, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hOk with ⟨_, _, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCm0, hOk⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCm1, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCm3, hOk⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm0 with ⟨hOwn0P, hLen0, hMag0, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm1 with ⟨hOwn1P, hLen1, hMag1, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm3 with ⟨hOwn3P, hLen3, hMag3, _⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hDex1Ok, hOk⟩; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hDex3Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hOwn1KOk, hOk⟩; rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hOk with ⟨_, hPzOk, hOk⟩
  have ⟨hNotZ, hOk⟩ := bind_require_ok hOk
  have hMcNz3 : readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.matcherCtx) ≠ Pubkey.zero := by
    have hPz := ((prog_pubkeyIsZero_ok_iff ..).mp hPzOk).1; rw [hPz] at hNotZ; simpa using hNotZ
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hMcEqOk, hOk⟩
  rcases bind_pureM_ok (PureM.isExecutable _) hOk with ⟨_, hExecOk, hOk⟩; have ⟨hExecB, hOk⟩ := bind_require_ok hOk
  have hMpExec4 : s.readU8 (accPtr ACC_MEM_LO specs 4 + ABI.accIsExecutableOffset) ≠ 0 := by
    unfold AccountView.isExecutable rawLoadU8 at hExecOk; cases hExecOk; exact bne_iff_ne.mp hExecB
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hOk with ⟨_, hMpNeOk, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hOwn5Ok, hOk⟩
  rcases bind_pureM_ok (PureM.dataLen _) hOk with ⟨mcDL, hMcDLOk, hOk⟩
  have hMcDLEq : mcDL = s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) := by unfold AccountView.dataLen rawLoadU64 at hMcDLOk; cases hMcDLOk; rfl
  have ⟨hMcLenGe, hOk⟩ := bind_require_ok hOk; simp only [decide_eq_true_eq] at hMcLenGe
  have hMcLenNat : 16 + k.toNat * 16 ≤ (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat := by
    rw [hMcDLEq] at hMcLenGe
    have h16k : (k * 16).toNat = k.toNat * 16 := by rw [UInt64.toNat_mul, show (16 : UInt64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h16 : (16 + k * 16).toNat = 16 + k.toNat * 16 := by rw [u64_add_toNat_noWrap (by rw [h16k]; have : (16 : UInt64).toNat = 16 := rfl; omega), h16k]; rfl
    have hLe := UInt64.le_iff_toNat_le.mp hMcLenGe; rw [h16] at hLe; omega
  have hOk := bind_loadU64_ok hOk; rw [bind_ok_iff] at hOk; rcases hOk with ⟨curSlot, sClk, hClk, hOk⟩
  have ⟨hClkSp, hClkCpi, hClkAcc⟩ := prog_getClockSlot_full hSpEq hClk
  obtain ⟨st12, hSt12Sp, hSt12Cpi, hSt12Acc, hSt12Req0, hC0, hC8, hC16, hC24, hC32, hC40, hC48, hOk⟩ :=
    op23_req_ctx_setup (s := s) hClkSp (hClkCpi.trans hCpiEq) hClkAcc hOk
  exact ⟨k, hkPos, hkLe, hLen6k, rfl, hIx2k, hNd0, hNd1, hNd2, hNd3, hNd4, hNd5,
    ((prog_requireSigner_ok_iff ..).mp hSig2Ok).1, ((prog_requireWritable_ok_iff ..).mp hWrt0Ok).1,
    ((prog_requireWritable_ok_iff ..).mp hWrt1Ok).1, ((prog_requireWritable_ok_iff ..).mp hWrt3Ok).1,
    ((prog_requireWritable_ok_iff ..).mp hWrt5Ok).1, hOwn0P.trans hProgIdEq, hLen0, hMag0,
    hOwn1P.trans hProgIdEq, hLen1, hMag1, ((prog_requireKeyEq_ok_iff ..).mp hDex1Ok).1.symm,
    ((prog_requireKeyEq_ok_iff ..).mp hOwn1KOk).1.symm, hOwn3P.trans hProgIdEq, hLen3, hMag3,
    ((prog_requireKeyEq_ok_iff ..).mp hDex3Ok).1.symm, hMcNz3, ((prog_requireKeyEq_ok_iff ..).mp hMcEqOk).1,
    ((prog_requireKeyEq_ok_iff ..).mp hOwn5Ok).1, hMpExec4,
    by rw [← hProgIdEq]; exact ((prog_requireKeyNe_ok_iff ..).mp hMpNeOk).1,
    hMcLenNat, curSlot, st12, hSt12Sp, hSt12Cpi, hSt12Acc, hSt12Req0, hC0, hC8, hC16, hC24, hC32, hC40, hC48, hOk⟩

end Percolator.Verify.Op23SetupKit
