/-
  Percolator.Verify.ProofC_Op12Liquidate — Gap §2.3b `Op 12` (`Program.handleLiquidate`)
  Preservation of `ChainMktSideRawSumInv`, `ChainAllMktsSideRawSumInv`, & `ChainAllPflLegCoherent`

  Strictly pure Lean 4 Core (`[propext, Classical.choice, Quot.sound]`):
  0 `sorry`, 0 `axiom`, 0 warnings (`-DwarningAsError=true`), 0 heartbeat bumps.
-/
import Percolator.Verify.ProofC_WindDownLiveness

namespace Percolator.Verify.ProofC_WindDownLiveness

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs
open Percolator.Verify.Liveness Percolator.Verify.MainnetFacts

private theorem svmPfl_eq_of_mem_eq {fData : Ptr} {s s' : SvmState}
    (hf : PflPtrValid fData) (hEq : ∀ x, inSpan fData PflOff.size x → s'.mem x = s.mem x) :
    (∀ mktKey sd, svmPflSum mktKey sd fData s' = svmPflSum mktKey sd fData s) ∧
    (∀ mktKey, svmPflCount mktKey fData s' = svmPflCount mktKey fData s) ∧
    (∀ mktKey, SvmPflMktCoherent mktKey fData s → SvmPflMktCoherent mktKey fData s') := by
  have hFields : ∀ j : Nat, j < 8 →
      let lp := Program.legPtrAt fData (UInt64.ofNat j)
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      readPubkey s' (lp + LegOff.market) = readPubkey s (lp + LegOff.market) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) := fun j hj => by
    have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
    have hLpV := legPtrAt_spanValid hf hjU
    have h1n : (1 : UInt64).toNat = 1 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
    have hAct0 : LegOff.active.toNat = 0 := rfl; have hSd1 : LegOff.side.toNat = 1 := rfl
    have hL2 : (Program.legPtrAt fData (UInt64.ofNat j)).toNat + 104 < 2 ^ 64 := by have := hLpV.2; rw [hStr] at this; exact this
    refine ⟨hEq _ (legPtrAt_inSpan_pfl hf hjU (hLpV.inSpan_sub (w := 1) (by decide) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1n]; omega⟩)),
      hEq _ (legPtrAt_inSpan_pfl hf hjU (hLpV.inSpan_sub (w := 1) (by decide) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1n]; omega⟩)),
      readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
        (fun x hx => hEq x (legPtrAt_inSpan_pfl hf hjU (hLpV.inSpan_sub (by decide) hx))),
      readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
        (fun x hx => hEq x (legPtrAt_inSpan_pfl hf hjU (hLpV.inSpan_sub (by decide) hx)))⟩
  refine ⟨fun mktKey sd => sumN_congr _ _ 8 fun j hj => by obtain ⟨h1, h2, h3, h4⟩ := hFields j hj; unfold svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4],
          fun mktKey => countN_congr _ _ 8 fun j hj => by obtain ⟨h1, h2, h3, h4⟩ := hFields j hj; unfold svmLegOpen; dsimp only; rw [h1, h2, h3, h4],
          fun mktKey hC j hj hAct hMkt => by obtain ⟨h1, h2, h3, h4⟩ := hFields j hj; rw [h2, h4]; exact hC j hj (by rwa [← h1]) (by rwa [← h3])⟩

/-! #### Section 5.3.4: `Op 12` (`Program.handleLiquidate`) Preservation of `ChainMktSideRawSumInv` -/

private def cpiExecTransferCheckedBodyC (tokProg : AccountView) (accs4Ptr : Ptr)
    (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  let source ← loadU64 accs4Ptr 0; let mint ← loadU64 accs4Ptr 8
  let dest ← loadU64 accs4Ptr 16; let auth ← loadU64 accs4Ptr 24
  let buf ← stackAlloc 344; let metas := buf + 40; let infos := buf + 104; let data := buf + 328
  storeU8 data 0 12; storeU64 data 1 amount; storeU8 data 9 decimals
  CPI.writeMeta metas source 1 0; CPI.writeMeta (metas + 16) mint 0 0
  CPI.writeMeta (metas + 32) dest 1 0; CPI.writeMeta (metas + 48) auth 0 1
  CPI.writeAccountInfo infos source; CPI.writeAccountInfo (infos + 56) mint
  CPI.writeAccountInfo (infos + 112) dest; CPI.writeAccountInfo (infos + 168) auth
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let rc ← sysInvokeSignedC buf infos 4 signersPtr (if signersPtr == 0 then 0 else 1)
  SolanaM.require (rc == 0) rc

private theorem tokenTransferCheckedSigned_eq_bodyC
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) :
    CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump =
    (do let sbuf ← stackAlloc 104
        storeU64 sbuf 0 src; storeU64 sbuf 8 mint; storeU64 sbuf 16 dst; storeU64 sbuf 24 pda
        let seedBuf := sbuf + 32; let seedsArr := sbuf + 40; let signersArr := sbuf + 88
        storeU32 seedBuf 0 tagU32; storeU8 seedBuf 4 bump
        storeU64 seedsArr 0 seedBuf; storeU64 seedsArr 8 4; storeU64 seedsArr 16 keySeedPtr
        storeU64 seedsArr 24 32; storeU64 seedsArr 32 (seedBuf + 4); storeU64 seedsArr 40 1
        storeU64 signersArr 0 seedsArr; storeU64 signersArr 8 3
        cpiExecTransferCheckedBodyC tokProg sbuf amt dec signersArr) := rfl

private theorem sbuf104_perc_spec
    {src mint dst pda keySeedPtr sbuf : Ptr} {tagU32 : UInt32} {bump : UInt8}
    {s s' : SvmState} {k : SolanaM Unit} (hNW : sbuf.toNat + 104 < 2 ^ 64)
    (hOk : (do
      storeU64 sbuf 0 src; storeU64 sbuf 8 mint; storeU64 sbuf 16 dst; storeU64 sbuf 24 pda
      storeU32 (sbuf + 32) 0 tagU32; storeU8 (sbuf + 32) 4 bump
      storeU64 (sbuf + 40) 0 (sbuf + 32); storeU64 (sbuf + 40) 8 4
      storeU64 (sbuf + 40) 16 keySeedPtr; storeU64 (sbuf + 40) 24 32
      storeU64 (sbuf + 40) 32 (sbuf + 32 + 4); storeU64 (sbuf + 40) 40 1
      storeU64 (sbuf + 88) 0 (sbuf + 40); storeU64 (sbuf + 88) 8 3; k) s = .ok () s') :
    ∃ st, st.stackSp = s.stackSp ∧ st.cpiHandler = s.cpiHandler ∧ st.callerProgramId = s.callerProgramId ∧
      st.txDataAllocated = s.txDataAllocated ∧
      st.readU64 sbuf = src ∧ st.readU64 (sbuf + 8) = mint ∧
      st.readU64 (sbuf + 16) = dst ∧ st.readU64 (sbuf + 24) = pda ∧
      (∀ x : UInt64, ¬ inSpanNat sbuf 104 x → st.mem x = s.mem x) ∧ k st = .ok () s' := by
  have hO : ∀ c : UInt64, c.toNat ≤ 104 → (sbuf + c).toNat = sbuf.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s1, h1, hOk⟩; rw [storeU64_ok_iff] at h1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s2, h2, hOk⟩; rw [storeU64_ok_iff] at h2
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s3, h3, hOk⟩; rw [storeU64_ok_iff] at h3
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s4, h4, hOk⟩; rw [storeU64_ok_iff] at h4
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s5, h5, hOk⟩; rw [storeU32_ok_iff] at h5
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s6, h6, hOk⟩; rw [storeU8_ok_iff] at h6
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s7, h7, hOk⟩; rw [storeU64_ok_iff] at h7
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s8, h8, hOk⟩; rw [storeU64_ok_iff] at h8
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s9, h9, hOk⟩; rw [storeU64_ok_iff] at h9
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s10, h10, hOk⟩; rw [storeU64_ok_iff] at h10
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s11, h11, hOk⟩; rw [storeU64_ok_iff] at h11
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s12, h12, hOk⟩; rw [storeU64_ok_iff] at h12
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s13, h13, hOk⟩; rw [storeU64_ok_iff] at h13
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st, h14, hK⟩; rw [storeU64_ok_iff] at h14
  simp only [u64_add_0, u64_add_assoc, show (32 : UInt64) + 4 = 36 from rfl, show (40 : UInt64) + 8 = 48 from rfl,
    show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 24 = 64 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
    show (40 : UInt64) + 40 = 80 from rfl, show (88 : UInt64) + 8 = 96 from rfl] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have hM : ∀ (st0 : SvmState) (q v x : UInt64), q.toNat + 8 ≤ 104 → (x.toNat < sbuf.toNat + q.toNat ∨ sbuf.toNat + q.toNat + 8 ≤ x.toNat) →
      (st0.writeU64 (sbuf + q) v).mem x = st0.mem x := fun st0 q v x hq hx =>
    mem_writeU64_outside_span st0 _ x v (by rw [hO q (by omega)]; omega) fun hin => by
      unfold inSpan at hin; rw [hO q (by omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega
  have hD : ∀ (st0 : SvmState) (p q v : UInt64), p.toNat + 8 ≤ 104 → q.toNat + 8 ≤ 104 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → (st0.writeU64 (sbuf + q) v).readU64 (sbuf + p) = st0.readU64 (sbuf + p) :=
    fun st0 p q v hp hq hd => readU64_eq_of_memEqRange (by rw [hO p (by omega)]; omega) fun x hx =>
      hM st0 q v x hq (by unfold inSpan at hx; rw [hO p (by omega)] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hOut : ∀ (st0 : SvmState) (q v x : UInt64), q.toNat + 8 ≤ 104 → ¬ inSpanNat sbuf 104 x → (st0.writeU64 (sbuf + q) v).mem x = st0.mem x :=
    fun st0 q v x hq hx => hM st0 q v x hq (by unfold inSpanNat at hx; omega)
  have hS6_st : ∀ x : UInt64, x.toNat < sbuf.toNat + 40 → st.mem x = s6.mem x := fun x hx => by
    rw [h14, hM _ 96 _ x (by decide) (Or.inl (by have : (96 : UInt64).toNat = 96 := rfl; omega)),
        h13, hM _ 88 _ x (by decide) (Or.inl (by have : (88 : UInt64).toNat = 88 := rfl; omega)),
        h12, hM _ 80 _ x (by decide) (Or.inl (by have : (80 : UInt64).toNat = 80 := rfl; omega)),
        h11, hM _ 72 _ x (by decide) (Or.inl (by have : (72 : UInt64).toNat = 72 := rfl; omega)),
        h10, hM _ 64 _ x (by decide) (Or.inl (by have : (64 : UInt64).toNat = 64 := rfl; omega)),
        h9, hM _ 56 _ x (by decide) (Or.inl (by have : (56 : UInt64).toNat = 56 := rfl; omega)),
        h8, hM _ 48 _ x (by decide) (Or.inl (by have : (48 : UInt64).toNat = 48 := rfl; omega)),
        h7, hM _ 40 _ x (by decide) (Or.inl (by have : (40 : UInt64).toNat = 40 := rfl; omega))]
  have hS4_r64 : ∀ p : UInt64, p.toNat + 8 ≤ 32 → st.readU64 (sbuf + p) = s4.readU64 (sbuf + p) := fun p hp =>
    readU64_eq_of_memEqRange (by rw [hO p (by omega)]; omega) fun x hx => by
      unfold inSpan at hx; rw [hO p (by omega)] at hx; have : (8 : UInt64).toNat = 8 := rfl
      rw [hS6_st x (by omega), h6, mem_writeU8_ne _ _ x _ (fun heq => by subst heq; rw [hO 36 (by decide)] at hx; have : (36 : UInt64).toNat = 36 := rfl; omega),
          h5, mem_writeU32_outside _ _ x _ (by rw [hO 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega)
            (fun hin => by unfold inSpan at hin; rw [hO 32 (by decide)] at hin; have : (32 : UInt64).toNat = 32 := rfl; omega)]
  refine ⟨st,
    by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [show sbuf = sbuf + 0 from (u64_add_0 sbuf).symm, hS4_r64 0 (by decide), h4, hD _ 0 24 _ (by decide) (by decide) (by decide), h3, hD _ 0 16 _ (by decide) (by decide) (by decide), h2, hD _ 0 8 _ (by decide) (by decide) (by decide), u64_add_0, h1, SvmState.readU64_writeU64_same],
    by rw [hS4_r64 8 (by decide), h4, hD _ 8 24 _ (by decide) (by decide) (by decide), h3, hD _ 8 16 _ (by decide) (by decide) (by decide), h2, SvmState.readU64_writeU64_same],
    by rw [hS4_r64 16 (by decide), h4, hD _ 16 24 _ (by decide) (by decide) (by decide), h3, SvmState.readU64_writeU64_same],
    by rw [hS4_r64 24 (by decide), h4, SvmState.readU64_writeU64_same],
    fun x hx => by
      rw [h14, hOut _ 96 _ x (by decide) hx, h13, hOut _ 88 _ x (by decide) hx, h12, hOut _ 80 _ x (by decide) hx,
          h11, hOut _ 72 _ x (by decide) hx, h10, hOut _ 64 _ x (by decide) hx, h9, hOut _ 56 _ x (by decide) hx,
          h8, hOut _ 48 _ x (by decide) hx, h7, hOut _ 40 _ x (by decide) hx,
          h6, mem_writeU8_ne _ _ x _ (fun heq => hx ⟨by rw [heq, hO 36 (by decide)]; have : (36 : UInt64).toNat = 36 := rfl; omega,
                                                     by rw [heq, hO 36 (by decide)]; have : (36 : UInt64).toNat = 36 := rfl; omega⟩),
          h5, mem_writeU32_outside _ _ x _ (by rw [hO 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega)
            (fun hin => hx ⟨by unfold inSpan at hin; rw [hO 32 (by decide)] at hin; omega,
                            by unfold inSpan at hin; rw [hO 32 (by decide)] at hin; have : (4 : UInt64).toNat = 4 := rfl; have : (32 : UInt64).toNat = 32 := rfl; omega⟩),
          h4, hOut _ 24 _ x (by decide) hx, h3, hOut _ 16 _ x (by decide) hx, h2, hOut _ 8 _ x (by decide) hx,
          h1, mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => hx ⟨hin.1, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)],
    hK⟩

private theorem tokenTransferCheckedSigned_perc_frame
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hCpiEq : s.cpiHandler = hCpi)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTok : accKey s tokProg = splTokenProgId)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + (s.readU64 (dst + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 ≤ 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    s'.stackSp = s.stackSp - 448 ∧
    s'.cpiHandler = s.cpiHandler ∧
    accOwner s src = splTokenProgId ∧
    accOwner s dst = splTokenProgId ∧
    s.readU64 (src + ABI.accDataLenOffset) = 165 ∧
    s.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
      s'.mem x = s.mem x) := by
  rw [tokenTransferCheckedSigned_eq_bodyC] at hOk
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have h344 : (344 : UInt64).toNat = 344 := rfl
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨sbuf, sA, hAl1, hOk⟩
  rw [stackAlloc_ok_iff, show ((104 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 104 by decide] at hAl1
  rcases hAl1 with ⟨rfl, rfl⟩
  let sbuf : Ptr := s.stackSp - 104
  have hSbufN : sbuf.toNat = s.stackSp.toNat - 104 := u64_sub_toNat_noWrap (by omega)
  obtain ⟨sSbuf, hSpSb, hCpiSb, _, _, hR0, hR8, hR16, hR24, hSbOut, hExec⟩ :=
    sbuf104_perc_spec (by change sbuf.toNat + 104 < 2 ^ 64; omega) hOk
  unfold cpiExecTransferCheckedBodyC at hExec
  have hExec := bind_loadU64_ok hExec; have hExec := bind_loadU64_ok hExec
  have hExec := bind_loadU64_ok hExec; have hExec := bind_loadU64_ok hExec
  rw [u64_add_0, hR0, hR8, hR16, hR24] at hExec
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨buf, sB, hAl2, hExec⟩
  rw [stackAlloc_ok_iff, show ((344 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 344 by decide] at hAl2
  rcases hAl2 with ⟨rfl, rfl⟩
  let buf : Ptr := sSbuf.stackSp - 344
  have hBufN : buf.toNat = sbuf.toNat - 344 := by
    change (sSbuf.stackSp - 344).toNat = sbuf.toNat - 344
    rw [hSpSb]; change (sbuf - 344).toNat = sbuf.toNat - 344
    exact u64_sub_toNat_noWrap (by omega)
  have hBufO : ∀ c : UInt64, c.toNat ≤ 344 → (buf + c).toNat = buf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have hBufOffLt : ∀ c : UInt64, ∀ len : Nat, c.toNat + len ≤ 344 → (buf + c).toNat + len ≤ 2 ^ 64 :=
    fun c len hcl => by rw [hBufO c (by omega)]; omega
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sD0, hD0, hExec⟩; rw [storeU8_ok_iff] at hD0
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sD1, hD1, hExec⟩; rw [storeU64_ok_iff] at hD1
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sD2, hD2, hExec⟩; rw [storeU8_ok_iff] at hD2
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sM0, hM0, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sM1, hM1, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sM2, hM2, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sM3, hM3, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sI0, hI0, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sI1, hI1, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sI2, hI2, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sI3, hI3, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sMid, hIx, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨rc, sPost', hSys, hReq⟩
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRc0, rfl⟩; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
  simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
    show (40 : UInt64) + 48 = 88 from rfl, show (104 : UInt64) + 56 = 160 from rfl,
    show (104 : UInt64) + 112 = 216 from rfl, show (104 : UInt64) + 168 = 272 from rfl] at hM1 hM2 hM3 hI1 hI2 hI3
  have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (hBufOffLt 40 16 (by decide)) hM0
  have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (hBufOffLt 56 16 (by decide)) hM1
  have hS_M2 := writeMeta_ok_spec _ _ _ _ _ _ (hBufOffLt 72 16 (by decide)) hM2
  have hS_M3 := writeMeta_ok_spec _ _ _ _ _ _ (hBufOffLt 88 16 (by decide)) hM3
  have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (hBufOffLt 104 56 (by decide)) hI0
  have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (hBufOffLt 160 56 (by decide)) hI1
  have hS_I2 := writeAccountInfo_ok_spec _ _ _ _ (hBufOffLt 216 56 (by decide)) hI2
  have hS_I3 := writeAccountInfo_ok_spec _ _ _ _ (hBufOffLt 272 56 (by decide)) hI3
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by change buf.toNat + 40 ≤ 2 ^ 64; omega) hIx
  have hBufEqS : sSbuf.stackSp - 344 = buf := rfl
  have h328 : (buf + 328).toNat = buf.toNat + 328 := hBufO 328 (by decide)
  have h329 : (buf + 328 + 1).toNat = buf.toNat + 329 := by
    have h1n : (1 : UInt64).toNat = 1 := rfl
    rw [u64_add_toNat_noWrap (by omega), h328, h1n]
  have h337 : (buf + 328 + 9).toNat = buf.toNat + 337 := by
    have h9n : (9 : UInt64).toNat = 9 := rfl
    rw [u64_add_toNat_noWrap (by omega), h328, h9n]
  have hWData : ∀ x, ¬ inSpanNat (buf + 328) 10 x → sD2.mem x = sSbuf.mem x := fun x hx => by
    rw [hD2, hD1, hD0, u64_add_0, hBufEqS]
    rw [mem_writeU8_ne _ _ x _ (fun h => hx (by
          have hxn := congrArg UInt64.toNat h; rw [h337] at hxn; unfold inSpanNat; rw [h328]; exact ⟨by omega, by omega⟩)),
        mem_writeU64_outside_span _ _ x _ (by have h8n : (8 : UInt64).toNat = 8 := rfl; rw [h329]; omega)
          (fun hin => hx (by
            unfold inSpan at hin; have h1 := hin.1; have h2 := hin.2; have h8n : (8 : UInt64).toNat = 8 := rfl
            rw [h329] at h1 h2; unfold inSpanNat; rw [h328]; exact ⟨by omega, by omega⟩)),
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by rw [h]; exact Nat.le_refl _,
          by rw [h]; change (buf + 328).toNat < (buf + 328).toNat + 10; omega⟩)]
  have hSub : ∀ (c : UInt64) (len : Nat) (x : UInt64), c.toNat + len ≤ 344 → ¬ inSpanNat buf 344 x → ¬ inSpanNat (buf + c) len x :=
    fun c len x hcl hx hin => hx ⟨by have := hin.1; rw [hBufO c (by omega)] at this; omega,
                                  by have := hin.2; rw [hBufO c (by omega)] at this; omega⟩
  have hMidOutBuf : ∀ x, ¬ inSpanNat buf 344 x → sMid.mem x = sSbuf.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin; change buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 40 at hin; omega⟩),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hSub 272 51 x (by decide) hx), hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hSub 216 51 x (by decide) hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hSub 160 51 x (by decide) hx), hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hSub 104 51 x (by decide) hx),
        hS_M3.2.2.2.2.2.2.2 x (hSub 88 10 x (by decide) hx), hS_M2.2.2.2.2.2.2.2 x (hSub 72 10 x (by decide) hx),
        hS_M1.2.2.2.2.2.2.2 x (hSub 56 10 x (by decide) hx), hS_M0.2.2.2.2.2.2.2 x (hSub 40 10 x (by decide) hx),
        hWData x (hSub 328 10 x (by decide) hx)]
  have hMidOutAcc : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx =>
    (hMidOutBuf x (fun hin => by unfold inSpanNat at hin; omega)).trans (hSbOut x (fun hin => by unfold inSpanNat at hin; change _ ≤ _ ∧ _ < sbuf.toNat + 104 at hin; omega))
  have hRSub : ∀ (c1 : UInt64) (l1 : Nat) (c2 : UInt64) (l2 : Nat), c1.toNat + l1 ≤ 344 → c2.toNat + l2 ≤ 344 →
      (c1.toNat + l1 ≤ c2.toNat ∨ c2.toNat + l2 ≤ c1.toNat) → ∀ x, inSpanNat (buf + c1) l1 x → ¬ inSpanNat (buf + c2) l2 x :=
    fun c1 l1 c2 l2 h1 h2 hd x hx hin => by
      unfold inSpanNat at hx hin; rw [hBufO c1 (by omega)] at hx; rw [hBufO c2 (by omega)] at hin; omega
  have hDataEq : ∀ x, inSpanNat (buf + 328) 10 x → sMid.mem x = sD2.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; change _ ≤ _ ∧ _ < buf.toNat + 40 at hin; omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 272 51 (by decide) (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 216 51 (by decide) (by decide) (by decide) x hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 160 51 (by decide) (by decide) (by decide) x hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 104 51 (by decide) (by decide) (by decide) x hx),
        hS_M3.2.2.2.2.2.2.2 x (hRSub 328 10 88 10 (by decide) (by decide) (by decide) x hx),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 328 10 72 10 (by decide) (by decide) (by decide) x hx),
        hS_M1.2.2.2.2.2.2.2 x (hRSub 328 10 56 10 (by decide) (by decide) (by decide) x hx),
        hS_M0.2.2.2.2.2.2.2 x (hRSub 328 10 40 10 (by decide) (by decide) (by decide) x hx)]
  have hOp12 : sMid.mem (buf + 328) = 12 := by
    rw [hDataEq _ ⟨Nat.le_refl _, by omega⟩, hD2, hD1, hD0, u64_add_0, hBufEqS]
    rw [mem_writeU8_ne _ _ _ _ (fun h => by have := congrArg UInt64.toNat h; rw [h328, h337] at this; omega),
        mem_writeU64_outside_span _ _ _ _ (by have h8n : (8 : UInt64).toNat = 8 := rfl; rw [h329]; omega)
          (fun hin => by unfold inSpan at hin; have h8n : (8 : UInt64).toNat = 8 := rfl; rw [h329, h328] at hin; omega),
        mem_writeU8_same]
  have hDecInfo : ∀ (ptr : Ptr) (sI : SvmState) (acc : AccountView) (sPrev : SvmState),
      ptr.toNat + 51 < 2 ^ 64 → (∀ x, inSpanNat ptr 51 x → sMid.mem x = sI.mem x) →
      sI.readU64 ptr = AccountView.keyPtr acc → sI.readU64 (ptr + 8) = acc + ABI.accLamportsOffset →
      sI.readU64 (ptr + 16) = sPrev.readU64 (acc + ABI.accDataLenOffset) →
      sI.readU64 (ptr + 24) = AccountView.dataPtr acc → sI.readU64 (ptr + 32) = AccountView.ownerPtr acc →
      sI.mem (ptr + 48) = sPrev.mem (acc + ABI.accIsSignerOffset) →
      sI.mem (ptr + 49) = sPrev.mem (acc + ABI.accIsWritableOffset) →
      ({ infoPtr := ptr, keyPtr := memReadU64 sMid.mem ptr, lamportsPtr := memReadU64 sMid.mem (ptr + 8),
         dataLen := memReadU64 sMid.mem (ptr + 16), dataPtr := memReadU64 sMid.mem (ptr + 24),
         ownerPtr := memReadU64 sMid.mem (ptr + 32), isSigner := sMid.mem (ptr + 48) != 0,
         isWritable := sMid.mem (ptr + 49) != 0 } : CpiAccountInfo) =
      { infoPtr := ptr, keyPtr := AccountView.keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
        dataLen := sPrev.readU64 (acc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr acc,
        ownerPtr := AccountView.ownerPtr acc, isSigner := sPrev.mem (acc + ABI.accIsSignerOffset) != 0,
        isWritable := sPrev.mem (acc + ABI.accIsWritableOffset) != 0 } := by
    intro ptr sI acc sPrev hNW hEq h0 h1 h2 h3 h4 h5 h6
    have hR64 : ∀ off : UInt64, off.toNat + 8 ≤ 51 → memReadU64 sMid.mem (ptr + off) = sI.readU64 (ptr + off) := fun off ho => by
      have hO := u64_add_toNat_noWrap (a := ptr) (b := off) (by omega); rw [memReadU64_eq_readU64]
      exact readU64_eq_of_memEqRange (by omega) fun x hx =>
        hEq x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega⟩
    have hR8 : ∀ off : UInt64, off.toNat < 51 → sMid.mem (ptr + off) = sI.mem (ptr + off) := fun off ho =>
      hEq _ ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega, by rw [u64_add_toNat_noWrap (by omega)]; omega⟩
    rw [show memReadU64 sMid.mem ptr = sI.readU64 ptr from by simpa [u64_add_0] using hR64 0 (by decide),
        hR64 8 (by decide), hR64 16 (by decide), hR64 24 (by decide), hR64 32 (by decide),
        hR8 48 (by decide), hR8 49 (by decide), h0, h1, h2, h3, h4, h5, h6]
  have hInfo0 := hDecInfo (buf + 104) sI0 src sM3 (by rw [hBufO 104 (by decide)]; have : (104 : UInt64).toNat = 104 := rfl; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufO 104 (by decide)] at hx; change _ ≤ _ ∧ _ < buf.toNat + 40 at hin; have : (104 : UInt64).toNat = 104 := rfl; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 272 51 (by decide) (by decide) (by decide) x hx),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 216 51 (by decide) (by decide) (by decide) x hx),
      hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 160 51 (by decide) (by decide) (by decide) x hx)])
    hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.2.1
    hS_I0.2.2.2.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.2.2.2.1
  have hInfo1 := hDecInfo (buf + 160) sI1 mint sI0 (by rw [hBufO 160 (by decide)]; have : (160 : UInt64).toNat = 160 := rfl; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufO 160 (by decide)] at hx; change _ ≤ _ ∧ _ < buf.toNat + 40 at hin; have : (160 : UInt64).toNat = 160 := rfl; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 160 51 272 51 (by decide) (by decide) (by decide) x hx),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 160 51 216 51 (by decide) (by decide) (by decide) x hx)])
    hS_I1.2.2.2.2.1 hS_I1.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.2.1
    hS_I1.2.2.2.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.2.2.2.1
  have hInfo2 := hDecInfo (buf + 216) sI2 dst sI1 (by rw [hBufO 216 (by decide)]; have : (216 : UInt64).toNat = 216 := rfl; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufO 216 (by decide)] at hx; change _ ≤ _ ∧ _ < buf.toNat + 40 at hin; have : (216 : UInt64).toNat = 216 := rfl; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 216 51 272 51 (by decide) (by decide) (by decide) x hx)])
    hS_I2.2.2.2.2.1 hS_I2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.2.2.1
    hS_I2.2.2.2.2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.2.2.2.2.1
  have hInfo3 := hDecInfo (buf + 272) sI3 pda sI2 (by rw [hBufO 272 (by decide)]; have : (272 : UInt64).toNat = 272 := rfl; omega)
    (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufO 272 (by decide)] at hx; change _ ≤ _ ∧ _ < buf.toNat + 40 at hin; have : (272 : UInt64).toNat = 272 := rfl; omega))
    hS_I3.2.2.2.2.1 hS_I3.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.2.1
    hS_I3.2.2.2.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.2.2.2.1
  have hMidCpi : sMid.cpiHandler = hCpi := by
    rw [hS_Ix.2.1, hS_I3.2.1, hS_I2.2.1, hS_I1.2.1, hS_I0.2.1, hS_M3.2.1, hS_M2.2.1, hS_M1.2.1, hS_M0.2.1, hD2, hD1, hD0]; exact hCpiSb.trans hCpiEq
  have hSgNe0 : sbuf + 88 ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    have h88n : (88 : UInt64).toNat = 88 := rfl
    have hO88 : (sbuf + 88).toNat = sbuf.toNat + 88 := by rw [u64_add_toNat_noWrap (by omega), h88n]
    change (sbuf + 88).toNat = 0 at this
    rw [hO88] at this; omega
  have hSLen : (if sbuf + 88 == 0 then (0 : UInt64) else 1) = 1 := by simp [beq_false_of_ne hSgNe0]
  rw [hSLen] at hSys
  obtain ⟨_, _, _, proposedMem, hHandCall, hSpPost, hHandPost, _, _, hMemPost⟩ :=
    sysInvokeSignedC_ok0_elim buf (buf + 104) 4 (sbuf + 88) 1 sMid s' hSys
  let inv := decodeCpiInvocation sMid.mem buf (buf + 104) 4 (sbuf + 88) 1 sMid.callerProgramId sMid.txDataAllocated
  have hInvInfos : inv.infos = [
      ({ infoPtr := buf + 104, keyPtr := AccountView.keyPtr src, lamportsPtr := src + ABI.accLamportsOffset,
         dataLen := sM3.readU64 (src + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr src,
         ownerPtr := AccountView.ownerPtr src, isSigner := sM3.mem (src + ABI.accIsSignerOffset) != 0,
         isWritable := sM3.mem (src + ABI.accIsWritableOffset) != 0 } : CpiAccountInfo),
      { infoPtr := buf + 160, keyPtr := AccountView.keyPtr mint, lamportsPtr := mint + ABI.accLamportsOffset,
        dataLen := sI0.readU64 (mint + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr mint,
        ownerPtr := AccountView.ownerPtr mint, isSigner := sI0.mem (mint + ABI.accIsSignerOffset) != 0,
        isWritable := sI0.mem (mint + ABI.accIsWritableOffset) != 0 },
      { infoPtr := buf + 216, keyPtr := AccountView.keyPtr dst, lamportsPtr := dst + ABI.accLamportsOffset,
        dataLen := sI1.readU64 (dst + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr dst,
        ownerPtr := AccountView.ownerPtr dst, isSigner := sI1.mem (dst + ABI.accIsSignerOffset) != 0,
        isWritable := sI1.mem (dst + ABI.accIsWritableOffset) != 0 },
      { infoPtr := buf + 272, keyPtr := AccountView.keyPtr pda, lamportsPtr := pda + ABI.accLamportsOffset,
        dataLen := sI2.readU64 (pda + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr pda,
        ownerPtr := AccountView.ownerPtr pda, isSigner := sI2.mem (pda + ABI.accIsSignerOffset) != 0,
        isWritable := sI2.mem (pda + ABI.accIsWritableOffset) != 0 }] := by
    show decodeCpiInfos sMid.mem (buf + 104) 4 = _
    unfold decodeCpiInfos; rw [hInfo0, show buf + 104 + 56 = buf + 160 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo1, show buf + 160 + 56 = buf + 216 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo2, show buf + 216 + 56 = buf + 272 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo3]; rfl
  have hPkAcc : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey sMid p = readPubkey s p :=
    fun p h1 h2 => readPubkey_eq_of_memEqRange h2 fun x hx => hMidOutAcc x (by unfold inSpan at hx; omega)
  have hProgSpl : isSplTokenV1Inv sMid.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey sMid inv, show inv.progKeyPtr = AccountView.keyPtr tokProg from hS_Ix.2.2.2.2.1]
    have hK := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    exact (hPkAcc _ (by omega) (by omega)).trans hTok
  have hDefOk : defaultCpiHandler sMid.mem inv = (0, proposedMem) := by
    rw [hMidCpi] at hHandCall; exact (hPol.1 sMid.mem inv (Or.inl hProgSpl)).symm.trans hHandCall
  have hTC := defaultCpiHandler_splTransferChecked_ok sMid.mem proposedMem inv _ _ _ _ []
    hProgSpl (by rw [show inv.dataLen = 10 from hS_Ix.2.2.2.2.2.2.2.2.1]; decide)
    (by rw [show inv.dataPtr = buf + 328 from hS_Ix.2.2.2.2.2.2.2.1]; exact hOp12)
    hInvInfos hDefOk
  rcases hTC with ⟨_, _, _, hSrcOwn, _, hDstOwn, hSrcLen165, hDstLen165, _⟩
  have hStepAcc : ∀ (st1 st2 : SvmState) (c : UInt64) (len : Nat), c.toNat + len ≤ 344 →
      (∀ x, ¬ inSpanNat (buf + c) len x → st2.mem x = st1.mem x) →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st1.mem x = s.mem x) →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st2.mem x = s.mem x) := fun st1 st2 c len hcl h1 h2 x hx => by
    rw [h1 x fun hin => by unfold inSpanNat at hin; rw [hBufO c (by omega)] at hin; omega]; exact h2 x hx
  have hAccD2 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sD2.mem x = s.mem x := fun x hx =>
    (hWData x (fun hin => by unfold inSpanNat at hin; omega)).trans (hSbOut x (fun hin => by unfold inSpanNat at hin; change _ ≤ _ ∧ _ < sbuf.toNat + 104 at hin; omega))
  have hAccM3 := hStepAcc _ _ 88 10 (by decide) hS_M3.2.2.2.2.2.2.2 (hStepAcc _ _ 72 10 (by decide) hS_M2.2.2.2.2.2.2.2
    (hStepAcc _ _ 56 10 (by decide) hS_M1.2.2.2.2.2.2.2 (hStepAcc _ _ 40 10 (by decide) hS_M0.2.2.2.2.2.2.2 hAccD2)))
  have hAccI0 := hStepAcc _ _ 104 51 (by decide) hS_I0.2.2.2.2.2.2.2.2.2.2.2 hAccM3
  have hAccI1 := hStepAcc _ _ 160 51 (by decide) hS_I1.2.2.2.2.2.2.2.2.2.2.2 hAccI0
  have hSrcLenPre : s.readU64 (src + ABI.accDataLenOffset) = 165 := by
    have h80 : (src + ABI.accDataLenOffset).toNat = src.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    have hEq := readU64_eq_of_memEqRange (by rw [h80]; omega) fun x hx => hAccM3 x (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
    exact hEq.symm.trans hSrcLen165
  have hDstLenPre : s.readU64 (dst + ABI.accDataLenOffset) = 165 := by
    have h80 : (dst + ABI.accDataLenOffset).toNat = dst.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    have hEq := readU64_eq_of_memEqRange (by rw [h80]; omega) fun x hx => hAccI1 x (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
    exact hEq.symm.trans hDstLen165
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hSrc165 : src.toNat + 88 + 165 < 2 ^ 64 := by have := hSrcOk.2; rwa [hSrcLenPre, h165] at this
  have hDst165 : dst.toNat + 88 + 165 < 2 ^ 64 := by have := hDstOk.2; rwa [hDstLenPre, h165] at this
  have hSrcD := dataPtr_toNat_of_lt (a := src) (by omega)
  have hDstD := dataPtr_toNat_of_lt (a := dst) (by omega)
  have hS64 : (AccountView.dataPtr src + 64).toNat + 65 ≤ 2 ^ 64 := by
    have h64 : (64 : UInt64).toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega), h64, hSrcD]; omega
  have hD64 : (AccountView.dataPtr dst + 64).toNat + 8 ≤ 2 ^ 64 := by
    have h64 : (64 : UInt64).toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega), h64, hDstD]; omega
  have hSLam : (src + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by omega), h72]; omega
  have hDLam : (dst + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by omega), h72]; omega
  have hGF := defaultCpiHandler_splTransferChecked_general_frame sMid.mem proposedMem inv _ _ _ _ []
    hProgSpl (by rw [show inv.dataLen = 10 from hS_Ix.2.2.2.2.2.2.2.2.1]; decide)
    (by rw [show inv.dataPtr = buf + 328 from hS_Ix.2.2.2.2.2.2.2.1]; exact hOp12)
    hInvInfos hDefOk hS64 hD64 hSLam hDLam
  have hSpS' : s'.stackSp = s.stackSp - 448 := by
    rw [hSpPost, show sMid.stackSp = buf from by rw [hS_Ix.1, hS_I3.1, hS_I2.1, hS_I1.1, hS_I0.1, hS_M3.1, hS_M2.1, hS_M1.1, hS_M0.1, hD2, hD1, hD0]; rfl]
    apply UInt64.toNat_inj.mp
    have h448 : (448 : UInt64).toNat = 448 := rfl
    rw [hBufN, hSbufN, u64_sub_toNat_noWrap (by omega), h448]; omega
  have hCpiS' : s'.cpiHandler = s.cpiHandler := by rw [hHandPost, hMidCpi, hCpiEq]
  have hSrcOwnEq : accOwner s src = splTokenProgId := by
    have h1 : accOwner sMid src = accKey sMid tokProg := by
      unfold accOwner accKey; rw [← show inv.progKeyPtr = AccountView.keyPtr tokProg from hS_Ix.2.2.2.2.1]
      exact (memEq32_iff_readPubkey sMid _ _).mp hSrcOwn
    have hOS := ownerPtr_toNat_of_lt (a := src) (by omega); have hKT := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    unfold accOwner accKey at h1; rw [hPkAcc _ (by omega) (by omega), hPkAcc _ (by omega) (by omega)] at h1; exact h1.trans hTok
  have hDstOwnEq : accOwner s dst = splTokenProgId := by
    have h1 : accOwner sMid dst = accKey sMid tokProg := by
      unfold accOwner accKey; rw [← show inv.progKeyPtr = AccountView.keyPtr tokProg from hS_Ix.2.2.2.2.1]
      exact (memEq32_iff_readPubkey sMid _ _).mp hDstOwn
    have hOD := ownerPtr_toNat_of_lt (a := dst) (by omega); have hKT := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    unfold accOwner accKey at h1; rw [hPkAcc _ (by omega) (by omega), hPkAcc _ (by omega) (by omega)] at h1; exact h1.trans hTok
  refine ⟨hSpS', hCpiS', hSrcOwnEq, hDstOwnEq, hSrcLenPre, hDstLenPre, fun x hx h1 h2 h3 h4 => ?_⟩
  rw [hMemPost x]; split
  · rw [hGF.2.2 x h1 h2 h3 h4]; exact hMidOutAcc x hx
  · exact hMidOutAcc x hx

private theorem closeSingleLegSide_winddown_spec
    {mData oiOff rawOff adlOff rawB : UInt64} {s s' : SvmState}
    (hm : MktPtrValid mData)
    (hOiFit : oiOff.toNat + 8 ≤ MktOff.size.toNat)
    (hRawFit : rawOff.toNat + 8 ≤ MktOff.size.toNat)
    (hAdlFit : adlOff.toNat + 8 ≤ MktOff.size.toNat)
    (hDisjOR : oiOff.toNat + 8 ≤ rawOff.toNat ∨ rawOff.toNat + 8 ≤ oiOff.toNat)
    (hDisjOA : oiOff.toNat + 8 ≤ adlOff.toNat ∨ adlOff.toNat + 8 ≤ oiOff.toNat)
    (hDisjRA : rawOff.toNat + 8 ≤ adlOff.toNat ∨ adlOff.toNat + 8 ≤ rawOff.toNat)
    (hSp : StackRoom s 16)
    (hok : Program.closeSingleLegSide mData oiOff rawOff adlOff rawB true s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (fun x =>
      inSpan (mData + oiOff) 8 x ∨ inSpan (mData + rawOff) 8 x ∨ inSpan (mData + adlOff) 8 x)) ∧
    StackStep s s' 16 ∧
    rawB.toNat ≤ (s.readU64 (mData + rawOff)).toNat ∧
    s'.readU64 (mData + rawOff) = s.readU64 (mData + rawOff) - rawB ∧
    (0 < rawB.toNat → (s.readU64 (mData + oiOff)).toNat ≤ (s.readU64 (mData + rawOff)).toNat →
      (s'.readU64 (mData + oiOff)).toNat ≤ (s'.readU64 (mData + rawOff)).toNat) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hNW_O := (hm.off_noWrap hOiFit (by decide)).2.1
  have hNW_R := (hm.off_noWrap hRawFit (by decide)).2.1
  have hNW_A := (hm.off_noWrap hAdlFit (by decide)).2.1
  have hDisjO_R : ∀ x, inSpan (mData + oiOff) 8 x → ¬ inSpan (mData + rawOff) 8 x := fun x hx =>
    spanValid_field_disj hm hOiFit hRawFit (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq, h8]; exact hDisjOR) hx
  have hDisjO_A : ∀ x, inSpan (mData + oiOff) 8 x → ¬ inSpan (mData + adlOff) 8 x := fun x hx =>
    spanValid_field_disj hm hOiFit hAdlFit (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq, h8]; exact hDisjOA) hx
  have hDisjR_A : ∀ x, inSpan (mData + rawOff) 8 x → ¬ inSpan (mData + adlOff) 8 x := fun x hx =>
    spanValid_field_disj hm hRawFit hAdlFit (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq, h8]; exact hDisjRA) hx
  unfold Program.closeSingleLegSide at hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  rcases bind_pureM_ok (PureM.checkedSub64 _ _) hok with ⟨r', hSubR, hok⟩
  rcases (checkedSub64_ok_iff _ _ _ _ _ _).mp hSubR with ⟨hLeR, hR'Eq, hR'Nat, _⟩
  let oi := s.readU64 (mData + oiOff)
  let r := s.readU64 (mData + rawOff)
  have hOiRed : ∃ oiRed s1,
      (if oi == 0 || r == 0 then pure (0 : UInt64)
       else if rawB == r then pure oi
       else Math.mulDiv64 rawB oi r) s = .ok oiRed s1 ∧
      AccMemUnchanged s s1 ∧ StackStep s s1 8 ∧
      (0 < rawB.toNat → oi.toNat ≤ r.toNat →
        oiRed.toNat = if oi.toNat = 0 ∨ r.toNat = 0 then 0
                      else if rawB.toNat = r.toNat then oi.toNat
                      else (rawB.toNat * oi.toNat) / r.toNat) ∧
      (checkedSub64 oi oiRed >>= fun oi' => do
        storeU64 mData oiOff oi'; storeU64 mData rawOff r'
        storeU64 mData adlOff (← Program.deriveAdlU64 oi' r')) s1 = .ok () s' := by
    by_cases hZ : (oi == 0 || r == 0) = true
    · have hZ0 : (s.readU64 (mData + oiOff) == 0 || s.readU64 (mData + rawOff) == 0) = true := hZ
      simp only [hZ0, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨oiRed, s1, hP, hR⟩
      rw [pure_ok_iff] at hP; rcases hP with ⟨hV, hS1⟩
      have hOR0 : oi.toNat = 0 ∨ r.toNat = 0 := by
        rcases (Bool.or_eq_true _ _).mp hZ with h | h
        · left; exact congrArg UInt64.toNat (beq_iff_eq.mp h)
        · right; exact congrArg UInt64.toNat (beq_iff_eq.mp h)
      refine ⟨0, s, ?_, AccMemUnchanged.refl s, StackStep.refl s 8,
        fun _ _ => by simp only [hOR0, ↓reduceIte]; rfl, by rw [← hV, ← hS1]; exact hR⟩
      show (if oi == 0 || r == 0 then pure (0 : UInt64)
            else if rawB == r then pure oi else Math.mulDiv64 rawB oi r) s = .ok 0 s
      simp only [show (oi == 0 || r == 0) = true from hZ, ↓reduceIte]; rfl
    · have hZF : (oi == 0 || r == 0) = false := Bool.eq_false_iff.mpr hZ
      have hZF0 : (s.readU64 (mData + oiOff) == 0 || s.readU64 (mData + rawOff) == 0) = false := hZF
      have hOiNe : oi ≠ 0 := fun h => hZ (by simp [h])
      have hRNe : r ≠ 0 := fun h => hZ (by simp [h])
      have hNotOR : ¬ (oi.toNat = 0 ∨ r.toNat = 0) := fun h => h.elim (fun h0 => hOiNe (UInt64.toNat_inj.mp h0)) (fun h0 => hRNe (UInt64.toNat_inj.mp h0))
      by_cases hEq : (rawB == r) = true
      · have hEq0 : (rawB == s.readU64 (mData + rawOff)) = true := hEq
        simp only [hZF0, Bool.false_eq_true, ↓reduceIte, hEq0] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨oiRed, s1, hP, hR⟩
        rw [pure_ok_iff] at hP; rcases hP with ⟨hV, hS1⟩
        refine ⟨oi, s, ?_, AccMemUnchanged.refl s, StackStep.refl s 8,
          fun _ _ => by
            simp only [hNotOR, ↓reduceIte,
              show rawB.toNat = r.toNat from congrArg UInt64.toNat (beq_iff_eq.mp hEq)],
          by subst s1; dsimp only [oi]; have hR' := hR; rw [hV] at hR'; exact hR'⟩
        show (if oi == 0 || r == 0 then pure (0 : UInt64)
              else if rawB == r then pure oi else Math.mulDiv64 rawB oi r) s = .ok oi s
        simp only [show (oi == 0 || r == 0) = false from hZF, Bool.false_eq_true, ↓reduceIte,
          show (rawB == r) = true from hEq]; rfl
      · have hEqF : (rawB == r) = false := Bool.eq_false_iff.mpr hEq
        have hEqF0 : (rawB == s.readU64 (mData + rawOff)) = false := hEqF
        have hNeN : rawB.toNat ≠ r.toNat := fun h => hEq (beq_iff_eq.mpr (UInt64.toNat_inj.mp h))
        simp only [hZF0, hEqF0, Bool.false_eq_true, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨oiRed, s1, hMd, hR⟩
        have ⟨_, hMdNat, _, _, hSt1, hAcc1, _, _⟩ := MathSpecs.mulDiv64_full_spec rawB oi r oiRed s s1 (hSp.mono (by decide)) hMd
        refine ⟨oiRed, s1, ?_, hAcc1, hSt1,
          fun _ _ => by simp only [hNotOR, hNeN, ↓reduceIte]; exact hMdNat, hR⟩
        show (if oi == 0 || r == 0 then pure (0 : UInt64)
              else if rawB == r then pure oi else Math.mulDiv64 rawB oi r) s = .ok oiRed s1
        simp only [show (oi == 0 || r == 0) = false from hZF, Bool.false_eq_true, ↓reduceIte,
          show (rawB == r) = false from hEqF]; exact hMd
  rcases hOiRed with ⟨oiRed, s1, _, hAcc1, hSt1, hRedVal, hTail⟩
  rcases bind_pureM_ok (PureM.checkedSub64 _ _) hTail with ⟨oi', hSubO, hTail⟩
  rcases (checkedSub64_ok_iff _ _ _ _ _ _).mp hSubO with ⟨_, hOi'Eq, hOi'Nat, _⟩
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s2, hW1, hTail⟩; rw [storeU64_ok_iff] at hW1; subst s2
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s3, hW2, hTail⟩; rw [storeU64_ok_iff] at hW2; subst s3
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨adl', s4, hAdl, hW3⟩; rw [storeU64_ok_iff] at hW3; subst s'
  have hSp1 : StackRoom ((s1.writeU64 (mData + oiOff) oi').writeU64 (mData + rawOff) r') 8 := by
    have := hSt1.room_after (need := 8) hSp
    exact ⟨by simp only [writeU64_stackSp]; exact this.1, by simp only [writeU64_stackSp]; exact this.2⟩
  have ⟨_, hAccAdl, hStAdl⟩ := deriveAdlU64_spec oi' r' adl' _ s4 hSp1 hAdl
  have hStep : StackStep s (s4.writeU64 (mData + adlOff) adl') 16 := by
    have hSA1 := hStAdl.1; have hSA2 := hStAdl.2
    simp only [writeU64_stackSp] at hSA1 hSA2
    exact ⟨by simp only [writeU64_stackSp]; have := hSt1.1; have := hSt1.2; omega,
           by simp only [writeU64_stackSp]; have := hSt1.1; have := hSt1.2; omega⟩
  have hOut : memEqOutside (s4.writeU64 (mData + adlOff) adl').mem s.mem (MemStackOr (fun x =>
      inSpan (mData + oiOff) 8 x ∨ inSpan (mData + rawOff) 8 x ∨ inSpan (mData + adlOff) 8 x)) := fun x hx => by
    rw [mem_writeU64_outside_span _ _ x _ hNW_A (fun h => hx (Or.inr (Or.inr (Or.inr h)))),
        hAccAdl x (fun h => hx (Or.inl h)),
        mem_writeU64_outside_span _ _ x _ hNW_R (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
        mem_writeU64_outside_span _ _ x _ hNW_O (fun h => hx (Or.inr (Or.inl h))),
        hAcc1 x (fun h => hx (Or.inl h))]
  have hRPost : (s4.writeU64 (mData + adlOff) adl').readU64 (mData + rawOff) = r' := by
    rw [readU64_eq_of_memEqRange hNW_R (fun x hx => mem_writeU64_outside_span _ _ x _ hNW_A (hDisjR_A x hx)),
        hm.memEqOutside_readU64 hRawFit hAccAdl.to_memStackOr (fun _ _ h => h),
        SvmState.readU64_writeU64_same]
  have hOPost : (s4.writeU64 (mData + adlOff) adl').readU64 (mData + oiOff) = oi' := by
    rw [readU64_eq_of_memEqRange hNW_O (fun x hx => mem_writeU64_outside_span _ _ x _ hNW_A (hDisjO_A x hx)),
        hm.memEqOutside_readU64 hOiFit hAccAdl.to_memStackOr (fun _ _ h => h),
        readU64_eq_of_memEqRange hNW_O (fun x hx => mem_writeU64_outside_span _ _ x _ hNW_R (hDisjO_R x hx)),
        SvmState.readU64_writeU64_same]
  refine ⟨hOut, hStep, hLeR, by rw [hRPost, hR'Eq], fun hPos hOiLe => ?_⟩
  rw [hOPost, hRPost, hOi'Nat, hR'Nat, hRedVal hPos hOiLe]
  by_cases hZero : oi.toNat = 0 ∨ r.toNat = 0
  · simp only [hZero, ↓reduceIte]; rcases hZero with h0 | h0
    · dsimp only [oi] at h0; rw [h0]; omega
    · dsimp only [r] at *; omega
  · simp only [hZero, ↓reduceIte]; by_cases hEq : rawB.toNat = r.toNat
    · simp only [hEq, ↓reduceIte]; omega
    · simp only [hEq, ↓reduceIte]; exact singleLegClose_oi_le_raw oi.toNat rawB.toNat r.toNat hPos hLeR hOiLe

private theorem loadOptU8_pure (ptr len off : UInt64) : PureM (Program.loadOptU8 ptr len off) := by
  intro s v s' hok
  unfold Program.loadOptU8 at hok
  by_cases h : len > off
  · simp only [h, ↓reduceIte] at hok; exact ((loadU8_ok_iff _ _ _ _ _).mp hok).2
  · simp only [h, ↓reduceIte, pure_ok_iff] at hok; exact hok.2

private theorem loadOptU64_pure (ptr len off : UInt64) : PureM (Program.loadOptU64 ptr len off) := by
  intro s v s' hok
  unfold Program.loadOptU64 at hok
  by_cases h : len ≥ off + 8
  · simp only [h, ↓reduceIte] at hok; exact ((loadU64_ok_iff _ _ _ _ _).mp hok).2
  · simp only [h, ↓reduceIte, pure_ok_iff] at hok; exact hok.2

private theorem checkOracleFresh_pure (mData curSlot : UInt64) : PureM (Program.checkOracleFresh mData curSlot) := by
  intro s _ s' hok
  unfold Program.checkOracleFresh at hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  rw [require_ok_iff] at hok; exact hok.2

private theorem proportionalOiForRawU64_frame (rawClose oiSide rawSide r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hok : Program.proportionalOiForRawU64 rawClose oiSide rawSide s = .ok r s') :
    AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  unfold Program.proportionalOiForRawU64 at hok
  by_cases h0 : (oiSide == 0 || rawSide == 0) = true
  · simp only [h0, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hEq⟩; rw [hEq]
    exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hEq : (oiSide == rawSide) = true
    · simp only [hEq, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hEq2⟩; rw [hEq2]
      exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨c, s1, hCeil, hRet⟩
      rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hS1⟩; subst s'
      have ⟨_, _, _, _, _, hSt, hAcc, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec rawClose oiSide rawSide c s s1 hSp hCeil
      exact ⟨hAcc, hSt⟩

private theorem pureM_checkDexVaultAndMint (dexData : Ptr) (mint vaultPda tokProg : AccountView) :
    PureM (Program.checkDexVaultAndMint dexData mint vaultPda tokProg) := fun s _ s' h =>
  ((prog_checkDexVaultAndMint_ok_iff dexData mint vaultPda tokProg s s').mp h).2.2.2.2.2.2

private theorem handleLiquidate_trail_pure (mode : UInt8) (n tokProg : UInt64) :
    PureM (if mode == 1 then do
        SolanaM.require (n >= 9) Err.notEnoughAccountKeys
        let lpTmp ← AccountView.nextCursor tokProg
        let loTmp ← AccountView.nextCursor lpTmp
        let tc := if n > 9 then n - 9 else 0
        let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure 0
        pure (ts, tc)
      else do
        let tc := if n > 7 then n - 7 else 0
        let ts ← if tc > 0 then AccountView.nextCursor tokProg else pure 0
        pure (ts, tc)) := by
  intro s ⟨ts, tc⟩ s' hok
  by_cases hM : (mode == 1) = true
  · simp only [hM, ↓reduceIte] at hok
    have hok := (bind_require_ok hok).2
    rcases bind_pureM_ok (PureM.nextCursor _) hok with ⟨lpTmp, _, hok⟩
    rcases bind_pureM_ok (PureM.nextCursor _) hok with ⟨loTmp, _, hok⟩
    by_cases hTc : (if n > 9 then n - 9 else 0) > 0
    · simp only [hTc, ↓reduceIte] at hok
      rcases bind_pureM_ok (PureM.nextCursor _) hok with ⟨_, _, hR⟩
      rw [pure_ok_iff] at hR; exact hR.2
    · simp only [hTc, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, _, hP, hR⟩
      rw [pure_ok_iff] at hP hR; exact hR.2.trans hP.2
  · simp only [hM, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hTc : (if n > 7 then n - 7 else 0) > 0
    · simp only [hTc, ↓reduceIte] at hok
      rcases bind_pureM_ok (PureM.nextCursor _) hok with ⟨_, _, hR⟩
      rw [pure_ok_iff] at hR; exact hR.2
    · simp only [hTc, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, _, hP, hR⟩
      rw [pure_ok_iff] at hP hR; exact hR.2.trans hP.2

private def SvmCpiPres {α : Type} (m : SolanaM α) : Prop := ∀ s r s', m s = .ok r s' → s'.cpiHandler = s.cpiHandler

private theorem SvmCpiPres.of_pm {α} {m : SolanaM α} (hp : PreservesMeta m) : SvmCpiPres m :=
  fun s r s' h => (hp s r s' h).2.2.2.2.2.2.2
private theorem SvmCpiPres.pure {α} (a : α) : SvmCpiPres (Pure.pure a) := fun _ _ _ h => by cases h; rfl
private theorem SvmCpiPres.fail {α} (e : UInt64) : SvmCpiPres (SolanaM.fail (α := α) e) := fun _ _ _ h => by cases h
private theorem SvmCpiPres.of_pureM {α} {m : SolanaM α} (hp : PureM m) : SvmCpiPres m :=
  fun s r s' h => by rw [hp s r s' h]
private theorem SvmCpiPres.bind {α β} {m : SolanaM α} {f : α → SolanaM β}
    (hm : SvmCpiPres m) (hf : ∀ a, SvmCpiPres (f a)) : SvmCpiPres (m >>= f) :=
  fun s b s' h => by rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨a, s1, h1, h2⟩; exact (hf a _ _ _ h2).trans (hm _ _ _ h1)
private theorem SvmCpiPres.ite {α} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : SvmCpiPres a) (hb : SvmCpiPres b) : SvmCpiPres (if p then a else b) := by split <;> assumption
private theorem SvmCpiPres.dite {α} (p : Prop) [Decidable p] {a : p → SolanaM α} {b : ¬p → SolanaM α}
    (ha : ∀ h, SvmCpiPres (a h)) (hb : ∀ h, SvmCpiPres (b h)) : SvmCpiPres (if h : p then a h else b h) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›
private theorem SvmCpiPres.storeU64 (p o v : UInt64) : SvmCpiPres (storeU64 p o v) := fun _ _ _ h => by cases h; rfl
private theorem SvmCpiPres.storeU8 (p o : UInt64) (v : UInt8) : SvmCpiPres (storeU8 p o v) := fun _ _ _ h => by cases h; rfl
private theorem SvmCpiPres.loadU64 (p o : UInt64) : SvmCpiPres (loadU64 p o) := SvmCpiPres.of_pureM (PureM.loadU64 p o)
private theorem SvmCpiPres.loadU32 (p o : UInt64) : SvmCpiPres (loadU32 p o) := SvmCpiPres.of_pureM (PureM.loadU32 p o)
private theorem SvmCpiPres.loadU8 (p o : UInt64) : SvmCpiPres (loadU8 p o) := SvmCpiPres.of_pureM (PureM.loadU8 p o)
private theorem SvmCpiPres.require (c : Bool) (e : UInt64) : SvmCpiPres (SolanaM.require c e) := SvmCpiPres.of_pureM (PureM.require c e)
private theorem SvmCpiPres.cadd (a b : UInt64) : SvmCpiPres (checkedAdd64 a b) := SvmCpiPres.of_pureM (PureM.checkedAdd64 a b)
private theorem SvmCpiPres.csub (a b : UInt64) : SvmCpiPres (checkedSub64 a b) := SvmCpiPres.of_pureM (PureM.checkedSub64 a b)
private theorem SvmCpiPres.md (a b d : UInt64) : SvmCpiPres (Math.mulDiv64 a b d) := SvmCpiPres.of_pm (MathSpecs.mulDiv64_preservesMeta a b d)
private theorem SvmCpiPres.mdc (a b d : UInt64) : SvmCpiPres (Math.mulDiv64Ceil a b d) := SvmCpiPres.of_pm (MathSpecs.mulDiv64Ceil_preservesMeta a b d)
private theorem SvmCpiPres.add64 (b o d : UInt64) : SvmCpiPres (Program.addU64At b o d) :=
  SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.cadd _ _) fun _ => SvmCpiPres.storeU64 _ _ _
private theorem SvmCpiPres.sub64 (b o d : UInt64) : SvmCpiPres (Program.subU64At b o d) :=
  SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.csub _ _) fun _ => SvmCpiPres.storeU64 _ _ _

private theorem getClockSlot_cpiHandler {curSlot : UInt64} {s s' : SvmState}
    (h : Program.getClockSlot s = .ok curSlot s') : s'.cpiHandler = s.cpiHandler := by
  unfold Program.getClockSlot at h
  rw [bind_ok_iff] at h; rcases h with ⟨buf, s1, hAl, h⟩; rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨_, rfl⟩
  rw [bind_ok_iff] at h; rcases h with ⟨rc, s2, hSys, h⟩
  rcases bind_require_ok h with ⟨_, hLd⟩; rw [loadU64_ok_iff] at hLd; rcases hLd with ⟨_, rfl⟩
  unfold sysGetClock at hSys; split at hSys <;> cases hSys <;> rfl

private theorem mulDiv64Sat_cpiPres (a b denom : UInt64) : SvmCpiPres (Program.mulDiv64Sat a b denom) :=
  SvmCpiPres.ite _ (SvmCpiPres.pure _) (SvmCpiPres.md _ _ _)

private theorem mulDiv64CeilSat_cpiPres (a b denom : UInt64) : SvmCpiPres (Program.mulDiv64CeilSat a b denom) :=
  SvmCpiPres.ite _ (SvmCpiPres.pure _) <| SvmCpiPres.bind (SvmCpiPres.md _ _ _) fun _ =>
    SvmCpiPres.ite _ (SvmCpiPres.pure _) <| SvmCpiPres.ite _
      (SvmCpiPres.ite _ (SvmCpiPres.pure _) (SvmCpiPres.pure _))
      (SvmCpiPres.ite _ (SvmCpiPres.pure _) (SvmCpiPres.pure _))

private theorem computeMarginWithFloor_cpiPres (effQty markPrice bps floor : UInt64) :
    SvmCpiPres (Program.computeMarginWithFloor effQty markPrice bps floor) :=
  SvmCpiPres.ite _ (SvmCpiPres.pure _) <| SvmCpiPres.bind
    (SvmCpiPres.ite _ (SvmCpiPres.pure _) (SvmCpiPres.bind (SvmCpiPres.mdc _ _ _) fun _ => SvmCpiPres.mdc _ _ _))
    fun _ => SvmCpiPres.pure _

private theorem settleAndRefreshLeg_cpiHandler (dData mData fData slotIdx curSlot sf : UInt64)
    (allowBankrupt : Bool) (s s' : SvmState)
    (h : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s') :
    s'.cpiHandler = s.cpiHandler := by
  have hSync : SvmCpiPres (Program.syncLegMargins mData fData slotIdx curSlot) := by
    unfold Program.syncLegMargins Program.legEffectiveQty
    refine SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ =>
      SvmCpiPres.bind (SvmCpiPres.loadU8 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ =>
      SvmCpiPres.bind (SvmCpiPres.bind (SvmCpiPres.loadU8 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ =>
        SvmCpiPres.ite _ (SvmCpiPres.pure _) (SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.md _ _ _)) fun _ =>
      SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ =>
      SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.bind (computeMarginWithFloor_cpiPres _ _ _ _) fun _ =>
      SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.bind (computeMarginWithFloor_cpiPres _ _ _ _) fun _ =>
      SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ =>
      SvmCpiPres.bind (SvmCpiPres.cadd _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.cadd _ _) fun _ =>
      SvmCpiPres.bind (SvmCpiPres.storeU64 _ _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.storeU64 _ _ _) fun _ =>
      SvmCpiPres.bind (SvmCpiPres.storeU64 _ _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.storeU64 _ _ _) fun _ =>
      SvmCpiPres.bind (SvmCpiPres.storeU64 _ _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.storeU8 _ _ _) fun _ =>
      SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.storeU8 _ _ _) fun _ =>
      SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ =>
      SvmCpiPres.ite _ (SvmCpiPres.bind (SvmCpiPres.storeU64 _ _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.sub64 _ _ _) fun _ => SvmCpiPres.add64 _ _ _)
        (SvmCpiPres.ite _ (SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.ite _
          (SvmCpiPres.bind (SvmCpiPres.storeU64 _ _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.add64 _ _ _) fun _ => SvmCpiPres.storeU64 _ _ _)
          (SvmCpiPres.pure _)) (SvmCpiPres.pure _))
  have hCr : ∀ a, SvmCpiPres (Program.creditMarketFromLoser dData mData a) := fun a st r st' hr => by
    unfold Program.creditMarketFromLoser at hr
    have hr := bind_loadU64_ok hr; dsimp only at hr
    have hAfter : ∀ (s1 : SvmState), (let toR := a - (if a < st.readU64 (mData + MktOff.insFronted) then a else st.readU64 (mData + MktOff.insFronted));
        if toR > 0 then do Program.addU64At mData MktOff.realizedPool toR; Program.addU64At dData DexOff.totalResidual toR else pure ()) s1 = .ok r st' →
        st'.cpiHandler = s1.cpiHandler := fun s1 hA => by
      dsimp only at hA; rcases ite_sol_cases hA with ha | hb
      · rcases (bind_ok_iff ..).mp ha with ⟨_, s2, h1, h2⟩
        exact (SvmCpiPres.add64 _ _ _ _ _ _ h2).trans (SvmCpiPres.add64 _ _ _ _ _ _ h1)
      · rw [pure_ok_iff] at hb; rw [hb.2]
    rcases ite_sol_cases hr with hRep | hNoRep
    · rcases (bind_ok_iff ..).mp hRep with ⟨_, s1, h1, hRep⟩
      rcases (bind_ok_iff ..).mp hRep with ⟨_, s2, h2, hRep⟩
      rcases (bind_ok_iff ..).mp hRep with ⟨_, s3, h3, hRep⟩
      have hRep := bind_loadU64_ok hRep
      rcases (bind_ok_iff ..).mp hRep with ⟨_, s4, h4, hA⟩
      exact (hAfter s4 hA).trans ((SvmCpiPres.storeU64 _ _ _ _ _ _ h4).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h3).trans
        ((SvmCpiPres.add64 _ _ _ _ _ _ h2).trans (SvmCpiPres.sub64 _ _ _ _ _ _ h1))))
    · exact hAfter st hNoRep
  have hWo : ∀ u, SvmCpiPres (Program.writeOffShortfall dData mData u allowBankrupt) := fun u st r st' hr => by
    unfold Program.writeOffShortfall at hr
    rcases ite_sol_cases hr with h0 | h1
    · rw [pure_ok_iff] at h0; rw [h0.2]
    · dsimp only at h1
      have hBody : ∀ s1 : SvmState, (do
          let buf ← loadU64 mData MktOff.buffer
          let c := if u < buf then u else buf
          if c > 0 then
            Program.subU64At mData MktOff.buffer c; Program.subU64At dData DexOff.totalBuffer c
            storeU64 mData MktOff.cumBadDebtPaid ((← loadU64 mData MktOff.cumBadDebtPaid) + c)
            Program.creditMarketFromLoser dData mData c
          pure u) s1 = .ok r st' → st'.cpiHandler = s1.cpiHandler := fun s1 hb => by
        have hb := bind_loadU64_ok hb; dsimp only at hb
        rcases ite_sol_cases hb with hc | hnc
        · rcases (bind_ok_iff ..).mp hc with ⟨_, sa, ha, hc⟩
          rcases (bind_ok_iff ..).mp hc with ⟨_, sb, hb2, hc⟩
          have hc := bind_loadU64_ok hc
          rcases (bind_ok_iff ..).mp hc with ⟨_, sc, hc2, hc⟩
          rcases (bind_ok_iff ..).mp hc with ⟨_, sd, hd, hP⟩
          rw [pure_ok_iff] at hP; rw [hP.2]
          exact (hCr _ _ _ _ hd).trans ((SvmCpiPres.storeU64 _ _ _ _ _ _ hc2).trans
            ((SvmCpiPres.sub64 _ _ _ _ _ _ hb2).trans (SvmCpiPres.sub64 _ _ _ _ _ _ ha)))
        · rw [pure_ok_iff] at hnc; rw [hnc.2]
      rcases ite_sol_cases h1 with hFail | hOk
      · rcases (bind_ok_iff ..).mp hFail with ⟨_, _, hf, _⟩; exact False.elim (by cases hf)
      · exact hBody st hOk
  have hFw : ∀ lp pp loss, SvmCpiPres (Program.settleFirewallLoss dData mData fData lp pp loss allowBankrupt) := fun lp pp loss st r st' hr => by
    unfold Program.settleFirewallLoss at hr; dsimp only at hr
    have hK3 : ∀ (pp1 capDeb sf' : UInt64) (s3 : SvmState),
        (if capDeb > 0 then (do Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb; pure (pp1, sf'))
         else pure (pp1, sf')) s3 = .ok r st' → st'.cpiHandler = s3.cpiHandler := fun pp1 capDeb sf' s3 h3 => by
      rcases ite_sol_cases h3 with ha | hb
      · rcases (bind_ok_iff ..).mp ha with ⟨_, sa, h1, ha⟩
        rcases (bind_ok_iff ..).mp ha with ⟨_, sb, h2, hP⟩
        rw [pure_ok_iff] at hP; rw [hP.2]
        exact (hCr _ _ _ _ h2).trans (SvmCpiPres.sub64 _ _ _ _ _ _ h1)
      · rw [pure_ok_iff] at hb; rw [hb.2]
    have hK2 : ∀ (pp1 freeDeb rem2 legLock : UInt64) (s2 : SvmState),
        (let lockDeb := if rem2 < legLock then rem2 else legLock
         do
           if lockDeb > 0 then storeU64 lp LegOff.lockedMm (legLock - lockDeb); Program.subU64At fData PflOff.totalLockedMm lockDeb
           let sf ← Program.writeOffShortfall dData mData (rem2 - lockDeb) allowBankrupt
           let capDeb := freeDeb + lockDeb
           if capDeb > 0 then Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb
           pure (pp1, sf)) s2 = .ok r st' → st'.cpiHandler = s2.cpiHandler := fun pp1 freeDeb rem2 legLock s2 h2 => by
      dsimp only at h2
      have hAfterLock : ∃ s3 : SvmState, s3.cpiHandler = s2.cpiHandler ∧
          (do
            let sf ← Program.writeOffShortfall dData mData (rem2 - (if rem2 < legLock then rem2 else legLock)) allowBankrupt
            let capDeb := freeDeb + (if rem2 < legLock then rem2 else legLock)
            if capDeb > 0 then Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb
            pure (pp1, sf)) s3 = .ok r st' := by
        rcases ite_sol_cases h2 with ha | hb
        · rcases (bind_ok_iff ..).mp ha with ⟨_, sa, h1, ha⟩
          rcases (bind_ok_iff ..).mp ha with ⟨_, s3, h2', h3⟩
          exact ⟨s3, (SvmCpiPres.sub64 _ _ _ _ _ _ h2').trans (SvmCpiPres.storeU64 _ _ _ _ _ _ h1), h3⟩
        · exact ⟨s2, rfl, hb⟩
      rcases hAfterLock with ⟨s3, hC3, h3⟩
      rw [bind_ok_iff] at h3; rcases h3 with ⟨sf', s4, hWos, hK⟩
      exact (hK3 pp1 _ sf' s4 hK).trans ((hWo _ _ _ _ hWos).trans hC3)
    have hS1Ex : ∃ (pp1 freeDeb rem2 : UInt64) (s1 : SvmState), s1.cpiHandler = st.cpiHandler ∧
        (do
          if freeDeb > 0 then storeU64 fData PflOff.capital (s1.readU64 (fData + PflOff.capital) - freeDeb)
          let legLock ← loadU64 lp LegOff.lockedMm
          let lockDeb := if rem2 < legLock then rem2 else legLock
          if lockDeb > 0 then storeU64 lp LegOff.lockedMm (legLock - lockDeb); Program.subU64At fData PflOff.totalLockedMm lockDeb
          let sf ← Program.writeOffShortfall dData mData (rem2 - lockDeb) allowBankrupt
          let capDeb := freeDeb + lockDeb
          if capDeb > 0 then Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb
          pure (pp1, sf)) s1 = .ok r st' := by
      rcases ite_sol_cases hr with ha | hb
      · rcases (bind_ok_iff ..).mp ha with ⟨_, s1, h1, ha⟩
        have ha := bind_loadU64_ok ha
        exact ⟨_, _, _, s1, SvmCpiPres.sub64 _ _ _ _ _ _ h1, ha⟩
      · exact ⟨_, _, _, st, rfl, bind_loadU64_ok hb⟩
    rcases hS1Ex with ⟨pp1, freeDeb, rem2, s1, hC1, hr1⟩
    rcases ite_sol_cases hr1 with ha | hb
    · rcases (bind_ok_iff ..).mp ha with ⟨_, s2, h1, ha⟩
      have ha := bind_loadU64_ok ha
      exact (hK2 pp1 freeDeb rem2 _ s2 ha).trans ((SvmCpiPres.storeU64 _ _ _ _ _ _ h1).trans hC1)
    · have hb := bind_loadU64_ok hb
      exact (hK2 pp1 freeDeb rem2 _ s1 hb).trans hC1
  have hRf : ∀ pp rp tp av, SvmCpiPres (Program.realizeFrontedPnl dData mData fData pp rp tp av) := fun _ _ _ _ st r st' hr => by
    unfold Program.realizeFrontedPnl at hr
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hr with ⟨_, _, hr⟩
    rcases ite_sol_cases hr with hDo | hRet
    · rcases ite_sol_cases hDo with hS | hN
      · rcases (bind_ok_iff ..).mp hS with ⟨_, s1, h1, hS⟩; rcases (bind_ok_iff ..).mp hS with ⟨_, s2, h2, hS⟩
        rcases ite_sol_cases hS with hI | hN2
        · rcases (bind_ok_iff ..).mp hI with ⟨_, s3, h3, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, s4, h4, hI⟩
          rcases (bind_ok_iff ..).mp hI with ⟨_, s5, h5, hI⟩; have hI := bind_loadU64_ok hI
          rcases (bind_ok_iff ..).mp hI with ⟨_, s6, h6, hI⟩
          rcases (bind_ok_iff ..).mp hI with ⟨_, s7, h7, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, s8, h8, hI⟩
          rcases (bind_ok_iff ..).mp hI with ⟨_, s9, h9, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
          exact (SvmCpiPres.sub64 _ _ _ _ _ _ h9).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h8).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h7).trans
            ((SvmCpiPres.storeU64 _ _ _ _ _ _ h6).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h5).trans ((SvmCpiPres.sub64 _ _ _ _ _ _ h4).trans
            ((SvmCpiPres.sub64 _ _ _ _ _ _ h3).trans ((SvmCpiPres.sub64 _ _ _ _ _ _ h2).trans (SvmCpiPres.sub64 _ _ _ _ _ _ h1))))))))
        · rcases (bind_ok_iff ..).mp hN2 with ⟨_, s7, h7, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, s8, h8, hI⟩
          rcases (bind_ok_iff ..).mp hI with ⟨_, s9, h9, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
          exact (SvmCpiPres.sub64 _ _ _ _ _ _ h9).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h8).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h7).trans
            ((SvmCpiPres.sub64 _ _ _ _ _ _ h2).trans (SvmCpiPres.sub64 _ _ _ _ _ _ h1))))
      · rcases ite_sol_cases hN with hI | hN2
        · rcases (bind_ok_iff ..).mp hI with ⟨_, s3, h3, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, s4, h4, hI⟩
          rcases (bind_ok_iff ..).mp hI with ⟨_, s5, h5, hI⟩; have hI := bind_loadU64_ok hI
          rcases (bind_ok_iff ..).mp hI with ⟨_, s6, h6, hI⟩
          rcases (bind_ok_iff ..).mp hI with ⟨_, s7, h7, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, s8, h8, hI⟩
          rcases (bind_ok_iff ..).mp hI with ⟨_, s9, h9, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
          exact (SvmCpiPres.sub64 _ _ _ _ _ _ h9).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h8).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h7).trans
            ((SvmCpiPres.storeU64 _ _ _ _ _ _ h6).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h5).trans ((SvmCpiPres.sub64 _ _ _ _ _ _ h4).trans
            (SvmCpiPres.sub64 _ _ _ _ _ _ h3))))))
        · rcases (bind_ok_iff ..).mp hN2 with ⟨_, s7, h7, hI⟩; rcases (bind_ok_iff ..).mp hI with ⟨_, s8, h8, hI⟩
          rcases (bind_ok_iff ..).mp hI with ⟨_, s9, h9, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
          exact (SvmCpiPres.sub64 _ _ _ _ _ _ h9).trans ((SvmCpiPres.add64 _ _ _ _ _ _ h8).trans (SvmCpiPres.add64 _ _ _ _ _ _ h7))
    · rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩; rfl
  have hRw : ∀ pp, SvmCpiPres (Program.realizeWinnerPnl dData mData fData pp) := fun pp st r st' hr => by
    unfold Program.realizeWinnerPnl at hr
    rcases ite_sol_cases hr with h0 | h1
    · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, rfl⟩; rfl
    · have h1 := bind_loadU64_ok h1
      have h1 := bind_loadU64_ok h1
      have h1 := bind_loadU8_ok h1
      rcases ite_sol_cases h1 with hNA | hN
      · rw [pure_ok_iff] at hNA; rcases hNA with ⟨_, rfl⟩; rfl
      · rcases ite_sol_cases hN with hF | hFr
        · rcases (bind_ok_iff ..).mp hF with ⟨_, a, ha, hF⟩; rcases (bind_ok_iff ..).mp hF with ⟨_, b, hb, hF⟩
          rcases (bind_ok_iff ..).mp hF with ⟨_, c, hc, hF⟩; rcases (bind_ok_iff ..).mp hF with ⟨_, d, hd, hF⟩
          rcases (bind_ok_iff ..).mp hF with ⟨_, e, he, hP⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
          exact (SvmCpiPres.sub64 _ _ _ _ _ _ he).trans ((SvmCpiPres.add64 _ _ _ _ _ _ hd).trans
            ((SvmCpiPres.add64 _ _ _ _ _ _ hc).trans ((SvmCpiPres.sub64 _ _ _ _ _ _ hb).trans (SvmCpiPres.sub64 _ _ _ _ _ _ ha))))
        · have hFr := bind_loadU16_ok hFr
          rcases ite_sol_cases hFr with hF2 | hPd
          · have hF2 := bind_loadU64_ok hF2
            have hF2 := bind_loadU64_ok hF2
            rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hF2 with ⟨_, _, hF2⟩
            rcases ite_sol_cases hF2 with hP0 | hMd
            · rw [bind_ok_iff] at hP0; rcases hP0 with ⟨_, _, hP, hRF⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩
              exact hRf _ _ _ _ _ _ _ hRF
            · rw [bind_ok_iff] at hMd; rcases hMd with ⟨_, s1, hM, hRF⟩
              exact (hRf _ _ _ _ _ _ _ hRF).trans (SvmCpiPres.md _ _ _ _ _ _ hM)
          · rw [pure_ok_iff] at hPd; rcases hPd with ⟨_, rfl⟩; rfl
  have hCg : ∀ pp rg, SvmCpiPres (Program.creditSatGain mData pp rg) := fun _ _ =>
    SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.storeU64 _ _ _) fun _ => SvmCpiPres.pure _
  have hTail : ∀ pp sh : UInt64, SvmCpiPres (do
      let pp' ← Program.realizeWinnerPnl dData mData fData pp
      storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl pp'
      Program.syncLegMargins mData fData slotIdx curSlot
      pure sh) := fun _ _ => SvmCpiPres.bind (hRw _) fun _ => SvmCpiPres.bind (SvmCpiPres.storeU64 _ _ _) fun _ => SvmCpiPres.bind hSync fun _ => SvmCpiPres.pure _
  unfold Program.settleAndRefreshLeg at h
  have h := bind_loadU8_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rcases ite_sol_cases h with hOpen | hSkip
  · have hOpen := bind_loadU64_ok hOpen; have hOpen := bind_loadU64_ok hOpen; dsimp only at hOpen
    rcases ite_sol_cases hOpen with hWin | hNW
    · rcases (bind_ok_iff ..).mp hWin with ⟨rawGain, s1, hMul, hWin⟩
      rcases (bind_ok_iff ..).mp hWin with ⟨pp', s2, hCgOk, hWin⟩
      rcases (bind_ok_iff ..).mp hWin with ⟨_, s3, hStoK, hT⟩
      exact (hTail _ 0 _ _ _ hT).trans ((SvmCpiPres.storeU64 _ _ _ _ _ _ hStoK).trans
        ((hCg _ _ _ _ _ hCgOk).trans (mulDiv64Sat_cpiPres _ _ _ _ _ _ hMul)))
    · rcases ite_sol_cases hNW with hLoss | hEqK
      · rcases (bind_ok_iff ..).mp hLoss with ⟨loss, s1, hCeil, hLoss⟩
        rcases (bind_ok_iff ..).mp hLoss with ⟨⟨pp', sf'⟩, s2, hF, hLoss⟩
        have hAfterWd : ∀ (s3 : SvmState), (do
            storeU64 (Program.legPtrAt fData slotIdx) LegOff.entryK (s.readU64 (mData + if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
            let pp'' ← Program.realizeWinnerPnl dData mData fData pp'
            storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl pp''
            Program.syncLegMargins mData fData slotIdx curSlot
            pure sf') s3 = .ok sf s' → s'.cpiHandler = s3.cpiHandler := fun s3 h3 => by
          rcases (bind_ok_iff ..).mp h3 with ⟨_, s4, hStoK, hT⟩
          exact (hTail pp' sf' _ _ _ hT).trans (SvmCpiPres.storeU64 _ _ _ _ _ _ hStoK)
        rcases ite_sol_cases hLoss with hSf | hNoSf
        · have hSf := bind_loadU8_ok hSf
          have hSf := bind_loadU64_ok hSf
          rcases ite_sol_cases hSf with hWd | hNoWd
          · rcases (bind_ok_iff ..).mp hWd with ⟨_, s3, hStoWd, h3⟩
            exact (hAfterWd s3 h3).trans ((SvmCpiPres.storeU8 _ _ _ _ _ _ hStoWd).trans ((hFw _ _ _ _ _ _ hF).trans (mulDiv64CeilSat_cpiPres _ _ _ _ _ _ hCeil)))
          · exact (hAfterWd s2 hNoWd).trans ((hFw _ _ _ _ _ _ hF).trans (mulDiv64CeilSat_cpiPres _ _ _ _ _ _ hCeil))
        · exact (hAfterWd s2 hNoSf).trans ((hFw _ _ _ _ _ _ hF).trans (mulDiv64CeilSat_cpiPres _ _ _ _ _ _ hCeil))
      · rcases (bind_ok_iff ..).mp hEqK with ⟨_, s1, hStoK, hT⟩
        exact (hTail _ 0 _ _ _ hT).trans (SvmCpiPres.storeU64 _ _ _ _ _ _ hStoK)
  · exact hTail _ 0 _ _ _ hSkip

private theorem checkAllLegsFreshLoop_cpiHandler (fData freshCtx curSlot idx : UInt64) (requireLocked : Bool)
    (s s' : SvmState) (h : Program.checkAllLegsFreshLoop fData freshCtx curSlot idx requireLocked s = .ok () s') :
    s'.cpiHandler = s.cpiHandler := by
  have hDL : ∀ a, SvmCpiPres (AccountView.dataLen a) := fun _ _ _ _ hdl => by
    unfold AccountView.dataLen rawLoadU64 at hdl; cases hdl; rfl
  have hVerMkt : ∀ lp mkt progId, SvmCpiPres (Program.verifyLegFreshAgainstMkt fData lp mkt progId curSlot requireLocked) := fun _ _ _ =>
    SvmCpiPres.bind (SvmCpiPres.of_pureM (pureM_prog_requireKeyEq _ _ _)) fun _ =>
    SvmCpiPres.bind (hDL _) fun _ => SvmCpiPres.bind (SvmCpiPres.require _ _) fun _ =>
    SvmCpiPres.bind (SvmCpiPres.loadU32 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.require _ _) fun _ =>
    SvmCpiPres.bind (SvmCpiPres.loadU8 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ =>
    SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.loadU8 _ _) fun _ =>
    SvmCpiPres.ite _
      (SvmCpiPres.bind (SvmCpiPres.require _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.require _ _) fun _ =>
       SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.loadU8 _ _) fun _ =>
       SvmCpiPres.bind (SvmCpiPres.require _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ =>
       SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ =>
       SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ =>
       SvmCpiPres.bind (SvmCpiPres.md _ _ _) fun _ => SvmCpiPres.bind (computeMarginWithFloor_cpiPres _ _ _ _) fun _ =>
       SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.require _ _)
      (SvmCpiPres.bind (SvmCpiPres.require _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ =>
       SvmCpiPres.bind (mulDiv64CeilSat_cpiPres _ _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ =>
       SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.cadd _ _) fun _ =>
       SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.cadd _ _) fun _ =>
       SvmCpiPres.require _ _)
  have hVerCtx : ∀ lp, SvmCpiPres (Program.verifyLegMktFresh fData lp freshCtx curSlot requireLocked) := fun lp =>
    SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun progId => SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun mktArr =>
    SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun nArr => SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun trailStart =>
    SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun trailCnt =>
    let hJp2 : ∀ mFound : UInt64, SvmCpiPres _ := fun mFound => SvmCpiPres.bind (SvmCpiPres.require _ _) fun _ => hVerMkt lp mFound progId
    let hJp1 : ∀ m1 : UInt64, SvmCpiPres _ := fun m1 =>
      SvmCpiPres.ite _ (SvmCpiPres.bind (SvmCpiPres.pure m1) hJp2)
        (SvmCpiPres.ite _ (SvmCpiPres.bind (SvmCpiPres.of_pureM (findMktInTrailLoop_pure trailStart (lp + LegOff.market) trailCnt)) hJp2)
          (SvmCpiPres.bind (SvmCpiPres.pure 0) hJp2))
    SvmCpiPres.ite _ (SvmCpiPres.bind (SvmCpiPres.of_pureM (findMktInArrLoop_pure mktArr (lp + LegOff.market) 0 nArr)) hJp1)
      (SvmCpiPres.bind (SvmCpiPres.pure 0) hJp1)
  have hLoop : ∀ (n : Nat) (i : UInt64), (MAX_LEGS - i).toNat = n →
      SvmCpiPres (Program.checkAllLegsFreshLoop fData freshCtx curSlot i requireLocked) := by
    intro n; induction n with
    | zero =>
      intro i hn; unfold Program.checkAllLegsFreshLoop
      by_cases hge : i ≥ MAX_LEGS
      · simp only [hge, ↓reduceDIte]; exact SvmCpiPres.pure ()
      · exfalso; have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr h)
        rw [u64_sub_toNat_noWrap (by omega)] at hn; omega
    | succ k ih =>
      intro i hn; unfold Program.checkAllLegsFreshLoop
      by_cases hge : i ≥ MAX_LEGS
      · simp only [hge, ↓reduceDIte]; exact SvmCpiPres.pure ()
      · simp only [hge, ↓reduceDIte]
        have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr h)
        have hSub : (MAX_LEGS - (i + 1)).toNat = k := by
          have h1 : (1 : UInt64).toNat = 1 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl
          have hAdd : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
          rw [u64_sub_toNat_noWrap (by omega)] at hn; rw [u64_sub_toNat_noWrap (by omega), hAdd]; omega
        refine SvmCpiPres.bind (SvmCpiPres.loadU8 _ _) fun _ => SvmCpiPres.dite _
          (fun _ => SvmCpiPres.bind (SvmCpiPres.loadU8 _ _) fun _ => SvmCpiPres.dite _
            (fun _ => SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.require _ _) fun _ =>
              SvmCpiPres.dite _
                (fun _ => SvmCpiPres.bind (SvmCpiPres.loadU8 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ =>
                  SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ => SvmCpiPres.bind (SvmCpiPres.require _ _) fun _ =>
                  SvmCpiPres.dite _ (fun _ => SvmCpiPres.bind (hVerCtx _) fun _ => ih (i + 1) hSub) (fun _ => ih (i + 1) hSub))
                (fun _ => SvmCpiPres.dite _ (fun _ => SvmCpiPres.bind (hVerCtx _) fun _ => ih (i + 1) hSub) (fun _ => ih (i + 1) hSub)))
            (fun _ => ih (i + 1) hSub))
          (fun _ => ih (i + 1) hSub)
  exact hLoop (MAX_LEGS - idx).toNat idx rfl s () s' h

private def Op12FeeFootprint (dData fData slotIdx : Ptr) (vaultPda liqTok : AccountView) (hasFee : Bool) : UInt64 → Prop :=
  fun x =>
    inSpan (dData + DexOff.totalCapital) 8 x ∨
    inSpan (dData + DexOff.vaultBalance) 8 x ∨
    inSpan (fData + PflOff.capital) 8 x ∨
    inSpan (fData + PflOff.totalLockedMm) 8 x ∨
    inSpan (Program.legPtrAt fData slotIdx + LegOff.lockedMm) 8 x ∨
    (hasFee = true ∧
      (inSpan (AccountView.dataPtr vaultPda + 64) 65 x ∨
       inSpan (AccountView.dataPtr liqTok + 64) 8 x ∨
       inSpan (vaultPda + ABI.accLamportsOffset) 8 x ∨
       inSpan (liqTok + ABI.accLamportsOffset) 8 x))

private def Op12WriteFootprint (dData mData fData lData : Ptr) (vaultPda liqTok : AccountView)
    (hasLiq hasFee : Bool) : UInt64 → Prop :=
  fun x =>
    inSpan dData DexOff.size x ∨
    inSpan mData MktOff.size x ∨
    inSpan fData PflOff.size x ∨
    (hasLiq = true ∧ inSpan lData PflOff.size x) ∨
    (hasFee = true ∧
      (inSpan (AccountView.dataPtr vaultPda + 64) 65 x ∨
       inSpan (AccountView.dataPtr liqTok + 64) 8 x ∨
       inSpan (vaultPda + ABI.accLamportsOffset) 8 x ∨
       inSpan (liqTok + ABI.accLamportsOffset) 8 x))

private theorem op12_trail_split
    {n : UInt64} {mode : UInt8} {tokProg : AccountView}
    {k : UInt64 × UInt64 → SolanaM Unit} {s sPost : SvmState}
    (hok : (if mode == 1 then do
        SolanaM.require (n >= 9) Err.notEnoughAccountKeys
        let lpTmp ← AccountView.nextCursor tokProg
        let loTmp ← AccountView.nextCursor lpTmp
        if (if n > 9 then n - 9 else 0) > 0 then do
          let ts ← AccountView.nextCursor loTmp
          let __x ← pure (ts, if n > 9 then n - 9 else 0)
          k __x
        else do
          let ts ← pure 0
          let __x ← pure (ts, if n > 9 then n - 9 else 0)
          k __x
      else do
        if (if n > 7 then n - 7 else 0) > 0 then do
          let ts ← AccountView.nextCursor tokProg
          let __x ← pure (ts, if n > 7 then n - 7 else 0)
          k __x
        else do
          let ts ← pure 0
          let __x ← pure (ts, if n > 7 then n - 7 else 0)
          k __x) s = .ok () sPost) :
    ∃ trailStart trailCnt, k (trailStart, trailCnt) s = .ok () sPost := by
  rcases ite_sol_cases hok with hM1 | hM0
  · have hM1 := (bind_require_ok hM1).2
    rcases bind_pureM_ok (PureM.nextCursor _) hM1 with ⟨lpTmp, _, hM1⟩
    rcases bind_pureM_ok (PureM.nextCursor _) hM1 with ⟨loTmp, _, hM1⟩
    rcases ite_sol_cases hM1 with hTc | hTc0
    · rcases bind_pureM_ok (PureM.nextCursor _) hTc with ⟨ts, _, hTc⟩
      rw [bind_ok_iff] at hTc; rcases hTc with ⟨_, _, hP, hR⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨rfl, rfl⟩
      exact ⟨_, _, hR⟩
    · rcases (bind_ok_iff ..).mp hTc0 with ⟨ts, _, hP0, hTc0⟩; rw [pure_ok_iff] at hP0; rcases hP0 with ⟨rfl, rfl⟩
      rw [bind_ok_iff] at hTc0; rcases hTc0 with ⟨_, _, hP1, hR⟩; rw [pure_ok_iff] at hP1; rcases hP1 with ⟨rfl, rfl⟩
      exact ⟨_, _, hR⟩
  · rcases ite_sol_cases hM0 with hTc | hTc0
    · rcases bind_pureM_ok (PureM.nextCursor _) hTc with ⟨ts, _, hTc⟩
      rw [bind_ok_iff] at hTc; rcases hTc with ⟨_, _, hP, hR⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨rfl, rfl⟩
      exact ⟨_, _, hR⟩
    · rcases (bind_ok_iff ..).mp hTc0 with ⟨ts, _, hP0, hTc0⟩; rw [pure_ok_iff] at hP0; rcases hP0 with ⟨rfl, rfl⟩
      rw [bind_ok_iff] at hTc0; rcases hTc0 with ⟨_, _, hP1, hR⟩; rw [pure_ok_iff] at hP1; rcases hP1 with ⟨rfl, rfl⟩
      exact ⟨_, _, hR⟩

private theorem op12_alloc8_store_spec (s : SvmState) (v0 : UInt64)
    (hSp : StackRoom s 900)
    {k : Ptr → SolanaM α} {res : α} {sEnd : SvmState}
    (hRun : (do
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 v0
      k mktArr) s = .ok res sEnd) :
    ∃ mktArr sMid, AccMemUnchanged s sMid ∧ StackStep s sMid 8 ∧ sMid.cpiHandler = s.cpiHandler ∧
      k mktArr sMid = .ok res sEnd := by
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨mktArr, sa, hAl, hRun⟩
  rw [stackAlloc_ok_iff, show ((8 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 8 by decide] at hAl
  rcases hAl with ⟨rfl, rfl⟩
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, sb, hSt, hRun⟩; rw [storeU64_ok_iff] at hSt
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hSp1 : 900 ≤ s.stackSp.toNat := hSp.1
  have hSub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hSp2 : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := hSp.2
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hAdd0 : s.stackSp - 8 + 0 = s.stackSp - 8 := UInt64.add_zero _
  refine ⟨s.stackSp - 8, sb, fun x hx => ?_, ?_, ?_, hRun⟩
  · rw [hSt, hAdd0]
    exact mem_writeU64_outside_span _ _ x _ (by omega) fun hin => by unfold inSpan at hin; rw [hSub, h8n] at hin; omega
  · rw [hSt]; dsimp only [StackStep]; rw [writeU64_stackSp, hSub]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩
  · rw [hSt]; rfl

private theorem op12_alloc40_store5_spec (s : SvmState) (v0 v1 v2 v3 v4 : UInt64)
    (hSp : StackRoom s 892)
    {k : Ptr → SolanaM α} {res : α} {sEnd : SvmState}
    (hRun : (do
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 v0
      storeU64 freshCtx 8 v1
      storeU64 freshCtx 16 v2
      storeU64 freshCtx 24 v3
      storeU64 freshCtx 32 v4
      k freshCtx) s = .ok res sEnd) :
    ∃ sCtx, AccMemUnchanged s sCtx ∧ StackStep s sCtx 40 ∧ sCtx.cpiHandler = s.cpiHandler ∧
      k (s.stackSp - 40) sCtx = .ok res sEnd := by
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨freshCtx, s0, hAl, hRun⟩
  rw [stackAlloc_ok_iff, show ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 by decide] at hAl
  rcases hAl with ⟨rfl, rfl⟩
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, sa, hWa, hRun⟩; rw [storeU64_ok_iff] at hWa
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, sb, hWb, hRun⟩; rw [storeU64_ok_iff] at hWb
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, sc, hWc, hRun⟩; rw [storeU64_ok_iff] at hWc
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, sd, hWd, hRun⟩; rw [storeU64_ok_iff] at hWd
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, se, hWe, hRun⟩; rw [storeU64_ok_iff] at hWe
  subst se; subst sd; subst sc; subst sb; subst sa
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have hSp1 : 892 ≤ s.stackSp.toNat := hSp.1
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by omega)
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hNW : ∀ o : UInt64, o.toNat + 8 ≤ 40 → ((s.stackSp - 40) + o).toNat + 8 ≤ 2 ^ 64 ∧ ((s.stackSp - 40) + o).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    intro o ho
    have hSp2 : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := hSp.2
    have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h8n : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by rw [hSub]; omega), hSub]; omega
  refine ⟨_, fun x hx => ?_, ?_, ?_, hRun⟩
  · have h8n : (8 : UInt64).toNat = 8 := rfl
    rw [mem_writeU64_outside_span _ _ x _ (hNW 32 (by decide)).1 (fun hin => by unfold inSpan at hin; have := (hNW 32 (by decide)).2; omega),
        mem_writeU64_outside_span _ _ x _ (hNW 24 (by decide)).1 (fun hin => by unfold inSpan at hin; have := (hNW 24 (by decide)).2; omega),
        mem_writeU64_outside_span _ _ x _ (hNW 16 (by decide)).1 (fun hin => by unfold inSpan at hin; have := (hNW 16 (by decide)).2; omega),
        mem_writeU64_outside_span _ _ x _ (hNW 8 (by decide)).1 (fun hin => by unfold inSpan at hin; have := (hNW 8 (by decide)).2; omega),
        mem_writeU64_outside_span _ _ x _ (hNW 0 (by decide)).1 (fun hin => by unfold inSpan at hin; have := (hNW 0 (by decide)).2; omega)]
  · dsimp only [StackStep]; simp only [writeU64_stackSp]
    rw [hSub]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩
  · rfl

private theorem op12_fee_transfer_section
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {dData fData slotIdx : Ptr}
    {dex tokProg mint vaultPda liqTok : AccountView}
    {liqFee freeCap legLock : UInt64} {k : SolanaM Unit}
    (hd : DexPtrValid dData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    {s3 sPost : SvmState}
    (hCpiEq : s3.cpiHandler = hCpi)
    (hSp : StackRoom s3 588)
    (hTok : accKey s3 tokProg = splTokenProgId)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 ≤ 2 ^ 64)
    (hSrcOk : ACC_MEM_LO.toNat ≤ vaultPda.toNat ∧ vaultPda.toNat + 88 + (s3.readU64 (vaultPda + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ liqTok.toNat ∧ liqTok.toNat + 88 + (s3.readU64 (liqTok + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hNoSlotHdr : ∀ x, (inSpan dData DexOff.size x ∨ PflMutableFootprint fData x) →
      ¬ inSpan (tokProg + ABI.accKeyOffset) 32 x ∧
      ¬ inSpan (vaultPda + ABI.accDataLenOffset) 8 x ∧ ¬ inSpan (liqTok + ABI.accDataLenOffset) 8 x ∧
      ¬ inSpan (vaultPda + ABI.accOwnerOffset) 32 x ∧ ¬ inSpan (liqTok + ABI.accOwnerOffset) 32 x)
    (hok : (if liqFee > 0 then
        let feeFree := if liqFee < freeCap then liqFee else freeCap
        let feeLock := liqFee - feeFree
        (if feeFree > 0 then
          storeU64 fData PflOff.capital (freeCap - feeFree) >>= fun _ =>
            if feeLock > 0 then
              storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (legLock - feeLock) >>= fun _ =>
                Program.subU64At fData PflOff.totalLockedMm feeLock >>= fun _ =>
                  Program.subU64At dData DexOff.totalCapital liqFee >>= fun _ =>
                    Program.subU64At dData DexOff.vaultBalance liqFee >>= fun _ =>
                      loadU8 dData DexOff.decimals >>= fun dec =>
                        loadU8 dData DexOff.vaultBump >>= fun bump =>
                          CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump >>= fun _ =>
                            k
            else
              Program.subU64At dData DexOff.totalCapital liqFee >>= fun _ =>
                Program.subU64At dData DexOff.vaultBalance liqFee >>= fun _ =>
                  loadU8 dData DexOff.decimals >>= fun dec =>
                    loadU8 dData DexOff.vaultBump >>= fun bump =>
                      CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump >>= fun _ =>
                        k
        else
          if feeLock > 0 then
            storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (legLock - feeLock) >>= fun _ =>
              Program.subU64At fData PflOff.totalLockedMm feeLock >>= fun _ =>
                Program.subU64At dData DexOff.totalCapital liqFee >>= fun _ =>
                  Program.subU64At dData DexOff.vaultBalance liqFee >>= fun _ =>
                    loadU8 dData DexOff.decimals >>= fun dec =>
                      loadU8 dData DexOff.vaultBump >>= fun bump =>
                        CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump >>= fun _ =>
                          k
          else
            Program.subU64At dData DexOff.totalCapital liqFee >>= fun _ =>
              Program.subU64At dData DexOff.vaultBalance liqFee >>= fun _ =>
                loadU8 dData DexOff.decimals >>= fun dec =>
                  loadU8 dData DexOff.vaultBump >>= fun bump =>
                    CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump >>= fun _ =>
                      k)
      else k) s3 = .ok () sPost) :
    ∃ (hasFee : Bool) (sFee : SvmState),
      StackStep s3 sFee 488 ∧
      sFee.cpiHandler = s3.cpiHandler ∧
      (hasFee = true → accOwner s3 vaultPda = splTokenProgId ∧ accOwner s3 liqTok = splTokenProgId ∧
        s3.readU64 (vaultPda + ABI.accDataLenOffset) = 165 ∧ s3.readU64 (liqTok + ABI.accDataLenOffset) = 165) ∧
      memEqOutside sFee.mem s3.mem (MemStackOr (Op12FeeFootprint dData fData slotIdx vaultPda liqTok hasFee)) ∧
      k sFee = .ok () sPost := by
  by_cases hFeePos : liqFee > 0
  · simp only [hFeePos, ↓reduceIte] at hok
    let feeFree := if liqFee < freeCap then liqFee else freeCap
    let feeLock := liqFee - feeFree
    have h4 : ∃ s4 : SvmState, memEqOutside s4.mem s3.mem (inSpan (fData + PflOff.capital) 8) ∧
        s4.stackSp = s3.stackSp ∧ s4.cpiHandler = s3.cpiHandler ∧
        (if feeLock > 0 then
          storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (legLock - feeLock) >>= fun _ =>
            Program.subU64At fData PflOff.totalLockedMm feeLock >>= fun _ =>
              Program.subU64At dData DexOff.totalCapital liqFee >>= fun _ =>
                Program.subU64At dData DexOff.vaultBalance liqFee >>= fun _ =>
                  loadU8 dData DexOff.decimals >>= fun dec =>
                    loadU8 dData DexOff.vaultBump >>= fun bump =>
                      CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump >>= fun _ =>
                        k
        else
          Program.subU64At dData DexOff.totalCapital liqFee >>= fun _ =>
            Program.subU64At dData DexOff.vaultBalance liqFee >>= fun _ =>
              loadU8 dData DexOff.decimals >>= fun dec =>
                loadU8 dData DexOff.vaultBump >>= fun bump =>
                  CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump >>= fun _ =>
                    k) s4 = .ok () sPost := by
      rcases ite_sol_cases hok with hFf | hNoFf
      · rw [bind_ok_iff] at hFf; rcases hFf with ⟨_, s4, hW4, hNext⟩; rw [storeU64_ok_iff] at hW4
        have hNW : (fData + PflOff.capital).toNat + 8 ≤ 2 ^ 64 := (hf.off_noWrap (by decide) (by decide)).2.1
        refine ⟨s4, fun x hx => by rw [hW4]; exact mem_writeU64_outside_span _ _ x _ hNW hx, ?_, ?_, hNext⟩ <;> (rw [hW4]; rfl)
      · exact ⟨s3, memEqOutside_refl _ _, rfl, rfl, hNoFf⟩
    rcases h4 with ⟨s4, hM34, hSp34, hC34, hNext⟩
    have h5 : ∃ s5 : SvmState, memEqOutside s5.mem s4.mem (fun x => inSpan (Program.legPtrAt fData slotIdx + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) ∧
        s5.stackSp = s4.stackSp ∧ s5.cpiHandler = s4.cpiHandler ∧
        (do
          Program.subU64At dData DexOff.totalCapital liqFee
          Program.subU64At dData DexOff.vaultBalance liqFee
          let dec ← loadU8 dData DexOff.decimals
          let bump ← loadU8 dData DexOff.vaultBump
          CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump
          k) s5 = .ok () sPost := by
      rcases ite_sol_cases hNext with hFl | hNoFl
      · rw [bind_ok_iff] at hFl; rcases hFl with ⟨_, s5a, hW1, hFl⟩; rw [storeU64_ok_iff] at hW1
        rw [bind_ok_iff] at hFl; rcases hFl with ⟨_, s5, hSub, hRest⟩
        have ⟨hMSub, hSpSub, _⟩ := subU64At_step hf (by decide) hSub
        have hLpV := legPtrAt_spanValid hf hIdx
        have hNWL : (Program.legPtrAt fData slotIdx + LegOff.lockedMm).toNat + 8 ≤ 2 ^ 64 := (hLpV.off_noWrap (by decide) (by decide)).2.1
        refine ⟨s5, fun x hx => ?_, ?_, ?_, hRest⟩
        · exact (hMSub x fun h => hx (Or.inr h)).trans (by rw [hW1]; exact mem_writeU64_outside_span _ _ x _ hNWL fun h => hx (Or.inl h))
        · rw [hSpSub, hW1]; rfl
        · exact (SvmCpiPres.sub64 _ _ _ _ _ _ hSub).trans (by rw [hW1]; rfl)
      · exact ⟨s4, memEqOutside_refl _ _, rfl, rfl, hNoFl⟩
    rcases h5 with ⟨s5, hM45, hSp45, hC45, hRest⟩
    rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s6a, hSubC, hRest⟩
    have ⟨hMC, hSpC, _⟩ := subU64At_step hd (by decide) hSubC
    rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, s6, hSubV, hRest⟩
    have ⟨hMV, hSpV, _⟩ := subU64At_step hd (by decide) hSubV
    have hRest := bind_loadU8_ok hRest
    have hRest := bind_loadU8_ok hRest
    rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, sFee, hTr, hJp⟩
    have hSpPreTr : StackRoom s6 448 := by
      refine ⟨?_, ?_⟩ <;> (rw [hSpV, hSpC, hSp45, hSp34]; have := hSp.1; have := hSp.2; omega)
    have hM36 : memEqOutside s6.mem s3.mem (fun x =>
        inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (dData + DexOff.vaultBalance) 8 x ∨
        inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
        inSpan (Program.legPtrAt fData slotIdx + LegOff.lockedMm) 8 x) := fun x hx => by
      have hNotD : ¬ inSpan (dData + DexOff.totalCapital) 8 x ∧ ¬ inSpan (dData + DexOff.vaultBalance) 8 x :=
        ⟨fun h => hx (Or.inl h), fun h => hx (Or.inr (Or.inl h))⟩
      have hNotCap : ¬ inSpan (fData + PflOff.capital) 8 x := fun h => hx (Or.inr (Or.inr (Or.inl h)))
      have hNotTL : ¬ inSpan (fData + PflOff.totalLockedMm) 8 x := fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hNotLoc : ¬ inSpan (Program.legPtrAt fData slotIdx + LegOff.lockedMm) 8 x := fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr h))))
      rw [hMV x hNotD.2, hMC x hNotD.1, hM45 x (fun h => h.elim hNotLoc hNotTL), hM34 x hNotCap]
    have hNoSlot36 : ∀ p len : UInt64,
        (∀ x, (inSpan dData DexOff.size x ∨ PflMutableFootprint fData x) → ¬ inSpan p len x) →
        (p.toNat + len.toNat ≤ 2 ^ 64) →
        ∀ x, inSpan p len x → s6.mem x = s3.mem x := fun p len hDisj _ x hx => by
      refine hM36 x fun hf2 => ?_
      rcases hf2 with h | h | h | h | h
      · exact hDisj x (Or.inl (hd.inSpan_sub (by decide) h)) hx
      · exact hDisj x (Or.inl (hd.inSpan_sub (by decide) h)) hx
      · exact hDisj x (Or.inr (Or.inr (Or.inl h))) hx
      · exact hDisj x (Or.inr (Or.inl h)) hx
      · have hLpV := legPtrAt_spanValid hf hIdx
        exact hDisj x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hf hIdx (hLpV.inSpan_sub (by decide) h))))))) hx
    have hTok6 : accKey s6 tokProg = splTokenProgId := by
      have h8 : ABI.accKeyOffset.toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
      have hKNW := keyPtr_toNat_of_lt (a := tokProg) (by omega)
      have hKA := u64_add_toNat_noWrap (a := tokProg) (b := ABI.accKeyOffset) (by omega)
      have hKNW32 : (AccountView.keyPtr tokProg).toNat + 32 ≤ 2 ^ 64 := by rw [hKNW]; omega
      have hKA32 : (tokProg + ABI.accKeyOffset).toNat + 32 ≤ 2 ^ 64 := by rw [hKA, h8]; omega
      exact (readPubkey_eq_of_memEqRange hKNW32 (hNoSlot36 (tokProg + ABI.accKeyOffset) 32
        (fun x hx => (hNoSlotHdr x hx).1) hKA32)).trans hTok
    have hDL6 : ∀ (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 + (s3.readU64 (acc + ABI.accDataLenOffset)).toNat < 2 ^ 64 →
        (∀ x, (inSpan dData DexOff.size x ∨ PflMutableFootprint fData x) → ¬ inSpan (acc + ABI.accDataLenOffset) 8 x) →
        s6.readU64 (acc + ABI.accDataLenOffset) = s3.readU64 (acc + ABI.accDataLenOffset) := fun acc hLo hLt hDisj => by
      have h80 : (acc + ABI.accDataLenOffset).toNat = acc.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      exact readU64_eq_of_memEqRange (by rw [h80]; omega) (hNoSlot36 _ 8 hDisj (by rw [h80]; omega))
    have hSrcLen6 := hDL6 vaultPda hSrcOk.1 hSrcOk.2 (fun x hx => (hNoSlotHdr x hx).2.1)
    have hDstLen6 := hDL6 liqTok hDstOk.1 hDstOk.2 (fun x hx => (hNoSlotHdr x hx).2.2.1)
    have hCpi6 : s6.cpiHandler = hCpi :=
      (SvmCpiPres.sub64 _ _ _ _ _ _ hSubV).trans ((SvmCpiPres.sub64 _ _ _ _ _ _ hSubC).trans (hC45.trans (hC34.trans hCpiEq)))
    have ⟨hSpTr, hCpiTr, hSrcOwn6, hDstOwn6, hSrcLen6Is, hDstLen6Is, hMemTr⟩ := tokenTransferCheckedSigned_perc_frame hPol tokProg vaultPda mint liqTok vaultPda
      liqFee _ TAG_DEX_VAULT (AccountView.keyPtr dex) _ s6 sFee hCpi6 hSpPreTr.1 hSpPreTr.2 hTok6
      ⟨hSrcOk.1, by rw [hSrcLen6]; exact hSrcOk.2⟩ ⟨hDstOk.1, by rw [hDstLen6]; exact hDstOk.2⟩ hTokOk hTr
    have hSrcLen3Is : s3.readU64 (vaultPda + ABI.accDataLenOffset) = 165 := hSrcLen6.symm.trans hSrcLen6Is
    have hDstLen3Is : s3.readU64 (liqTok + ABI.accDataLenOffset) = 165 := hDstLen6.symm.trans hDstLen6Is
    have hSrcOwn3 : accOwner s3 vaultPda = splTokenProgId := by
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
      have hONW := ownerPtr_toNat_of_lt (a := vaultPda) (by omega)
      have hOA := u64_add_toNat_noWrap (a := vaultPda) (b := ABI.accOwnerOffset) (by omega)
      have hONW32 : (AccountView.ownerPtr vaultPda).toNat + 32 ≤ 2 ^ 64 := by rw [hONW]; omega
      have hOA32 : (vaultPda + ABI.accOwnerOffset).toNat + 32 ≤ 2 ^ 64 := by rw [hOA, h40]; omega
      exact (readPubkey_eq_of_memEqRange hONW32 (hNoSlot36 (vaultPda + ABI.accOwnerOffset) 32
        (fun x hx => (hNoSlotHdr x hx).2.2.2.1) hOA32)).symm.trans hSrcOwn6
    have hDstOwn3 : accOwner s3 liqTok = splTokenProgId := by
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
      have hONW := ownerPtr_toNat_of_lt (a := liqTok) (by omega)
      have hOA := u64_add_toNat_noWrap (a := liqTok) (b := ABI.accOwnerOffset) (by omega)
      have hONW32 : (AccountView.ownerPtr liqTok).toNat + 32 ≤ 2 ^ 64 := by rw [hONW]; omega
      have hOA32 : (liqTok + ABI.accOwnerOffset).toNat + 32 ≤ 2 ^ 64 := by rw [hOA, h40]; omega
      exact (readPubkey_eq_of_memEqRange hONW32 (hNoSlot36 (liqTok + ABI.accOwnerOffset) 32
        (fun x hx => (hNoSlotHdr x hx).2.2.2.2) hOA32)).symm.trans hDstOwn6
    have hStFee : StackStep s3 sFee 488 := by
      have h448 : (448 : UInt64).toNat = 448 := rfl
      have hSub448 : (s6.stackSp - 448).toNat = s6.stackSp.toNat - 448 := by
        rw [hSpV, hSpC, hSp45, hSp34]; exact u64_sub_toNat_noWrap (by have := hSp.1; omega)
      dsimp only [StackStep]; rw [hSpTr, hSub448, hSpV, hSpC, hSp45, hSp34]
      exact ⟨by have := hSp.1; omega, by have := hSp.2; omega⟩
    have hMemFee : memEqOutside sFee.mem s3.mem (MemStackOr (Op12FeeFootprint dData fData slotIdx vaultPda liqTok true)) := fun x hx => by
      have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)
      have hNTr := hMemTr x hxLo
        (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl h⟩)))))))
        (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl h)⟩)))))))
        (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl h))⟩)))))))
        (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr h))⟩)))))))
      refine hNTr.trans (hM36 x fun hf2 => hx (Or.inr ?_))
      rcases hf2 with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    exact ⟨true, sFee, hStFee, (hCpiTr.trans hCpi6).trans hCpiEq.symm,
      fun _ => ⟨hSrcOwn3, hDstOwn3, hSrcLen3Is, hDstLen3Is⟩, hMemFee, hJp⟩
  · simp only [hFeePos, ↓reduceIte] at hok
    exact ⟨false, s3, StackStep.refl s3 488, rfl, (fun h => by cases h), memEqOutside_refl _ _, hok⟩

private theorem handleLiquidate_fee_section
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {n mkt pidPtr dData mData fData slotIdx curSlot reqQty rawB shortfall : UInt64}
    {mode side : UInt8}
    {dex tokProg mint vaultPda liqTok : AccountView}
    {jp : UInt64 → Ptr → SolanaM Unit}
    (hd : DexPtrValid dData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hRawBPos : 0 < rawB.toNat)
    {s2 sPost : SvmState}
    (hCpiEq : s2.cpiHandler = hCpi)
    (hSp : StackRoom s2 900)
    (hTok : accKey s2 tokProg = splTokenProgId)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 ≤ 2 ^ 64)
    (hSrcOk : ACC_MEM_LO.toNat ≤ vaultPda.toNat ∧ vaultPda.toNat + 88 + (s2.readU64 (vaultPda + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ liqTok.toNat ∧ liqTok.toNat + 88 + (s2.readU64 (liqTok + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hNoSlotHdr : ∀ x, (inSpan dData DexOff.size x ∨ PflMutableFootprint fData x) →
      ¬ inSpan (tokProg + ABI.accKeyOffset) 32 x ∧
      ¬ inSpan (vaultPda + ABI.accDataLenOffset) 8 x ∧ ¬ inSpan (liqTok + ABI.accDataLenOffset) 8 x ∧
      ¬ inSpan (vaultPda + ABI.accOwnerOffset) 32 x ∧ ¬ inSpan (liqTok + ABI.accOwnerOffset) 32 x)
    (hok : (do
      let lp := Program.legPtrAt fData slotIdx
      let freeCap ← loadU64 fData PflOff.capital
      let legLock ← loadU64 lp LegOff.lockedMm
      let legMm   ← loadU64 lp LegOff.cachedMm
      let posPnl  ← loadU64 lp LegOff.posPnl
      let rawClose := if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB else reqQty
      let remRaw   := rawB - rawClose
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 mkt
      let (trailStart, trailCnt) ← if mode == 1 then do
          SolanaM.require (n >= 9) Err.notEnoughAccountKeys
          let lpTmp ← AccountView.nextCursor tokProg
          let loTmp ← AccountView.nextCursor lpTmp
          let tc := if n > 9 then n - 9 else 0
          let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure 0
          pure (ts, tc)
        else do
          let tc := if n > 7 then n - 7 else 0
          let ts ← if tc > 0 then AccountView.nextCursor tokProg else pure 0
          pure (ts, tc)
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0  pidPtr
      storeU64 freshCtx 8  mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 trailStart
      storeU64 freshCtx 32 trailCnt
      Program.checkAllLegsFreshLoop fData freshCtx curSlot 0 false
      let availCap ← checkedAdd64 freeCap legLock
      let eq ← checkedAdd64 availCap posPnl
      SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
      SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
      let markP ← loadU64 mData MktOff.markPrice
      let adlSide ← loadU64 mData (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
      let closeEff ← Math.mulDiv64 rawClose adlSide ADL_ONE
      let notional ← Math.mulDiv64Ceil closeEff markP POS_SCALE
      let maxFee ← Math.mulDiv64 notional (← loadU64 mData MktOff.liqFeeBps) BPS_DEN
      let liqFee := if maxFee < availCap then maxFee else availCap
      if remRaw > 0 then
        let minMm  ← loadU64 mData MktOff.minMm
        let mmBps  ← loadU64 mData MktOff.mmBps
        let remEff ← Math.mulDiv64 remRaw adlSide ADL_ONE
        let remMm  ← Program.computeMarginWithFloor remEff markP mmBps minMm
        let postAvail := availCap - liqFee
        let postEq ← checkedAdd64 postAvail posPnl
        SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
      if liqFee > 0 then
        let feeFree := if liqFee < freeCap then liqFee else freeCap
        let feeLock := liqFee - feeFree
        if feeFree > 0 then
          storeU64 fData PflOff.capital (freeCap - feeFree)
        if feeLock > 0 then
          storeU64 lp LegOff.lockedMm (legLock - feeLock)
          Program.subU64At fData PflOff.totalLockedMm feeLock
        Program.subU64At dData DexOff.totalCapital liqFee
        Program.subU64At dData DexOff.vaultBalance liqFee
        let dec  ← loadU8 dData DexOff.decimals
        let bump ← loadU8 dData DexOff.vaultBump
        CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump
      jp rawClose freshCtx) s2 = .ok () sPost) :
    ∃ (hasFee : Bool) (rawClose : UInt64) (freshCtx : Ptr) (sFee : SvmState),
      0 < rawClose.toNat ∧ rawClose.toNat ≤ rawB.toNat ∧
      (mode == 1 ∨ 0 < shortfall.toNat) ∧
      StackStep s2 sFee 800 ∧
      sFee.cpiHandler = s2.cpiHandler ∧
      (hasFee = true → accOwner s2 vaultPda = splTokenProgId ∧ accOwner s2 liqTok = splTokenProgId ∧
        s2.readU64 (vaultPda + ABI.accDataLenOffset) = 165 ∧ s2.readU64 (liqTok + ABI.accDataLenOffset) = 165) ∧
      memEqOutside sFee.mem s2.mem (MemStackOr (Op12FeeFootprint dData fData slotIdx vaultPda liqTok hasFee)) ∧
      jp rawClose freshCtx sFee = .ok () sPost := by
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  dsimp only at hok
  let freeCap := s2.readU64 (fData + PflOff.capital)
  let legLock := s2.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)
  let legMm := s2.readU64 (Program.legPtrAt fData slotIdx + LegOff.cachedMm)
  let posPnl := s2.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)
  let rawClose := if (decide (shortfall > 0) || freeCap == 0 && legLock == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) = true then rawB else reqQty
  let remRaw := rawB - rawClose
  have hRawCloseBounds : 0 < rawClose.toNat ∧ rawClose.toNat ≤ rawB.toNat := by
    dsimp only [rawClose]
    by_cases hc : (decide (shortfall > 0) || freeCap == 0 && legLock == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) = true
    · simp only [hc, ↓reduceIte]; exact ⟨hRawBPos, Nat.le_refl _⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hReqNe0 : reqQty ≠ 0 := fun h0 => hc (by simp [h0])
      have hReqLt : reqQty.toNat < rawB.toNat := Nat.lt_of_not_ge fun hge => hc (by
        simp [UInt64.le_iff_toNat_le.mpr hge])
      have hReqPos : 0 < reqQty.toNat := Nat.pos_of_ne_zero fun h0 => hReqNe0 (UInt64.toNat_inj.mp h0)
      exact ⟨hReqPos, Nat.le_of_lt hReqLt⟩
  rcases op12_alloc8_store_spec s2 mkt hSp hok with ⟨mktArr, sMid0, hAccMid0, hStMid0, hCpiMid0, hok⟩
  have hS_b : AccMemUnchanged s2 sMid0 ∧ StackStep s2 sMid0 8 := ⟨hAccMid0, hStMid0⟩
  rcases op12_trail_split hok with ⟨trailStart, trailCnt, hRun⟩
  dsimp only at hRun
  rcases op12_alloc40_store5_spec sMid0 pidPtr mktArr 1 trailStart trailCnt (hS_b.2.room_after (need := 892) hSp) hRun
    with ⟨sCtx, hAccCtx, hStCtx, hCpiCtx, hRun⟩
  have hS_Ctx : AccMemUnchanged sMid0 sCtx ∧ StackStep sMid0 sCtx 40 := ⟨hAccCtx, hStCtx⟩
  let freshCtx : Ptr := sMid0.stackSp - 40
  have hCpiMid : sCtx.cpiHandler = s2.cpiHandler := hCpiCtx.trans hCpiMid0
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨_, sFr, hFresh, hRun⟩
  have h192 : (MAX_LEGS - 0).toNat * 24 = 192 := by decide
  have hSpFrIn := (hS_b.2.trans hS_Ctx.2).room_after (need := 852) hSp
  have ⟨hAccFr, hStFr⟩ := kernel_checkAllLegsFreshLoop_spec fData freshCtx curSlot 0 false _ sFr
    (by rw [h192]; exact hSpFrIn.mono (by decide)) hFresh
  rw [h192] at hStFr
  have hCpiFr : sFr.cpiHandler = s2.cpiHandler :=
    (checkAllLegsFreshLoop_cpiHandler fData freshCtx curSlot 0 false _ sFr hFresh).trans hCpiMid
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hRun with ⟨availCap, _, hRun⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hRun with ⟨eq, _, hRun⟩
  have ⟨_, hRun⟩ := bind_require_ok hRun
  have ⟨hModeOrSf, hRun⟩ := bind_require_ok hRun
  have hModeOr : mode == 1 ∨ 0 < shortfall.toNat := by
    rcases (Bool.or_eq_true _ _).mp hModeOrSf with h | h
    · exact Or.inl h
    · exact Or.inr (of_decide_eq_true h)
  have hRun := bind_loadU64_ok hRun
  have hRun := bind_loadU64_ok hRun
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨closeEff, sM1, hM1, hRun⟩
  have hSpM1In := ((hS_b.2.trans hS_Ctx.2).trans hStFr).room_after (need := 660) hSp
  have ⟨_, _, _, _, hStM1, hAccM1, _, _⟩ := MathSpecs.mulDiv64_full_spec rawClose _ ADL_ONE closeEff sFr sM1 (hSpM1In.mono (by decide)) hM1
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨notional, sM2, hM2, hRun⟩
  have hSpM2In := hStM1.room_after (need := 652) hSpM1In
  have ⟨_, _, _, _, _, hStM2, hAccM2, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec closeEff _ POS_SCALE notional sM1 sM2 (hSpM2In.mono (by decide)) hM2
  have hRun := bind_loadU64_ok hRun
  rw [bind_ok_iff] at hRun; rcases hRun with ⟨maxFee, sM3, hM3, hRun⟩
  have hSpM3In := hStM2.room_after (need := 644) hSpM2In
  have ⟨_, _, _, _, hStM3, hAccM3, _, _⟩ := MathSpecs.mulDiv64_full_spec notional _ BPS_DEN maxFee sM2 sM3 (hSpM3In.mono (by decide)) hM3
  have hCpiM3 : sM3.cpiHandler = s2.cpiHandler :=
    (SvmCpiPres.md _ _ _ _ _ _ hM3).trans ((SvmCpiPres.mdc _ _ _ _ _ _ hM2).trans ((SvmCpiPres.md _ _ _ _ _ _ hM1).trans hCpiFr))
  have hAfterRem : ∃ s3 : SvmState, AccMemUnchanged sM3 s3 ∧ StackStep sM3 s3 48 ∧ s3.cpiHandler = s2.cpiHandler ∧
      (if (if maxFee < availCap then maxFee else availCap) > 0 then
        let liqFee := if maxFee < availCap then maxFee else availCap
        let feeFree := if liqFee < freeCap then liqFee else freeCap
        let feeLock := liqFee - feeFree
        (if feeFree > 0 then
          storeU64 fData PflOff.capital (freeCap - feeFree) >>= fun _ =>
            if feeLock > 0 then
              storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (legLock - feeLock) >>= fun _ =>
                Program.subU64At fData PflOff.totalLockedMm feeLock >>= fun _ =>
                  Program.subU64At dData DexOff.totalCapital liqFee >>= fun _ =>
                    Program.subU64At dData DexOff.vaultBalance liqFee >>= fun _ =>
                      loadU8 dData DexOff.decimals >>= fun dec =>
                        loadU8 dData DexOff.vaultBump >>= fun bump =>
                          CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump >>= fun _ =>
                            jp rawClose freshCtx
            else
              Program.subU64At dData DexOff.totalCapital liqFee >>= fun _ =>
                Program.subU64At dData DexOff.vaultBalance liqFee >>= fun _ =>
                  loadU8 dData DexOff.decimals >>= fun dec =>
                    loadU8 dData DexOff.vaultBump >>= fun bump =>
                      CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump >>= fun _ =>
                        jp rawClose freshCtx
        else
          if feeLock > 0 then
            storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (legLock - feeLock) >>= fun _ =>
              Program.subU64At fData PflOff.totalLockedMm feeLock >>= fun _ =>
                Program.subU64At dData DexOff.totalCapital liqFee >>= fun _ =>
                  Program.subU64At dData DexOff.vaultBalance liqFee >>= fun _ =>
                    loadU8 dData DexOff.decimals >>= fun dec =>
                      loadU8 dData DexOff.vaultBump >>= fun bump =>
                        CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump >>= fun _ =>
                          jp rawClose freshCtx
          else
            Program.subU64At dData DexOff.totalCapital liqFee >>= fun _ =>
              Program.subU64At dData DexOff.vaultBalance liqFee >>= fun _ =>
                loadU8 dData DexOff.decimals >>= fun dec =>
                  loadU8 dData DexOff.vaultBump >>= fun bump =>
                    CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump >>= fun _ =>
                      jp rawClose freshCtx)
      else jp rawClose freshCtx) s3 = .ok () sPost := by
    have hSpM3 := hStM3.room_after (need := 636) hSpM3In
    rcases ite_sol_cases hRun with hRem | hNoRem
    · have hRem := bind_loadU64_ok hRem
      have hRem := bind_loadU64_ok hRem
      rw [bind_ok_iff] at hRem; rcases hRem with ⟨remEff, sr1, hR1, hRem⟩
      have ⟨_, _, _, _, hStR1, hAccR1, _, _⟩ := MathSpecs.mulDiv64_full_spec remRaw _ ADL_ONE remEff sM3 sr1 (hSpM3.mono (by decide)) hR1
      rw [bind_ok_iff] at hRem; rcases hRem with ⟨remMm, sr2, hR2, hRem⟩
      have hSpR1 := hStR1.room_after (need := 628) hSpM3
      have ⟨_, hAccR2, hStR2⟩ := computeMarginWithFloor_spec remEff _ _ _ remMm sr1 sr2 (hSpR1.mono (by decide)) hR2
      rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hRem with ⟨postEq, _, hRem⟩
      rw [bind_ok_iff] at hRem; rcases hRem with ⟨_, sr3, hReqR, hJp⟩
      have hCpiSr2 : sr2.cpiHandler = s2.cpiHandler :=
        (computeMarginWithFloor_cpiPres _ _ _ _ sr1 remMm sr2 hR2).trans ((SvmCpiPres.md _ _ _ _ _ _ hR1).trans hCpiM3)
      rw [require_ok_iff] at hReqR; rcases hReqR with ⟨_, hEqR⟩
      rw [hEqR] at hJp
      exact ⟨sr2, AccMemUnchanged.trans hAccR1 hAccR2, stackStep_mono (hStR1.trans hStR2) (by decide), hCpiSr2, hJp⟩
    · exact ⟨sM3, AccMemUnchanged.refl sM3, StackStep.refl sM3 48, hCpiM3, hNoRem⟩
  rcases hAfterRem with ⟨s3, hAcc3, hSt3, hCpi3, hRemBody⟩
  have hAcc23 : AccMemUnchanged s2 s3 :=
    AccMemUnchanged.trans hS_b.1 (AccMemUnchanged.trans hS_Ctx.1 (AccMemUnchanged.trans hAccFr
      (AccMemUnchanged.trans hAccM1 (AccMemUnchanged.trans hAccM2 (AccMemUnchanged.trans hAccM3 hAcc3)))))
  have hSt23 : StackStep s2 s3 312 :=
    stackStep_mono (((((hS_b.2.trans hS_Ctx.2).trans hStFr).trans hStM1).trans hStM2).trans hStM3 |>.trans hSt3) (by decide)
  have hSp3 : StackRoom s3 588 := hSt23.room_after (need := 588) hSp
  have hNo23 : ∀ p len : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + len.toNat ≤ 2 ^ 64 →
      ∀ x, inSpan p len x → s3.mem x = s2.mem x := fun p len hLo _ x hx => by
    have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have := hx.1; exact hAcc23 x (by omega)
  have hTok3 : accKey s3 tokProg = splTokenProgId := by
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hKNW := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    have hKLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr tokProg).toNat := by rw [hKNW]; omega
    have hKNW32 : (AccountView.keyPtr tokProg).toNat + 32 ≤ 2 ^ 64 := by rw [hKNW]; omega
    exact (readPubkey_eq_of_memEqRange hKNW32 (hNo23 _ 32 hKLo hKNW32)).trans hTok
  have hSrcLen3 : s3.readU64 (vaultPda + ABI.accDataLenOffset) = s2.readU64 (vaultPda + ABI.accDataLenOffset) := by
    have h80 : (vaultPda + ABI.accDataLenOffset).toNat = vaultPda.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    exact readU64_eq_of_memEqRange (by rw [h80]; omega) (hNo23 _ 8 (by rw [h80]; omega) (by rw [h80]; omega))
  have hDstLen3 : s3.readU64 (liqTok + ABI.accDataLenOffset) = s2.readU64 (liqTok + ABI.accDataLenOffset) := by
    have h80 : (liqTok + ABI.accDataLenOffset).toNat = liqTok.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    exact readU64_eq_of_memEqRange (by rw [h80]; omega) (hNo23 _ 8 (by rw [h80]; omega) (by rw [h80]; omega))
  have hSrcOwn3 : ∀ h : accOwner s3 vaultPda = splTokenProgId, accOwner s2 vaultPda = splTokenProgId := fun h => by
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hONW := ownerPtr_toNat_of_lt (a := vaultPda) (by omega)
    have hOLo : ACC_MEM_LO.toNat ≤ (AccountView.ownerPtr vaultPda).toNat := by rw [hONW]; omega
    have hONW32 : (AccountView.ownerPtr vaultPda).toNat + 32 ≤ 2 ^ 64 := by rw [hONW]; omega
    exact (readPubkey_eq_of_memEqRange hONW32 (hNo23 _ 32 hOLo hONW32)).symm.trans h
  have hDstOwn3 : ∀ h : accOwner s3 liqTok = splTokenProgId, accOwner s2 liqTok = splTokenProgId := fun h => by
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hONW := ownerPtr_toNat_of_lt (a := liqTok) (by omega)
    have hOLo : ACC_MEM_LO.toNat ≤ (AccountView.ownerPtr liqTok).toNat := by rw [hONW]; omega
    have hONW32 : (AccountView.ownerPtr liqTok).toNat + 32 ≤ 2 ^ 64 := by rw [hONW]; omega
    exact (readPubkey_eq_of_memEqRange hONW32 (hNo23 _ 32 hOLo hONW32)).symm.trans h
  have hFeeRes := op12_fee_transfer_section hPol hd hf hIdx (hCpi3.trans hCpiEq) hSp3 hTok3 hTokOk
    ⟨hSrcOk.1, by rw [hSrcLen3]; exact hSrcOk.2⟩ ⟨hDstOk.1, by rw [hDstLen3]; exact hDstOk.2⟩ hNoSlotHdr hRemBody
  rcases hFeeRes with ⟨hasFee, sFee, hSt3F, hCpi3F, hFeeOwners3, hMem3F, hJp⟩
  exact ⟨hasFee, rawClose, freshCtx, sFee, hRawCloseBounds.1, hRawCloseBounds.2, hModeOr,
    stackStep_mono (hSt23.trans hSt3F) (by decide), hCpi3F.trans hCpi3,
    (fun h => have ⟨ho1, ho2, hl1, hl2⟩ := hFeeOwners3 h; ⟨hSrcOwn3 ho1, hDstOwn3 ho2, hSrcLen3.symm.trans hl1, hDstLen3.symm.trans hl2⟩),
    fun x hx => (hMem3F x hx).trans (hAcc23 x fun hs => hx (Or.inl hs)), hJp⟩

private theorem op12_commitTx_preserves
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey}
    (hAll : ChainAllMktsSideRawSumInv df c pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    {jD jM jP jTok jVault jL : Nat}
    (hjD : jD < metas.length) (hjM : jM < metas.length) (hjP : jP < metas.length)
    (hjTok : jTok < metas.length) (hjVault : jVault < metas.length)
    (hasLiq hasFee : Bool) (hjL : hasLiq = true → jL < metas.length)
    (hDisjDM : jD ≠ jM) (hDisjDP : jD ≠ jP) (hDisjMP : jM ≠ jP)
    (hDisjTok : jTok ≠ jD ∧ jTok ≠ jM ∧ jTok ≠ jP)
    (hDisjVault : jVault ≠ jD ∧ jVault ≠ jM ∧ jVault ≠ jP)
    (hDisjL : hasLiq = true → jL ≠ jD ∧ jL ≠ jM ∧ jL ≠ jP ∧ jL ≠ jTok ∧ jL ≠ jVault)
    (hNDD : ((txAccSpecs c metas signers)[jD]'(by rw [txAccSpecs_length]; exact hjD)).isDup = false)
    (hNDM : ((txAccSpecs c metas signers)[jM]'(by rw [txAccSpecs_length]; exact hjM)).isDup = false)
    (hNDP : ((txAccSpecs c metas signers)[jP]'(by rw [txAccSpecs_length]; exact hjP)).isDup = false)
    (hNDTok : ((txAccSpecs c metas signers)[jTok]'(by rw [txAccSpecs_length]; exact hjTok)).isDup = false)
    (hNDVault : ((txAccSpecs c metas signers)[jVault]'(by rw [txAccSpecs_length]; exact hjVault)).isDup = false)
    (hNDL : ∀ hL : hasLiq = true, ((txAccSpecs c metas signers)[jL]'(by rw [txAccSpecs_length]; exact hjL hL)).isDup = false)
    (hWrtD : metaIsWritable metas (metas[jD]'hjD).key = true)
    (hWrtM : metaIsWritable metas (metas[jM]'hjM).key = true)
    (hWrtP : metaIsWritable metas (metas[jP]'hjP).key = true)
    (hWrtL : ∀ hL : hasLiq = true, metaIsWritable metas (metas[jL]'(hjL hL)).key = true)
    {d mOp pOp : ChainAcct}
    (hDGet : c.accts (metas[jD]'hjD).key = some d) (hLiveD : isLiveDexAcct df.percProgId d)
    (hMGet : c.accts (metas[jM]'hjM).key = some mOp) (hLiveMOp : isLiveMktAcct df.percProgId mOp)
    (hDexMOp : acctMktDex mOp = (metas[jD]'hjD).key)
    (hPGet : c.accts (metas[jP]'hjP).key = some pOp) (hLiveP : isLivePflAcct df.percProgId pOp)
    (hDexP : acctPflDex pOp = (metas[jD]'hjD).key)
    (hSplOwners : hasFee = true →
      (readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jVault)) = splTokenProgId) ∧
      (readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jTok)) = splTokenProgId))
    {sPost : SvmState}
    (hMemOut : let specs := txAccSpecs c metas signers
      memEqOutside sPost.mem (serializeTx c metas signers ix df.percProgId).mem
        (MemStackOr (Op12WriteFootprint
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs jD))
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs jM))
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs jP))
          (if _ : hasLiq = true then AccountView.dataPtr (accPtr ACC_MEM_LO specs jL) else 0)
          (accPtr ACC_MEM_LO specs jVault) (accPtr ACC_MEM_LO specs jTok) hasLiq hasFee)))
    (hHdrM : let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM)
      sPost.readU32 (mData + 0) = (serializeTx c metas signers ix df.percProgId).readU32 (mData + 0) ∧
      readPubkey sPost (mData + MktOff.dex) = readPubkey (serializeTx c metas signers ix df.percProgId) (mData + MktOff.dex))
    (hHdrP : let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)
      sPost.readU32 (fData + 0) = (serializeTx c metas signers ix df.percProgId).readU32 (fData + 0) ∧
      readPubkey sPost (fData + PflOff.dex) = readPubkey (serializeTx c metas signers ix df.percProgId) (fData + PflOff.dex))
    (hLInfo : ∀ hL : hasLiq = true,
      ∃ lOp : ChainAcct, c.accts (metas[jL]'(hjL hL)).key = some lOp ∧ isLivePflAcct df.percProgId lOp ∧
        acctPflDex lOp = (metas[jD]'hjD).key ∧
        let lData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jL)
        readPubkey sPost (lData + PflOff.dex) = readPubkey (serializeTx c metas signers ix df.percProgId) (lData + PflOff.dex) ∧
        sPost.readU32 (lData + 0) = (serializeTx c metas signers ix df.percProgId).readU32 (lData + 0))
    (hFeeInfo : hasFee = true →
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jVault + ABI.accDataLenOffset) = 165 ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jTok + ABI.accDataLenOffset) = 165)
    (hSameDexDelta : (metas[jD]'hjD).key = df.dexKey →
      let specs := txAccSpecs c metas signers
      let sPre := serializeTx c metas signers ix df.percProgId
      let opMktKey := (metas[jM]'hjM).key
      let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs jM)
      let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs jP)
      if _hL : hasLiq = true then
        let lData := AccountView.dataPtr (accPtr ACC_MEM_LO specs jL)
        (sPost.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSum opMktKey SIDE_LONG fData sPre + svmPflSum opMktKey SIDE_LONG lData sPre =
          (sPre.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSum opMktKey SIDE_LONG fData sPost + svmPflSum opMktKey SIDE_LONG lData sPost ∧
        (sPost.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSum opMktKey SIDE_SHORT fData sPre + svmPflSum opMktKey SIDE_SHORT lData sPre =
          (sPre.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSum opMktKey SIDE_SHORT fData sPost + svmPflSum opMktKey SIDE_SHORT lData sPost ∧
        (sPost.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount opMktKey fData sPre + svmPflCount opMktKey lData sPre =
          (sPre.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount opMktKey fData sPost + svmPflCount opMktKey lData sPost ∧
        (sPost.readU64 (mData + MktOff.oiLong)).toNat ≤ (sPost.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
        (sPost.readU64 (mData + MktOff.oiShort)).toNat ≤ (sPost.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
        (∀ m' : Pubkey, m' ≠ opMktKey →
          (∀ sd, svmPflSum m' sd fData sPost = svmPflSum m' sd fData sPre ∧ svmPflSum m' sd lData sPost = svmPflSum m' sd lData sPre) ∧
          svmPflCount m' fData sPost = svmPflCount m' fData sPre ∧ svmPflCount m' lData sPost = svmPflCount m' lData sPre) ∧
        ((∀ m, SvmPflMktCoherent m fData sPre) → ∀ m, SvmPflMktCoherent m fData sPost) ∧
        ((∀ m, SvmPflMktCoherent m lData sPre) → ∀ m, SvmPflMktCoherent m lData sPost)
      else
        (sPost.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSum opMktKey SIDE_LONG fData sPre =
          (sPre.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSum opMktKey SIDE_LONG fData sPost ∧
        (sPost.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSum opMktKey SIDE_SHORT fData sPre =
          (sPre.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSum opMktKey SIDE_SHORT fData sPost ∧
        (sPost.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount opMktKey fData sPre =
          (sPre.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount opMktKey fData sPost ∧
        (sPost.readU64 (mData + MktOff.oiLong)).toNat ≤ (sPost.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
        (sPost.readU64 (mData + MktOff.oiShort)).toNat ≤ (sPost.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
        (∀ m' : Pubkey, m' ≠ opMktKey →
          (∀ sd, svmPflSum m' sd fData sPost = svmPflSum m' sd fData sPre) ∧
          svmPflCount m' fData sPost = svmPflCount m' fData sPre) ∧
        ((∀ m, SvmPflMktCoherent m fData sPre) → ∀ m, SvmPflMktCoherent m fData sPost)) :
    let c' := commitTx c metas signers sPost
    ChainAllMktsSideRawSumInv df c' pflKeys ∧ ChainAllPflLegCoherent df c' := by
  intro c'
  let specs := txAccSpecs c metas signers
  let sPre := serializeTx c metas signers ix df.percProgId
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs jD)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs jM)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs jP)
  let tokSlot := accPtr ACC_MEM_LO specs jTok
  let vaultSlot := accPtr ACC_MEM_LO specs jVault
  let dKey := (metas[jD]'hjD).key
  let mKey := (metas[jM]'hjM).key
  let pKey := (metas[jP]'hjP).key
  let tokKey := (metas[jTok]'hjTok).key
  let vaultKey := (metas[jVault]'hjVault).key
  let Dirty : Pubkey → Prop := fun k =>
    k = dKey ∨ k = mKey ∨ k = pKey ∨ (∃ hL : hasLiq = true, k = (metas[jL]'(hjL hL)).key) ∨
    (hasFee = true ∧ (k = tokKey ∨ k = vaultKey))
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hVaultSz : hasFee = true → (c.acctOrEmpty vaultKey).data.size = 165 := fun hF => by
    dsimp only [vaultKey]
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hjVault hNDVault
    have hLen := (hFeeInfo hF).1
    rw [show sPre.readU64 (accPtr ACC_MEM_LO specs jVault + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[jVault]'hjVault).key).data.size from hI.2.2.2.2.2.2.1] at hLen
    have hLt : (c.acctOrEmpty (metas[jVault]'hjVault).key).data.size < 2 ^ 64 := by have := hI.2.1; omega
    have := congrArg UInt64.toNat hLen
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at this; exact this
  have hTokSz : hasFee = true → (c.acctOrEmpty tokKey).data.size = 165 := fun hF => by
    dsimp only [tokKey]
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hjTok hNDTok
    have hLen := (hFeeInfo hF).2
    rw [show sPre.readU64 (accPtr ACC_MEM_LO specs jTok + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[jTok]'hjTok).key).data.size from hI.2.2.2.2.2.2.1] at hLen
    have hLt : (c.acctOrEmpty (metas[jTok]'hjTok).key).data.size < 2 ^ 64 := by have := hI.2.1; omega
    have := congrArg UInt64.toNat hLen
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at this; exact this
  have hVaultSub : ∀ hF : hasFee = true, ∀ {x : UInt64},
      inSpan (AccountView.dataPtr vaultSlot + 64) 65 x →
      inSpan (AccountView.dataPtr vaultSlot) 165 x := fun hF x hx => by
    dsimp only [vaultSlot, specs] at hx ⊢
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hjVault hNDVault
    have hS : (c.acctOrEmpty (metas[jVault]'hjVault).key).data.size = 165 := hVaultSz hF
    have h64 : (64 : UInt64).toNat = 64 := rfl; have h65 : (65 : UInt64).toNat = 65 := rfl
    have h165 : (165 : UInt64).toNat = 165 := rfl
    have hD88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jVault) (by have := hI.2.1; omega)
    have hNW64 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jVault)) (b := 64) (by have := hI.2.1; rw [hS] at this; omega)
    unfold inSpan at hx ⊢; rw [hNW64, h64, h65] at hx; rw [h165]; omega
  have hTokSub : ∀ hF : hasFee = true, ∀ {x : UInt64},
      inSpan (AccountView.dataPtr tokSlot + 64) 8 x →
      inSpan (AccountView.dataPtr tokSlot) 165 x := fun hF x hx => by
    dsimp only [tokSlot, specs] at hx ⊢
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hjTok hNDTok
    have hS : (c.acctOrEmpty (metas[jTok]'hjTok).key).data.size = 165 := hTokSz hF
    have h64 : (64 : UInt64).toNat = 64 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have h165 : (165 : UInt64).toNat = 165 := rfl
    have hD88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jTok) (by have := hI.2.1; omega)
    have hNW64 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jTok)) (b := 64) (by have := hI.2.1; rw [hS] at this; omega)
    unfold inSpan at hx ⊢; rw [hNW64, h64, h8] at hx; rw [h165]; omega
  have hNotWriteSlotHdr : ∀ {j : Nat} (hj : j < metas.length)
      (hNDj : (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
      {x : UInt64}, inSlotOwnerDataLen (accPtr ACC_MEM_LO specs j) x → sPost.mem x = sPre.mem x := by
    intro j hj hNDj x hx
    dsimp only [specs] at hx ⊢
    have hIJ := serializeTx_slot_info c metas signers ix df.percProgId hB hj hNDj
    have h40' : (40 : UInt64).toNat = 40 := rfl; have h80' : (80 : UInt64).toNat = 80 := rfl
    have h32' : (32 : UInt64).toNat = 32 := rfl
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSlotBounds : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 ≤ x.toNat ∧
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 := by
      rcases hx with h | h
      · unfold inSpanNat at h; rw [u64_add_toNat_noWrap (by have := hIJ.2.1; omega), h40'] at h; omega
      · unfold inSpanNat at h; rw [u64_add_toNat_noWrap (by have := hIJ.2.1; omega), h80'] at h; omega
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hIJ.1; omega
    have hD_data : ∀ {idx} (hidx : idx < metas.length)
        (hndI : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false) {sz : UInt64},
        sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hidx).key).data.size →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) sz x := fun {idx} hidx hndI {sz} hFit => by
      have hII := serializeTx_slot_info c metas signers ix df.percProgId hB hidx hndI
      by_cases hij : idx = j
      · subst hij
        have hD88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hIJ.2.1; omega)
        intro hin; unfold inSpan at hin; omega
      · have hFit0 : (0 : UInt64).toNat + sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hidx).key).data.size := by
          have : (0 : UInt64).toNat = 0 := rfl; omega
        exact fun hin => inSlotOwnerDataLen_disj_data_span c metas signers ix hB hidx hj hndI hNDj 0 sz hFit0 hx (by rwa [u64_add_0])
    have hLamNoHdr : ∀ {idx} (hidx : idx < metas.length)
        (hndI : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false),
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx + ABI.accLamportsOffset) 8 x := fun {idx} hidx hndI hin => by
      have hII := serializeTx_slot_info c metas signers ix df.percProgId hB hidx hndI
      have hNW72 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat + 72 :=
        u64_add_toNat_noWrap (by have := hII.2.1; omega)
      by_cases hij : idx = j
      · subst hij; unfold inSpan at hin; rw [hNW72, h8] at hin
        rcases hx with h40 | h80
        · unfold inSpanNat at h40; rw [u64_add_toNat_noWrap (by have := hII.2.1; omega), h40'] at h40; omega
        · unfold inSpanNat at h80; rw [u64_add_toNat_noWrap (by have := hII.2.1; omega), h80'] at h80; omega
      · have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hidx hj hij hndI hNDj
        unfold inSpan at hin; rw [hNW72, h8] at hin
        rcases hDJ with h1 | h2 <;> omega
    refine hMemOut x fun hm => hm.elim (fun hlt => by omega) fun hwf => ?_
    rcases hwf with h | h | h | ⟨hL, h⟩ | ⟨hF, h⟩
    · exact hD_data hjD hNDD (sz := DexOff.size) (by unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; decide) h
    · exact hD_data hjM hNDM (sz := MktOff.size) (by unfold Chain.acctOrEmpty; rw [hMGet, hLiveMOp.2.1]; decide) h
    · exact hD_data hjP hNDP (sz := PflOff.size) (by unfold Chain.acctOrEmpty; rw [hPGet, hLiveP.2.1]; decide) h
    · obtain ⟨lOp, hLG, hLL, _⟩ := hLInfo hL
      simp only [hL, ↓reduceDIte] at h
      exact hD_data (hjL hL) (hNDL hL) (sz := PflOff.size) (by unfold Chain.acctOrEmpty; rw [hLG, hLL.2.1]; decide) h
    · rcases h with h | h | h | h
      · exact hD_data hjVault hNDVault (sz := 165) (by dsimp only [vaultKey] at hVaultSz; rw [hVaultSz hF]; decide) (hVaultSub hF h)
      · exact hD_data hjTok hNDTok (sz := 165) (by dsimp only [tokKey] at hTokSz; rw [hTokSz hF]; decide) (hTokSub hF h)
      · exact hLamNoHdr hjVault hNDVault h
      · exact hLamNoHdr hjTok hNDTok h
  have hCleanMem : ∀ (j : Nat) (hj : j < metas.length), ¬ Dirty (metas[j]'hj).key →
      (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      let p := accPtr ACC_MEM_LO specs j
      ∀ x : UInt64, inSpanNat (p + 40) (48 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x →
        sPost.mem x = sPre.mem x := fun j hj hNDK hnd x hx => by
    dsimp only [specs] at hnd hx ⊢
    have hneD : j ≠ jD := fun e => hNDK (Or.inl (by subst e; rfl))
    have hneM : j ≠ jM := fun e => hNDK (Or.inr (Or.inl (by subst e; rfl)))
    have hneP : j ≠ jP := fun e => hNDK (Or.inr (Or.inr (Or.inl (by subst e; rfl))))
    have hneL : ∀ hL : hasLiq = true, j ≠ jL := fun hL e => hNDK (Or.inr (Or.inr (Or.inr (Or.inl ⟨hL, by subst e; rfl⟩))))
    have hneV : ∀ hF : hasFee = true, j ≠ jVault := fun hF e => hNDK (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, Or.inr (by subst e; rfl)⟩))))
    have hneT : ∀ hF : hasFee = true, j ≠ jTok := fun hF e => hNDK (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, Or.inl (by subst e; rfl)⟩))))
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have h40n : (40 : UInt64).toNat = 40 := rfl
    have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
      u64_add_toNat_noWrap (by have := hI.2.1; omega)
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; rw [hP40] at hx; have := hI.1; omega
    have hInFull : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      unfold inSlotFull inSpanNat; unfold inSpanNat at hx; rw [hP40] at hx; omega
    have hDisjSlot : ∀ {idx} (hidx : idx < metas.length) (hne : idx ≠ j)
        (hndI : (specs[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false),
        (x.toNat < (accPtr ACC_MEM_LO specs idx).toNat ∨
         (accPtr ACC_MEM_LO specs idx).toNat + 88 + (c.acctOrEmpty (metas[idx]'hidx).key).data.size ≤ x.toNat) := fun {idx} hidx hne hndI => by
      dsimp only [specs]
      have hII := serializeTx_slot_info c metas signers ix df.percProgId hB hidx hndI
      have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hidx hj hne hndI hnd
      unfold inSlotFull inSpanNat at hInFull; rcases hDJ with h1 | h2 <;> omega
    have hNotData : ∀ {idx} (hidx : idx < metas.length) (hne : idx ≠ j)
        (hndI : (specs[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false) {len : UInt64},
        len.toNat ≤ (c.acctOrEmpty (metas[idx]'hidx).key).data.size →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) len x := fun {idx} hidx hne hndI {len} hFit hIn => by
      dsimp only [specs] at hIn ⊢
      have hII := serializeTx_slot_info c metas signers ix df.percProgId hB hidx hndI
      have hD88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hII.2.1; omega)
      have := hIn.1; have := hIn.2
      rcases hDisjSlot hidx hne hndI with h1 | h2
      · dsimp only [specs] at h1; omega
      · dsimp only [specs] at h2; omega
    refine hMemOut x fun hm => hm.elim (fun hlt => by omega) fun hwf => ?_
    rcases hwf with h | h | h | ⟨hL, h⟩ | ⟨hF, h⟩
    · exact hNotData hjD hneD.symm hNDD (len := DexOff.size) (by unfold Chain.acctOrEmpty; rw [hDGet, hLiveD.2.1]; decide) h
    · exact hNotData hjM hneM.symm hNDM (len := MktOff.size) (by unfold Chain.acctOrEmpty; rw [hMGet, hLiveMOp.2.1]; decide) h
    · exact hNotData hjP hneP.symm hNDP (len := PflOff.size) (by unfold Chain.acctOrEmpty; rw [hPGet, hLiveP.2.1]; decide) h
    · obtain ⟨lOp, hLG, hLL, _⟩ := hLInfo hL
      simp only [hL, ↓reduceDIte] at h
      exact hNotData (hjL hL) (hneL hL).symm (hNDL hL) (len := PflOff.size) (by unfold Chain.acctOrEmpty; rw [hLG, hLL.2.1]; decide) h
    · rcases h with h | h | h | h
      · exact hNotData hjVault (hneV hF).symm hNDVault (len := 165) (by dsimp only [vaultKey] at hVaultSz; rw [hVaultSz hF]; decide) (hVaultSub hF h)
      · exact hNotData hjTok (hneT hF).symm hNDTok (len := 165) (by dsimp only [tokKey] at hTokSz; rw [hTokSz hF]; decide) (hTokSub hF h)
      · have hII := serializeTx_slot_info c metas signers ix df.percProgId hB hjVault hNDVault
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
        have hNW72 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jVault) (b := ABI.accLamportsOffset) (by have := hII.2.1; omega)
        have := h.1; have := h.2; rw [hNW72, h72, h8] at this
        rcases hDisjSlot hjVault (hneV hF).symm hNDVault with h1 | h2
        · dsimp only [specs] at h1; omega
        · dsimp only [specs] at h2; omega
      · have hII := serializeTx_slot_info c metas signers ix df.percProgId hB hjTok hNDTok
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
        have hNW72 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jTok) (b := ABI.accLamportsOffset) (by have := hII.2.1; omega)
        have := h.1; have := h.2; rw [hNW72, h72, h8] at this
        rcases hDisjSlot hjTok (hneT hF).symm hNDTok with h1 | h2
        · dsimp only [specs] at h1; omega
        · dsimp only [specs] at h2; omega
  obtain ⟨hCleanKeep, hCleanPre⟩ := commitTx_clean_accts_of_mem_outside (df := df) (sPost := sPost) hB Dirty hCleanMem
  have hNotPercFee : ∀ hF : hasFee = true, ∀ k, (k = tokKey ∨ k = vaultKey) →
      (∀ a, c.accts k = some a → ¬ isLiveMktAcct df.percProgId a ∧ ¬ isLivePflAcct df.percProgId a ∧ isLiveDexPflBool df a = false) ∧
      (∀ a', c'.accts k = some a' → ¬ isLiveMktAcct df.percProgId a' ∧ ¬ isLivePflAcct df.percProgId a' ∧ isLiveDexPflBool df a' = false) := fun hF k hk => by
    have hPreOwn : (c.acctOrEmpty k).owner = splTokenProgId := by
      rcases hk with rfl | rfl
      · have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hjTok hNDTok
        exact hI.2.2.2.2.1.symm.trans (hSplOwners hF).2
      · have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hjVault hNDVault
        exact hI.2.2.2.2.1.symm.trans (hSplOwners hF).1
    have hNoPre : ∀ a, c.accts k = some a → ¬ isLiveMktAcct df.percProgId a ∧ ¬ isLivePflAcct df.percProgId a ∧ isLiveDexPflBool df a = false := fun a hA => by
      have hOwn : a.owner = splTokenProgId := by unfold Chain.acctOrEmpty at hPreOwn; rw [hA] at hPreOwn; exact hPreOwn
      refine ⟨fun h => df.percProgNeSpl (h.1.symm.trans hOwn), fun h => df.percProgNeSpl (h.1.symm.trans hOwn),
        Bool.eq_false_iff.mpr fun hT => df.percProgNeSpl ((isLiveDexPflBool_eq_true_iff.mp hT).1.1.symm.trans hOwn)⟩
    have hPostOwn : ∀ a', c'.accts k = some a' → a'.owner = splTokenProgId := fun a' hA' => by
      by_cases hw : metaIsWritable metas k = true
      · obtain ⟨j', hj', hkj', hnd', hC'⟩ := commitTx_writable_slot c metas signers sPost hw
        rw [hC'] at hA'; cases hA'; rw [readChainAcctFromSlot_owner]
        have hEqIdx : (j' = jTok ∧ k = tokKey) ∨ (j' = jVault ∧ k = vaultKey) := by
          rcases hk with rfl | rfl
          · left; refine ⟨?_, rfl⟩
            by_cases he : j' = jTok
            · exact he
            · exact absurd hkj' (txAccSpecs_nonDup_key_ne c metas signers hj' hjTok he hnd' hNDTok)
          · right; refine ⟨?_, rfl⟩
            by_cases he : j' = jVault
            · exact he
            · exact absurd hkj' (txAccSpecs_nonDup_key_ne c metas signers hj' hjVault he hnd' hNDVault)
        rcases hEqIdx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj' hnd'
          have hNW := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j') (by have := hI.2.1; omega)
          have hNW32 : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j')).toNat + 32 ≤ 2 ^ 64 := by
            rw [hNW]; have := hI.2.1; omega
          have hEq := readPubkey_eq_of_memEqRange hNW32 fun x hx =>
            hNotWriteSlotHdr hj' hnd' (Or.inl (by unfold AccountView.ownerPtr at hx; exact hx))
          exact hEq.trans (hSplOwners hF).2
        · have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj' hnd'
          have hNW := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j') (by have := hI.2.1; omega)
          have hNW32 : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j')).toNat + 32 ≤ 2 ^ 64 := by
            rw [hNW]; have := hI.2.1; omega
          have hEq := readPubkey_eq_of_memEqRange hNW32 fun x hx =>
            hNotWriteSlotHdr hj' hnd' (Or.inl (by unfold AccountView.ownerPtr at hx; exact hx))
          exact hEq.trans (hSplOwners hF).1
      · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hw)] at hA'
        unfold Chain.acctOrEmpty at hPreOwn; rw [hA'] at hPreOwn; exact hPreOwn
    exact ⟨hNoPre, fun a' hA' =>
      have hOwn := hPostOwn a' hA'
      ⟨fun h => df.percProgNeSpl (h.1.symm.trans hOwn), fun h => df.percProgNeSpl (h.1.symm.trans hOwn),
        Bool.eq_false_iff.mpr fun hT => df.percProgNeSpl ((isLiveDexPflBool_eq_true_iff.mp hT).1.1.symm.trans hOwn)⟩⟩
  obtain ⟨d', hD', _, hDSz', _, _, _, _, _, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost dKey d hB hDGet jD hjD rfl hNDD hWrtD
      (fun _ hx => hNotWriteSlotHdr hjD hNDD (Or.inl hx)) (fun _ hx => hNotWriteSlotHdr hjD hNDD (Or.inr hx))
  obtain ⟨mOp', hMOp', hMOwn', hMSz', _, _, _, hMU32', hMU64', hMPk'⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost mKey mOp hB hMGet jM hjM rfl hNDM hWrtM
      (fun _ hx => hNotWriteSlotHdr hjM hNDM (Or.inl hx)) (fun _ hx => hNotWriteSlotHdr hjM hNDM (Or.inr hx))
  obtain ⟨pOp', hPOp', hPOwn', hPSz', _, hPByte', _, hPU32', hPU64', hPPk'⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost pKey pOp hB hPGet jP hjP rfl hNDP hWrtP
      (fun _ hx => hNotWriteSlotHdr hjP hNDP (Or.inl hx)) (fun _ hx => hNotWriteSlotHdr hjP hNDP (Or.inr hx))
  have hMOp'Live : isLiveMktAcct df.percProgId mOp' := by
    refine ⟨hMOwn'.trans hLiveMOp.1, hMSz'.trans hLiveMOp.2.1, ?_⟩
    unfold acctMagic; rw [hMU32' 0 (by rw [hLiveMOp.2.1]; decide)]
    exact hHdrM.1.trans ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB hjM hNDM hMGet 0 (by rw [hLiveMOp.2.1]; decide)).trans hLiveMOp.2.2)
  have hMOp'Dex : acctMktDex mOp' = dKey := by
    unfold acctMktDex; rw [hMPk' MktOff.dex.toNat (by rw [hLiveMOp.2.1]; decide), UInt64.ofNat_toNat]
    exact hHdrM.2.trans ((serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hjM hNDM hMGet MktOff.dex (by rw [hLiveMOp.2.1]; decide)).trans hDexMOp)
  have hPOp'Live : isLivePflAcct df.percProgId pOp' := by
    refine ⟨hPOwn'.trans hLiveP.1, hPSz'.trans hLiveP.2.1, ?_⟩
    unfold acctMagic; rw [hPU32' 0 (by rw [hLiveP.2.1]; decide)]
    exact hHdrP.1.trans ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB hjP hNDP hPGet 0 (by rw [hLiveP.2.1]; decide)).trans hLiveP.2.2)
  have hPOp'Dex : acctPflDex pOp' = dKey := by
    unfold acctPflDex; rw [hPPk' PflOff.dex.toNat (by rw [hLiveP.2.1]; decide), UInt64.ofNat_toNat]
    exact hHdrP.2.trans ((serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB hjP hNDP hPGet PflOff.dex (by rw [hLiveP.2.1]; decide)).trans hDexP)
  have hDSzN : DexOff.size.toNat = 136 := rfl; have hMSzN : MktOff.size.toNat = 464 := rfl; have hFSzN : PflOff.size.toNat = 976 := rfl
  by_cases hDex : dKey = df.dexKey
  · have hDexMOp : acctMktDex mOp = df.dexKey := hDexMOp.trans hDex
    have hDexP' : acctPflDex pOp = df.dexKey := hDexP.trans hDex
    have hPreP := txSlot_pfl_sum_count_coh_pre hB hjP hNDP hPGet hLiveP hDexP' (fun _ _ => rfl)
    have hPostP := commitTx_pfl_sum_count_coh_post hB hjP hNDP hPGet hLiveP hPOp' hPSz' hPByte' hPU64' hPPk' hPOp'Live (hPOp'Dex.trans hDex)
    have hDelta := hSameDexDelta hDex
    by_cases hL : hasLiq = true
    · simp only [hL, ↓reduceDIte] at hDelta
      obtain ⟨lOp, hLGet, hLiveL, hDexL, hLDexPost, hLMagPost⟩ := hLInfo hL
      have hDexL' : acctPflDex lOp = df.dexKey := hDexL.trans hDex
      obtain ⟨lOp', hLOp', hLOwn', hLSz', _, hLByte', _, hLU32', hLU64', hLPk'⟩ :=
        commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[jL]'(hjL hL)).key lOp hB hLGet jL (hjL hL) rfl (hNDL hL) (hWrtL hL)
          (fun _ hx => hNotWriteSlotHdr (hjL hL) (hNDL hL) (Or.inl hx)) (fun _ hx => hNotWriteSlotHdr (hjL hL) (hNDL hL) (Or.inr hx))
      have hLOp'Live : isLivePflAcct df.percProgId lOp' := by
        refine ⟨hLOwn'.trans hLiveL.1, hLSz'.trans hLiveL.2.1, ?_⟩
        unfold acctMagic; rw [hLU32' 0 (by rw [hLiveL.2.1]; decide)]
        exact hLMagPost.trans ((serializeTx_slot_readU32_at c metas signers ix df.percProgId hB (hjL hL) (hNDL hL) hLGet 0 (by rw [hLiveL.2.1]; decide)).trans hLiveL.2.2)
      have hLOp'Dex : acctPflDex lOp' = df.dexKey := by
        unfold acctPflDex; rw [hLPk' PflOff.dex.toNat (by rw [hLiveL.2.1]; decide), UInt64.ofNat_toNat]
        exact hLDexPost.trans ((serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB (hjL hL) (hNDL hL) hLGet PflOff.dex (by rw [hLiveL.2.1]; decide)).trans hDexL')
      have hPreL := txSlot_pfl_sum_count_coh_pre hB (hjL hL) (hNDL hL) hLGet hLiveL hDexL' (fun _ _ => rfl)
      have hPostL := commitTx_pfl_sum_count_coh_post hB (hjL hL) (hNDL hL) hLGet hLiveL hLOp' hLSz' hLByte' hLU64' hLPk' hLOp'Live hLOp'Dex
      let lKey := (metas[jL]'(hjL hL)).key
      let lData := AccountView.dataPtr (accPtr ACC_MEM_LO specs jL)
      have hNePL : pKey ≠ lKey := txAccSpecs_nonDup_key_ne c metas signers hjP (hjL hL) (hDisjL hL).2.2.1.symm hNDP (hNDL hL)
      have hCover' : ∀ pK p, c'.accts pK = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pK ∈ pflKeys := fun pK p hP' hLP' hDP' => by
        by_cases hp1 : pK = pKey
        · subst hp1; exact hAll.2.1 pKey pOp hPGet hLiveP hDexP'
        by_cases hp2 : pK = lKey
        · subst hp2; exact hAll.2.1 lKey lOp hLGet hLiveL hDexL'
        by_cases hd1 : pK = dKey
        · subst hd1; rw [hD'] at hP'; cases hP'; have := hDSz'.trans hLiveD.2.1; have := hLP'.2.1; omega
        by_cases hm1 : pK = mKey
        · subst hm1; rw [hMOp'] at hP'; cases hP'; have := hMOp'Live.2.1; have := hLP'.2.1; omega
        by_cases hf1 : hasFee = true ∧ (pK = tokKey ∨ pK = vaultKey)
        · exact False.elim (((hNotPercFee hf1.1 pK hf1.2).2 p hP').2.1 hLP')
        · have hNDt : ¬ Dirty pK := by
            rintro (rfl | rfl | rfl | ⟨_, rfl⟩ | hff) <;> first | contradiction | exact hf1 hff
          exact hAll.2.1 pK p (hCleanPre pK p hNDt hP' (by rw [hLP'.2.1]; decide)) hLP' hDP'
      have hOthPfl : ∀ mktK k, k ≠ pKey → k ≠ lKey → ∀ i < MAX_LEGS.toNat,
          legSideRawBasis df c' mktK SIDE_LONG k i = legSideRawBasis df c mktK SIDE_LONG k i ∧
          legSideRawBasis df c' mktK SIDE_SHORT k i = legSideRawBasis df c mktK SIDE_SHORT k i ∧
          legOpenBool df c' mktK k i = legOpenBool df c mktK k i := fun mktK k hkP hkL i _ => by
        by_cases hd1 : k = dKey
        · subst hd1
          have hF0 : isLiveDexPflBool df d = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hLiveD.2.1; omega
          have hF1 : isLiveDexPflBool df d' = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hDSz'.trans hLiveD.2.1; omega
          unfold legSideRawBasis legOpenBool; rw [hDGet, hD']; dsimp only; rw [hF0, hF1]; simp
        by_cases hm1 : k = mKey
        · subst hm1
          have hF0 : isLiveDexPflBool df mOp = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hLiveMOp.2.1; omega
          have hF1 : isLiveDexPflBool df mOp' = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hMOp'Live.2.1; omega
          unfold legSideRawBasis legOpenBool; rw [hMGet, hMOp']; dsimp only; rw [hF0, hF1]; simp
        by_cases hf1 : hasFee = true ∧ (k = tokKey ∨ k = vaultKey)
        · cases hPre : c.accts k with
          | none => cases hPost : c'.accts k with
            | none => unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; exact ⟨rfl, rfl, rfl⟩
            | some a' => unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; dsimp only; rw [(hNotPercFee hf1.1 k hf1.2).2 a' hPost |>.2.2]; simp
          | some a => cases hPost : c'.accts k with
            | none => unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; dsimp only; rw [(hNotPercFee hf1.1 k hf1.2).1 a hPre |>.2.2]; simp
            | some a' => unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; dsimp only; rw [(hNotPercFee hf1.1 k hf1.2).1 a hPre |>.2.2, (hNotPercFee hf1.1 k hf1.2).2 a' hPost |>.2.2]; simp
        · have hNDt : ¬ Dirty k := by rintro (rfl | rfl | rfl | ⟨_, rfl⟩ | hff) <;> first | contradiction | exact hf1 hff
          cases hPre : c.accts k with
          | some a => unfold legSideRawBasis legOpenBool; rw [hPre, hCleanKeep k a hNDt hPre]; exact ⟨rfl, rfl, rfl⟩
          | none => cases hPost : c'.accts k with
            | none => unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; exact ⟨rfl, rfl, rfl⟩
            | some a' =>
              have hSz0 : a'.data.size = 0 := by
                by_cases hz : a'.data.size = 0
                · exact hz
                · exfalso; have hS := hCleanPre k a' hNDt hPost (Nat.pos_of_ne_zero hz); rw [hPre] at hS; cases hS
              have hF1 : isLiveDexPflBool df a' = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; omega
              unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; dsimp only; rw [hF1]; simp
      have hCoh' : ChainAllPflLegCoherent df c' := fun pK p slotIdx hP' hLP' hDP' hi hAct => by
        by_cases hp1 : pK = pKey
        · subst hp1; rw [hPOp'] at hP'; cases hP'
          exact (hPostP.2.2 (hDelta.2.2.2.2.2.2.1 (hPreP.2.2 hAllCoh))) slotIdx hi hAct
        by_cases hp2 : pK = lKey
        · subst hp2; rw [hLOp'] at hP'; cases hP'
          exact (hPostL.2.2 (hDelta.2.2.2.2.2.2.2 (hPreL.2.2 hAllCoh))) slotIdx hi hAct
        by_cases hd1 : pK = dKey
        · subst hd1; rw [hD'] at hP'; cases hP'; have := hDSz'.trans hLiveD.2.1; have := hLP'.2.1; omega
        by_cases hm1 : pK = mKey
        · subst hm1; rw [hMOp'] at hP'; cases hP'; have := hMOp'Live.2.1; have := hLP'.2.1; omega
        by_cases hf1 : hasFee = true ∧ (pK = tokKey ∨ pK = vaultKey)
        · exact False.elim (((hNotPercFee hf1.1 pK hf1.2).2 p hP').2.1 hLP')
        · have hNDt : ¬ Dirty pK := by rintro (rfl | rfl | rfl | ⟨_, rfl⟩ | hff) <;> first | contradiction | exact hf1 hff
          exact hAllCoh pK p slotIdx (hCleanPre pK p hNDt hP' (by rw [hLP'.2.1]; decide)) hLP' hDP' hi hAct
      refine ⟨⟨hAll.1, hCover', fun mk m' hM' hLiveM' hDexM' => ?_⟩, hCoh'⟩
      have hSumEq' : ∀ sd, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) →
          sumChainLegs (legSideRawBasis df c' mk sd) MAX_LEGS.toNat pflKeys + svmPflSum mk sd fData sPre + svmPflSum mk sd lData sPre =
          sumChainLegs (legSideRawBasis df c mk sd) MAX_LEGS.toNat pflKeys + svmPflSum mk sd fData sPost + svmPflSum mk sd lData sPost := fun sd hsd => by
        have hS := sumChainLegs_update_two_distinct_keys (legSideRawBasis df c mk sd) (legSideRawBasis df c' mk sd)
          MAX_LEGS.toNat pflKeys pKey lKey hAll.1 (hAll.2.1 pKey pOp hPGet hLiveP hDexP') (hAll.2.1 lKey lOp hLGet hLiveL hDexL') hNePL
          fun k _ hkP hkL i hi => hsd.elim (fun h1 => h1 ▸ (hOthPfl mk k hkP hkL i hi).1) (fun h2 => h2 ▸ (hOthPfl mk k hkP hkL i hi).2.1)
        change _ + sumN (legSideRawBasis df c mk sd pKey) MAX_LEGS.toNat + sumN (legSideRawBasis df c mk sd lKey) MAX_LEGS.toNat =
          _ + sumN (legSideRawBasis df c' mk sd pKey) MAX_LEGS.toNat + sumN (legSideRawBasis df c' mk sd lKey) MAX_LEGS.toNat at hS
        rw [← hPreP.1 mk sd, ← hPreL.1 mk sd, hPostP.1 mk sd, hPostL.1 mk sd] at hS; exact hS
      have hCntEq' :
          countChainLegs (legOpenBool df c' mk) MAX_LEGS.toNat pflKeys + svmPflCount mk fData sPre + svmPflCount mk lData sPre =
          countChainLegs (legOpenBool df c mk) MAX_LEGS.toNat pflKeys + svmPflCount mk fData sPost + svmPflCount mk lData sPost := by
        have hC := countChainLegs_update_two_distinct_keys (legOpenBool df c mk) (legOpenBool df c' mk)
          MAX_LEGS.toNat pflKeys pKey lKey hAll.1 (hAll.2.1 pKey pOp hPGet hLiveP hDexP') (hAll.2.1 lKey lOp hLGet hLiveL hDexL') hNePL
          fun k _ hkP hkL i hi => (hOthPfl mk k hkP hkL i hi).2.2
        change _ + countN (legOpenBool df c mk pKey) MAX_LEGS.toNat + countN (legOpenBool df c mk lKey) MAX_LEGS.toNat =
          _ + countN (legOpenBool df c' mk pKey) MAX_LEGS.toNat + countN (legOpenBool df c' mk lKey) MAX_LEGS.toNat at hC
        rw [← hPreP.2.1 mk, ← hPreL.2.1 mk, hPostP.2.1 mk, hPostL.2.1 mk] at hC; exact hC
      by_cases hSameM : mk = mKey
      · subst hSameM
        rw [hMOp'] at hM'; cases hM'
        obtain ⟨_, _, m0, hM0, _, _, hSumLPre, hSumSPre, hCntPre, _, _⟩ := hAll.2.2 mKey mOp hMGet hLiveMOp hDexMOp
        rw [hMGet] at hM0; cases hM0
        have hPreRd : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat → sPre.readU64 (mData + off) = byteArrayReadU64 mOp.data off.toNat :=
          fun off ho => serializeTx_slot_readU64_at c metas signers ix df.percProgId hB hjM hNDM hMGet off (by rw [hLiveMOp.2.1]; exact ho)
        have hPostRd : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat → byteArrayReadU64 mOp'.data off.toNat = sPost.readU64 (mData + off) :=
          fun off ho => by have h := hMU64' off.toNat (by rw [hLiveMOp.2.1]; exact ho); rwa [UInt64.ofNat_toNat] at h
        refine ⟨hAll.1, hCover', mOp', hMOp', hMOp'Live, hMOp'Dex.trans hDex, ?_, ?_, ?_, ?_, ?_⟩
        · unfold acctMktRawBasisLong at hSumLPre ⊢
          rw [hPostRd MktOff.rawBasisLong (by decide)]; rw [hPreRd MktOff.rawBasisLong (by decide)] at hDelta
          have hS := hSumEq' SIDE_LONG (Or.inl rfl); have hD := hDelta.1
          dsimp only [mKey, mData, fData, lData, sPre, specs] at hSumLPre hS hD ⊢; omega
        · unfold acctMktRawBasisShort at hSumSPre ⊢
          rw [hPostRd MktOff.rawBasisShort (by decide)]; rw [hPreRd MktOff.rawBasisShort (by decide)] at hDelta
          have hS := hSumEq' SIDE_SHORT (Or.inr rfl); have hD := hDelta.2.1
          dsimp only [mKey, mData, fData, lData, sPre, specs] at hSumSPre hS hD ⊢; omega
        · unfold acctMktActiveLegs at hCntPre ⊢
          rw [hPostRd MktOff.activeLegs (by decide)]; rw [hPreRd MktOff.activeLegs (by decide)] at hDelta
          have hS := hCntEq'; have hD := hDelta.2.2.1
          dsimp only [mKey, mData, fData, lData, sPre, specs] at hCntPre hS hD ⊢; omega
        · change (byteArrayReadU64 mOp'.data MktOff.oiLong.toNat).toNat ≤ (byteArrayReadU64 mOp'.data MktOff.rawBasisLong.toNat).toNat
          rw [hPostRd MktOff.oiLong (by decide), hPostRd MktOff.rawBasisLong (by decide)]; exact hDelta.2.2.2.1
        · change (byteArrayReadU64 mOp'.data MktOff.oiShort.toNat).toNat ≤ (byteArrayReadU64 mOp'.data MktOff.rawBasisShort.toNat).toNat
          rw [hPostRd MktOff.oiShort (by decide), hPostRd MktOff.rawBasisShort (by decide)]; exact hDelta.2.2.2.2.1
      · by_cases hd1 : mk = dKey
        · subst hd1; rw [hD'] at hM'; cases hM'; have := hDSz'.trans hLiveD.2.1; have := hLiveM'.2.1; omega
        by_cases hp1 : mk = pKey
        · subst hp1; rw [hPOp'] at hM'; cases hM'; have := hPOp'Live.2.1; have := hLiveM'.2.1; omega
        by_cases hp2 : mk = lKey
        · subst hp2; rw [hLOp'] at hM'; cases hM'; have := hLOp'Live.2.1; have := hLiveM'.2.1; omega
        by_cases hf1 : hasFee = true ∧ (mk = tokKey ∨ mk = vaultKey)
        · exact False.elim (((hNotPercFee hf1.1 mk hf1.2).2 m' hM').1 hLiveM')
        · have hNDt : ¬ Dirty mk := by
            rintro (h1 | h2 | h3 | ⟨_, h4⟩ | hff)
            · exact absurd h1 hd1
            · exact absurd h2 hSameM
            · exact absurd h3 hp1
            · exact absurd h4 hp2
            · exact hf1 hff
          have hMPre := hCleanPre mk m' hNDt hM' (by rw [hLiveM'.2.1]; decide)
          obtain ⟨_, _, m0, hM0, _, _, hSLPre, hSSPre, hCPre, hOiLPre, hOiSPre⟩ := hAll.2.2 mk m' hMPre hLiveM' hDexM'
          rw [hMPre] at hM0; cases hM0
          have hOth := hDelta.2.2.2.2.2.1 mk hSameM
          have hSL := hSumEq' SIDE_LONG (Or.inl rfl); have hSS := hSumEq' SIDE_SHORT (Or.inr rfl); have hC := hCntEq'
          rw [(hOth.1 SIDE_LONG).1, (hOth.1 SIDE_LONG).2] at hSL
          rw [(hOth.1 SIDE_SHORT).1, (hOth.1 SIDE_SHORT).2] at hSS
          rw [hOth.2.1, hOth.2.2] at hC
          unfold acctMktRawBasisLong at hSLPre
          unfold acctMktRawBasisShort at hSSPre
          unfold acctMktActiveLegs at hCPre
          dsimp only [mKey, fData, lData, sPre, specs] at hSL hSS hC hSLPre hSSPre hCPre
          refine ⟨hAll.1, hCover', m', hM', hLiveM', hDexM', ?_, ?_, ?_, hOiLPre, hOiSPre⟩
          · unfold acctMktRawBasisLong; omega
          · unfold acctMktRawBasisShort; omega
          · unfold acctMktActiveLegs; omega
    · simp only [hL] at hDelta
      have hCover' : ∀ pK p, c'.accts pK = some p → isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey → pK ∈ pflKeys := fun pK p hP' hLP' hDP' => by
        by_cases hp1 : pK = pKey
        · subst hp1; exact hAll.2.1 pKey pOp hPGet hLiveP hDexP'
        by_cases hd1 : pK = dKey
        · subst hd1; rw [hD'] at hP'; cases hP'; have := hDSz'.trans hLiveD.2.1; have := hLP'.2.1; omega
        by_cases hm1 : pK = mKey
        · subst hm1; rw [hMOp'] at hP'; cases hP'; have := hMOp'Live.2.1; have := hLP'.2.1; omega
        by_cases hf1 : hasFee = true ∧ (pK = tokKey ∨ pK = vaultKey)
        · exact False.elim (((hNotPercFee hf1.1 pK hf1.2).2 p hP').2.1 hLP')
        · have hNDt : ¬ Dirty pK := by
            rintro (rfl | rfl | rfl | ⟨hLL, _⟩ | hff) <;> first | contradiction | exact absurd hLL hL | exact hf1 hff
          exact hAll.2.1 pK p (hCleanPre pK p hNDt hP' (by rw [hLP'.2.1]; decide)) hLP' hDP'
      have hOthPfl : ∀ mktK k, k ≠ pKey → ∀ i < MAX_LEGS.toNat,
          legSideRawBasis df c' mktK SIDE_LONG k i = legSideRawBasis df c mktK SIDE_LONG k i ∧
          legSideRawBasis df c' mktK SIDE_SHORT k i = legSideRawBasis df c mktK SIDE_SHORT k i ∧
          legOpenBool df c' mktK k i = legOpenBool df c mktK k i := fun mktK k hkP i _ => by
        by_cases hd1 : k = dKey
        · subst hd1
          have hF0 : isLiveDexPflBool df d = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hLiveD.2.1; omega
          have hF1 : isLiveDexPflBool df d' = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hDSz'.trans hLiveD.2.1; omega
          unfold legSideRawBasis legOpenBool; rw [hDGet, hD']; dsimp only; rw [hF0, hF1]; simp
        by_cases hm1 : k = mKey
        · subst hm1
          have hF0 : isLiveDexPflBool df mOp = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hLiveMOp.2.1; omega
          have hF1 : isLiveDexPflBool df mOp' = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; have := hMOp'Live.2.1; omega
          unfold legSideRawBasis legOpenBool; rw [hMGet, hMOp']; dsimp only; rw [hF0, hF1]; simp
        by_cases hf1 : hasFee = true ∧ (k = tokKey ∨ k = vaultKey)
        · cases hPre : c.accts k with
          | none => cases hPost : c'.accts k with
            | none => unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; exact ⟨rfl, rfl, rfl⟩
            | some a' => unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; dsimp only; rw [(hNotPercFee hf1.1 k hf1.2).2 a' hPost |>.2.2]; simp
          | some a => cases hPost : c'.accts k with
            | none => unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; dsimp only; rw [(hNotPercFee hf1.1 k hf1.2).1 a hPre |>.2.2]; simp
            | some a' => unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; dsimp only; rw [(hNotPercFee hf1.1 k hf1.2).1 a hPre |>.2.2, (hNotPercFee hf1.1 k hf1.2).2 a' hPost |>.2.2]; simp
        · have hNDt : ¬ Dirty k := by rintro (rfl | rfl | rfl | ⟨hLL, _⟩ | hff) <;> first | contradiction | exact absurd hLL hL | exact hf1 hff
          cases hPre : c.accts k with
          | some a => unfold legSideRawBasis legOpenBool; rw [hPre, hCleanKeep k a hNDt hPre]; exact ⟨rfl, rfl, rfl⟩
          | none => cases hPost : c'.accts k with
            | none => unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; exact ⟨rfl, rfl, rfl⟩
            | some a' =>
              have hSz0 : a'.data.size = 0 := by
                by_cases hz : a'.data.size = 0
                · exact hz
                · exfalso; have hS := hCleanPre k a' hNDt hPost (Nat.pos_of_ne_zero hz); rw [hPre] at hS; cases hS
              have hF1 : isLiveDexPflBool df a' = false := Bool.eq_false_iff.mpr fun h => by have := (isLiveDexPflBool_eq_true_iff.mp h).1.2.1; omega
              unfold legSideRawBasis legOpenBool; rw [hPre, hPost]; dsimp only; rw [hF1]; simp
      have hCoh' : ChainAllPflLegCoherent df c' := fun pK p slotIdx hP' hLP' hDP' hi hAct => by
        by_cases hp1 : pK = pKey
        · subst hp1; rw [hPOp'] at hP'; cases hP'
          exact (hPostP.2.2 (hDelta.2.2.2.2.2.2 (hPreP.2.2 hAllCoh))) slotIdx hi hAct
        by_cases hd1 : pK = dKey
        · subst hd1; rw [hD'] at hP'; cases hP'; have := hDSz'.trans hLiveD.2.1; have := hLP'.2.1; omega
        by_cases hm1 : pK = mKey
        · subst hm1; rw [hMOp'] at hP'; cases hP'; have := hMOp'Live.2.1; have := hLP'.2.1; omega
        by_cases hf1 : hasFee = true ∧ (pK = tokKey ∨ pK = vaultKey)
        · exact False.elim (((hNotPercFee hf1.1 pK hf1.2).2 p hP').2.1 hLP')
        · have hNDt : ¬ Dirty pK := by rintro (rfl | rfl | rfl | ⟨hLL, _⟩ | hff) <;> first | contradiction | exact absurd hLL hL | exact hf1 hff
          exact hAllCoh pK p slotIdx (hCleanPre pK p hNDt hP' (by rw [hLP'.2.1]; decide)) hLP' hDP' hi hAct
      refine ⟨⟨hAll.1, hCover', fun mk m' hM' hLiveM' hDexM' => ?_⟩, hCoh'⟩
      have hSumEq' : ∀ sd, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) →
          sumChainLegs (legSideRawBasis df c' mk sd) MAX_LEGS.toNat pflKeys + svmPflSum mk sd fData sPre =
          sumChainLegs (legSideRawBasis df c mk sd) MAX_LEGS.toNat pflKeys + svmPflSum mk sd fData sPost := fun sd hsd => by
        have hS := sumChainLegs_update_one_key (legSideRawBasis df c mk sd) (legSideRawBasis df c' mk sd)
          MAX_LEGS.toNat pflKeys pKey hAll.1 (hAll.2.1 pKey pOp hPGet hLiveP hDexP')
          fun k _ hkP i hi => hsd.elim (fun h1 => h1 ▸ (hOthPfl mk k hkP i hi).1) (fun h2 => h2 ▸ (hOthPfl mk k hkP i hi).2.1)
        change _ + sumN (legSideRawBasis df c mk sd pKey) MAX_LEGS.toNat =
          _ + sumN (legSideRawBasis df c' mk sd pKey) MAX_LEGS.toNat at hS
        rw [← hPreP.1 mk sd, hPostP.1 mk sd] at hS; exact hS
      have hCntEq' :
          countChainLegs (legOpenBool df c' mk) MAX_LEGS.toNat pflKeys + svmPflCount mk fData sPre =
          countChainLegs (legOpenBool df c mk) MAX_LEGS.toNat pflKeys + svmPflCount mk fData sPost := by
        have hC := countChainLegs_update_one_key (legOpenBool df c mk) (legOpenBool df c' mk)
          MAX_LEGS.toNat pflKeys pKey hAll.1 (hAll.2.1 pKey pOp hPGet hLiveP hDexP')
          fun k _ hkP i hi => (hOthPfl mk k hkP i hi).2.2
        change _ + countN (legOpenBool df c mk pKey) MAX_LEGS.toNat =
          _ + countN (legOpenBool df c' mk pKey) MAX_LEGS.toNat at hC
        rw [← hPreP.2.1 mk, hPostP.2.1 mk] at hC; exact hC
      by_cases hSameM : mk = mKey
      · subst hSameM
        rw [hMOp'] at hM'; cases hM'
        obtain ⟨_, _, m0, hM0, _, _, hSumLPre, hSumSPre, hCntPre, _, _⟩ := hAll.2.2 mKey mOp hMGet hLiveMOp hDexMOp
        rw [hMGet] at hM0; cases hM0
        have hPreRd : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat → sPre.readU64 (mData + off) = byteArrayReadU64 mOp.data off.toNat :=
          fun off ho => serializeTx_slot_readU64_at c metas signers ix df.percProgId hB hjM hNDM hMGet off (by rw [hLiveMOp.2.1]; exact ho)
        have hPostRd : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat → byteArrayReadU64 mOp'.data off.toNat = sPost.readU64 (mData + off) :=
          fun off ho => by have h := hMU64' off.toNat (by rw [hLiveMOp.2.1]; exact ho); rwa [UInt64.ofNat_toNat] at h
        refine ⟨hAll.1, hCover', mOp', hMOp', hMOp'Live, hMOp'Dex.trans hDex, ?_, ?_, ?_, ?_, ?_⟩
        · unfold acctMktRawBasisLong at hSumLPre ⊢
          rw [hPostRd MktOff.rawBasisLong (by decide)]; rw [hPreRd MktOff.rawBasisLong (by decide)] at hDelta
          have hS := hSumEq' SIDE_LONG (Or.inl rfl); have hD := hDelta.1
          dsimp only [mKey, mData, fData, sPre, specs] at hSumLPre hS hD ⊢; omega
        · unfold acctMktRawBasisShort at hSumSPre ⊢
          rw [hPostRd MktOff.rawBasisShort (by decide)]; rw [hPreRd MktOff.rawBasisShort (by decide)] at hDelta
          have hS := hSumEq' SIDE_SHORT (Or.inr rfl); have hD := hDelta.2.1
          dsimp only [mKey, mData, fData, sPre, specs] at hSumSPre hS hD ⊢; omega
        · unfold acctMktActiveLegs at hCntPre ⊢
          rw [hPostRd MktOff.activeLegs (by decide)]; rw [hPreRd MktOff.activeLegs (by decide)] at hDelta
          have hS := hCntEq'; have hD := hDelta.2.2.1
          dsimp only [mKey, mData, fData, sPre, specs] at hCntPre hS hD ⊢; omega
        · change (byteArrayReadU64 mOp'.data MktOff.oiLong.toNat).toNat ≤ (byteArrayReadU64 mOp'.data MktOff.rawBasisLong.toNat).toNat
          rw [hPostRd MktOff.oiLong (by decide), hPostRd MktOff.rawBasisLong (by decide)]; exact hDelta.2.2.2.1
        · change (byteArrayReadU64 mOp'.data MktOff.oiShort.toNat).toNat ≤ (byteArrayReadU64 mOp'.data MktOff.rawBasisShort.toNat).toNat
          rw [hPostRd MktOff.oiShort (by decide), hPostRd MktOff.rawBasisShort (by decide)]; exact hDelta.2.2.2.2.1
      · by_cases hd1 : mk = dKey
        · subst hd1; rw [hD'] at hM'; cases hM'; have := hDSz'.trans hLiveD.2.1; have := hLiveM'.2.1; omega
        by_cases hp1 : mk = pKey
        · subst hp1; rw [hPOp'] at hM'; cases hM'; have := hPOp'Live.2.1; have := hLiveM'.2.1; omega
        by_cases hf1 : hasFee = true ∧ (mk = tokKey ∨ mk = vaultKey)
        · exact False.elim (((hNotPercFee hf1.1 mk hf1.2).2 m' hM').1 hLiveM')
        · have hNDt : ¬ Dirty mk := by
            rintro (h1 | h2 | h3 | ⟨hLL, _⟩ | hff)
            · exact absurd h1 hd1
            · exact absurd h2 hSameM
            · exact absurd h3 hp1
            · exact absurd hLL hL
            · exact hf1 hff
          have hMPre := hCleanPre mk m' hNDt hM' (by rw [hLiveM'.2.1]; decide)
          obtain ⟨_, _, m0, hM0, _, _, hSLPre, hSSPre, hCPre, hOiLPre, hOiSPre⟩ := hAll.2.2 mk m' hMPre hLiveM' hDexM'
          rw [hMPre] at hM0; cases hM0
          have hOth := hDelta.2.2.2.2.2.1 mk hSameM
          have hSL := hSumEq' SIDE_LONG (Or.inl rfl); have hSS := hSumEq' SIDE_SHORT (Or.inr rfl); have hC := hCntEq'
          rw [(hOth.1 SIDE_LONG)] at hSL; rw [(hOth.1 SIDE_SHORT)] at hSS; rw [hOth.2] at hC
          unfold acctMktRawBasisLong at hSLPre
          unfold acctMktRawBasisShort at hSSPre
          unfold acctMktActiveLegs at hCPre
          dsimp only [mKey, fData, sPre, specs] at hSL hSS hC hSLPre hSSPre hCPre
          refine ⟨hAll.1, hCover', m', hM', hLiveM', hDexM', ?_, ?_, ?_, hOiLPre, hOiSPre⟩
          · unfold acctMktRawBasisLong; omega
          · unfold acctMktRawBasisShort; omega
          · unfold acctMktActiveLegs; omega
  · refine chainAllMktsSideRawSumInv_of_unchanged_df_accounts hAll hAllCoh ?_ ?_
    · intro k a hKA hDfA
      by_cases hD : k = dKey
      · exfalso; subst hD; rw [hDGet] at hKA; cases hKA
        rcases hDfA with ⟨hM, _⟩ | ⟨hP, _⟩
        · have := hLiveD.2.1; have := hM.2.1; omega
        · have := hLiveD.2.1; have := hP.2.1; omega
      by_cases hM : k = mKey
      · exfalso; subst hM; rw [hMGet] at hKA; cases hKA
        rcases hDfA with ⟨_, hDM⟩ | ⟨hP, _⟩
        · exact hDex (hDexMOp.symm.trans hDM)
        · have := hLiveMOp.2.1; have := hP.2.1; omega
      by_cases hP : k = pKey
      · exfalso; subst hP; rw [hPGet] at hKA; cases hKA
        rcases hDfA with ⟨hM, _⟩ | ⟨_, hDP⟩
        · have := hLiveP.2.1; have := hM.2.1; omega
        · exact hDex (hDexP.symm.trans hDP)
      by_cases hL : ∃ hLL : hasLiq = true, k = (metas[jL]'(hjL hLL)).key
      · exfalso; rcases hL with ⟨hLL, hkL⟩; subst hkL
        obtain ⟨lOp, hLG, hLLv, hDL, _⟩ := hLInfo hLL
        rw [hLG] at hKA; cases hKA
        rcases hDfA with ⟨hM, _⟩ | ⟨_, hDPL⟩
        · have := hLLv.2.1; have := hM.2.1; omega
        · exact hDex (hDL.symm.trans hDPL)
      by_cases hF : hasFee = true ∧ (k = tokKey ∨ k = vaultKey)
      · exfalso; rcases hDfA with ⟨hM, _⟩ | ⟨hP, _⟩
        · exact (hNotPercFee hF.1 k hF.2).1 a hKA |>.1 hM
        · exact (hNotPercFee hF.1 k hF.2).1 a hKA |>.2.1 hP
      · exact hCleanKeep k a (by rintro (rfl | rfl | rfl | hLL | hff) <;> first | contradiction | exact hL hLL | exact hF hff) hKA
    · intro k a' hKA' hDfA'
      by_cases hD : k = dKey
      · exfalso; subst hD; rw [hD'] at hKA'; cases hKA'
        rcases hDfA' with ⟨hM, _⟩ | ⟨hP, _⟩
        · have := hDSz'.trans hLiveD.2.1; have := hM.2.1; omega
        · have := hDSz'.trans hLiveD.2.1; have := hP.2.1; omega
      by_cases hM : k = mKey
      · exfalso; subst hM; rw [hMOp'] at hKA'; cases hKA'
        rcases hDfA' with ⟨_, hDM⟩ | ⟨hP, _⟩
        · exact hDex (hMOp'Dex.symm.trans hDM)
        · have := hMOp'Live.2.1; have := hP.2.1; omega
      by_cases hP : k = pKey
      · exfalso; subst hP; rw [hPOp'] at hKA'; cases hKA'
        rcases hDfA' with ⟨hM, _⟩ | ⟨_, hDP⟩
        · have := hPOp'Live.2.1; have := hM.2.1; omega
        · exact hDex (hPOp'Dex.symm.trans hDP)
      by_cases hL : ∃ hLL : hasLiq = true, k = (metas[jL]'(hjL hLL)).key
      · exfalso; rcases hL with ⟨hLL, hkL⟩; subst hkL
        obtain ⟨lOp, hLG, hLLv, hDL, hDP, _⟩ := hLInfo hLL
        obtain ⟨lOp', hLOp', _, hLSz', _, _, _, _, _, hLPk'⟩ :=
          commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[jL]'(hjL hLL)).key lOp hB hLG jL (hjL hLL) rfl (hNDL hLL) (hWrtL hLL)
            (fun _ hx => hNotWriteSlotHdr (hjL hLL) (hNDL hLL) (Or.inl hx)) (fun _ hx => hNotWriteSlotHdr (hjL hLL) (hNDL hLL) (Or.inr hx))
        have hLDex' : acctPflDex lOp' = dKey := by
          unfold acctPflDex; rw [hLPk' PflOff.dex.toNat (by rw [hLLv.2.1]; decide), UInt64.ofNat_toNat]
          exact hDP.trans ((serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB (hjL hLL) (hNDL hLL) hLG PflOff.dex (by rw [hLLv.2.1]; decide)).trans hDL)
        rw [hLOp'] at hKA'; cases hKA'
        rcases hDfA' with ⟨hM, _⟩ | ⟨_, hDPL⟩
        · have := hLSz'.trans hLLv.2.1; have := hM.2.1; omega
        · exact hDex (hLDex'.symm.trans hDPL)
      by_cases hF : hasFee = true ∧ (k = tokKey ∨ k = vaultKey)
      · exfalso; rcases hDfA' with ⟨hM, _⟩ | ⟨hP, _⟩
        · exact (hNotPercFee hF.1 k hF.2).2 a' hKA' |>.1 hM
        · exact (hNotPercFee hF.1 k hF.2).2 a' hKA' |>.2.1 hP
      · have hSzPos : 0 < a'.data.size := by rcases hDfA' with ⟨hM, _⟩ | ⟨hP, _⟩; rw [hM.2.1]; decide; rw [hP.2.1]; decide
        exact hCleanPre k a' (by rintro (rfl | rfl | rfl | hLL | hff) <;> first | contradiction | exact hL hLL | exact hF hff) hKA' hSzPos

private theorem mkt_hdr_disj_span {mData o w x : Ptr} (hm : MktPtrValid mData)
    (ho : (48 ≤ o.toNat ∧ o.toNat + w.toNat ≤ MktOff.size.toNat) ∨ (o = MktOff.status ∧ w = 1))
    (hx : inSpan (mData + o) w x) :
    ¬ inSpan (mData + 0) 4 x ∧ ¬ inSpan (mData + MktOff.dex) 32 x := by
  have hMSz : MktOff.size.toNat = 464 := rfl
  have hMSt : MktOff.status.toNat = 4 := rfl
  have hMDex : MktOff.dex.toNat = 16 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl; have h4 : (4 : UInt64).toNat = 4 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl; have h0 : (0 : UInt64).toNat = 0 := rfl
  have hm2 : mData.toNat + 464 < 2 ^ 64 := by have := hm.2; rw [hMSz] at this; exact this
  have hxb : mData.toNat + o.toNat ≤ x.toNat ∧ x.toNat < mData.toNat + o.toNat + w.toNat :=
    inSpan_add_bounds (by rcases ho with ⟨_, _⟩ | ⟨rfl, rfl⟩ <;> omega) hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := inSpan_add_bounds (by omega) h; rcases ho with ⟨_, _⟩ | ⟨rfl, rfl⟩ <;> omega
  · have := inSpan_add_bounds (by omega) h; rcases ho with ⟨_, _⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem pflMut_hdr_disj {fData x : Ptr} (hf : PflPtrValid fData) (hx : PflMutableFootprint fData x) :
    ¬ inSpan (fData + 0) 4 x ∧ ¬ inSpan (fData + PflOff.dex) 32 x := by
  have hSz : PflOff.size.toNat = 976 := rfl
  have hf2 : fData.toNat + 976 < 2 ^ 64 := by have := hf.2; rw [hSz] at this; exact this
  have h0 : (0 : UInt64).toNat = 0 := rfl; have h4 : (4 : UInt64).toNat = 4 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hD : PflOff.dex.toNat = 24 := rfl; have hTL : PflOff.totalLockedMm.toNat = 16 := rfl
  have hC : PflOff.capital.toNat = 88 := rfl; have hM : PflOff.totalMm.toNat = 96 := rfl
  have hI : PflOff.totalIm.toNat = 104 := rfl; have hH : PflOff.headerSize.toNat = 144 := rfl
  have hR : (PflOff.size - PflOff.headerSize).toNat = 832 := by decide
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := inSpan_add_bounds (by omega) h
    rcases hx with hy | hy | hy | hy | hy <;> have := inSpan_add_bounds (by omega) hy <;> omega
  · have := inSpan_add_bounds (by omega) h
    rcases hx with hy | hy | hy | hy | hy <;> have := inSpan_add_bounds (by omega) hy <;> omega

private theorem settleRefresh_preserves_hdrs {dData mData fData slotIdx : Ptr} {allowBankrupt : Bool}
    {s s' : SvmState} (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hIdx : slotIdx.toNat < 8)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx allowBankrupt))) :
    s'.readU32 (mData + 0) = s.readU32 (mData + 0) ∧
    readPubkey s' (mData + MktOff.dex) = readPubkey s (mData + MktOff.dex) ∧
    s'.readU32 (fData + 0) = s.readU32 (fData + 0) ∧
    readPubkey s' (fData + PflOff.dex) = readPubkey s (fData + PflOff.dex) := by
  have hNotM : ∀ {o w}, (48 ≤ o.toNat ∧ o.toNat + w.toNat ≤ MktOff.size.toNat) ∨ (o = MktOff.status ∧ w = 1) →
      ∀ x, inSpan (mData + o) w x → ¬ inSpan (mData + 0) 4 x ∧ ¬ inSpan (mData + MktOff.dex) 32 x :=
    fun ho _ hx => mkt_hdr_disj_span hm ho hx
  have hNotSF_M : ∀ x, (inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.dex) 32 x) →
      ¬ SettleRefreshFootprint dData mData fData slotIdx allowBankrupt x := fun x hx hsf => by
    have hxm : inSpan mData MktOff.size x := hx.elim (hm.inSpan_sub (by decide)) (hm.inSpan_sub (by decide))
    rcases hsf with h | h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
    · exact not_inSpan_of_spansDisjoint hDM hxm (hd.inSpan_sub (by decide) h)
    · rcases hx with hx1 | hx2; exact (hNotM (by decide) x h).1 hx1; exact (hNotM (by decide) x h).2 hx2
    · rcases hx with hx1 | hx2; exact (hNotM (by decide) x h).1 hx1; exact (hNotM (by decide) x h).2 hx2
    · rcases hx with hx1 | hx2; exact (hNotM (by decide) x h).1 hx1; exact (hNotM (by decide) x h).2 hx2
    · rcases hx with hx1 | hx2; exact (hNotM (by decide) x h).1 hx1; exact (hNotM (by decide) x h).2 hx2
    · exact not_inSpan_of_spansDisjoint hDM hxm (hd.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDM hxm (hd.inSpan_sub (by decide) h)
    · rcases hx with hx1 | hx2; exact (hNotM (by decide) x h).1 hx1; exact (hNotM (by decide) x h).2 hx2
    · rcases hx with hx1 | hx2; exact (hNotM (by decide) x h).1 hx1; exact (hNotM (by decide) x h).2 hx2
    · rcases h with h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDM hxm (hd.inSpan_sub (by decide) h)
      · rcases hx with hx1 | hx2; exact (hNotM (by decide) x h).1 hx1; exact (hNotM (by decide) x h).2 hx2
      · rcases hx with hx1 | hx2; exact (hNotM (by decide) x h).1 hx1; exact (hNotM (by decide) x h).2 hx2
      · rcases hx with hx1 | hx2; exact (hNotM (Or.inr ⟨rfl, rfl⟩) x h).1 hx1; exact (hNotM (Or.inr ⟨rfl, rfl⟩) x h).2 hx2
    · exact not_inSpan_of_spansDisjoint hMF ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf) hxm
  have hNotSF_F : ∀ x, (inSpan (fData + 0) 4 x ∨ inSpan (fData + PflOff.dex) 32 x) →
      ¬ SettleRefreshFootprint dData mData fData slotIdx allowBankrupt x := fun x hx hsf => by
    have hxf : inSpan fData PflOff.size x := hx.elim (hf.inSpan_sub (by decide)) (hf.inSpan_sub (by decide))
    rcases hsf with h | h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
    · exact not_inSpan_of_spansDisjoint hDF hxf (hd.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDF hxf (hd.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hDF hxf (hd.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
    · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
    · rcases h with h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDF hxf (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
    · have := pflMut_hdr_disj hf (syncLegFootprint_sub_pflMut hf hIdx h)
      exact hx.elim this.1 this.2
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  refine ⟨readU32_eq_of_memEqRange (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
            (fun x hx => hMem x fun hm2 => hm2.elim (fun hlt => by have := (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNotSF_M x (Or.inl hx))),
          readPubkey_eq_of_memEqRange (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1
            (fun x hx => hMem x fun hm2 => hm2.elim (fun hlt => by have := (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNotSF_M x (Or.inr hx))),
          readU32_eq_of_memEqRange (hf.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
            (fun x hx => hMem x fun hm2 => hm2.elim (fun hlt => by have := (hf.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNotSF_F x (Or.inl hx))),
          readPubkey_eq_of_memEqRange (hf.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
            (fun x hx => hMem x fun hm2 => hm2.elim (fun hlt => by have := (hf.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNotSF_F x (Or.inr hx)))⟩

private theorem op12_mode1_delta
    {dData mData fData lData freshCtx mktKeyPtr slotIdx curSlot mid rawClose : UInt64}
    {mktK : Pubkey} {side : UInt8}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hl : PflPtrValid lData)
    (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hDL : spansDisjoint dData DexOff.size lData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hML : spansDisjoint mData MktOff.size lData PflOff.size)
    (hFL : spansDisjoint fData PflOff.size lData PflOff.size)
    (hmK_NW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hDisjM_L : spansDisjoint lData PflOff.size mktKeyPtr 32)
    (hSide : side = SIDE_LONG ∨ side = SIDE_SHORT)
    (hRawClosePos : 0 < rawClose.toNat)
    {sFee sPost : SvmState}
    (hSp : StackRoom sFee 400)
    (hMKey : readPubkey sFee mktKeyPtr = mktK)
    (hActF : sFee.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hMktF : readPubkey sFee (Program.legPtrAt fData slotIdx + LegOff.market) = mktK)
    (hSideF : sFee.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = side)
    (hSubLe : rawClose.toNat ≤ (sFee.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat)
    (hPreOi : (sFee.readU64 (mData + MktOff.oiLong)).toNat ≤ (sFee.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
              (sFee.readU64 (mData + MktOff.oiShort)).toNat ≤ (sFee.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hCohF : ∀ m, SvmPflMktCoherent m fData sFee) (hCohL : ∀ m, SvmPflMktCoherent m lData sFee)
    (hok : (do
      let liqSlot ← Program.findOrAllocLegSlot lData mktKeyPtr mid
      let liqLp := Program.legPtrAt lData liqSlot
      let liqSide ← loadU8 liqLp LegOff.side
      SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData lData liqSlot curSlot false
      Program.creditLegRaw mData lData liqSlot side rawClose curSlot
      Program.requirePortfolioIm lData freshCtx curSlot
      Program.debitLegRaw mData fData slotIdx rawClose curSlot
      Program.freeLegIfEmpty fData slotIdx) sFee = .ok () sPost) :
    memEqOutside sPost.mem sFee.mem (MemStackOr (fun x =>
      inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨
      inSpan fData PflOff.size x ∨ inSpan lData PflOff.size x)) ∧
    sPost.readU32 (mData + 0) = sFee.readU32 (mData + 0) ∧
    readPubkey sPost (mData + MktOff.dex) = readPubkey sFee (mData + MktOff.dex) ∧
    sPost.readU32 (fData + 0) = sFee.readU32 (fData + 0) ∧
    readPubkey sPost (fData + PflOff.dex) = readPubkey sFee (fData + PflOff.dex) ∧
    sPost.readU32 (lData + 0) = sFee.readU32 (lData + 0) ∧
    readPubkey sPost (lData + PflOff.dex) = readPubkey sFee (lData + PflOff.dex) ∧
    (sPost.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSum mktK SIDE_LONG fData sFee + svmPflSum mktK SIDE_LONG lData sFee =
      (sFee.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSum mktK SIDE_LONG fData sPost + svmPflSum mktK SIDE_LONG lData sPost ∧
    (sPost.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSum mktK SIDE_SHORT fData sFee + svmPflSum mktK SIDE_SHORT lData sFee =
      (sFee.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSum mktK SIDE_SHORT fData sPost + svmPflSum mktK SIDE_SHORT lData sPost ∧
    (sPost.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fData sFee + svmPflCount mktK lData sFee =
      (sFee.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fData sPost + svmPflCount mktK lData sPost ∧
    (sPost.readU64 (mData + MktOff.oiLong)).toNat ≤ (sPost.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
    (sPost.readU64 (mData + MktOff.oiShort)).toNat ≤ (sPost.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
    (∀ m' : Pubkey, m' ≠ mktK →
      (∀ sd, svmPflSum m' sd fData sPost = svmPflSum m' sd fData sFee ∧ svmPflSum m' sd lData sPost = svmPflSum m' sd lData sFee) ∧
      svmPflCount m' fData sPost = svmPflCount m' fData sFee ∧ svmPflCount m' lData sPost = svmPflCount m' lData sFee) ∧
    (∀ m, SvmPflMktCoherent m fData sPost) ∧
    (∀ m, SvmPflMktCoherent m lData sPost) := by
  rw [bind_ok_iff] at hok; rcases hok with ⟨liqSlot, s1, hFA, hok⟩
  have hFA_S := findOrAllocLegSlot_spec lData mktKeyPtr mid liqSlot sFee s1 hl hFA
  have hFA_P := findOrAllocLegSlot_preserves_svm_side hl hmK_NW hDisjM_L hFA
  have hLiqIdx : liqSlot.toNat < 8 := hFA_S.1
  have hLlpV := legPtrAt_spanValid hl hLiqIdx
  have hM1 : memEqOutside s1.mem sFee.mem (inSpan lData PflOff.size) := fun x hx =>
    hFA_S.2.2 x (fun hin => hx (legPtrAt_inSpan_pfl hl hLiqIdx hin))
  have hok := bind_loadU8_ok hok
  have ⟨hSideOk, hok⟩ := bind_require_ok hok
  have hLiqSide : s1.readU8 (Program.legPtrAt lData liqSlot + LegOff.side) = SIDE_FLAT ∨
      s1.readU8 (Program.legPtrAt lData liqSlot + LegOff.side) = side := by
    rcases (Bool.or_eq_true _ _).mp hSideOk with h | h
    · exact Or.inl (beq_iff_eq.mp h)
    · exact Or.inr (beq_iff_eq.mp h)
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, hSetL, hok⟩
  have hSp1 : StackRoom s1 400 := by unfold StackRoom at hSp ⊢; rw [hFA_S.2.1]; exact hSp
  have hSetL_Sp := kernel_settleAndRefreshLeg_spec dData mData lData liqSlot curSlot _ false s1 s2 hd hm hl hLiqIdx hDM hDL hML (hSp1.mono (by decide)) hSetL
  have hSetL_S := settleAndRefreshLeg_preserves_svm_side hd hm hl hLiqIdx hDM hDL hML (hSp1.mono (by decide)) hSetL
  have hSetL_F := settleAndRefreshLeg_preserves_slot_fields hd hm hl hLiqIdx hDM hDL hML (hSp1.mono (by decide)) hSetL
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hCrL, hok⟩
  have hSp2 := hSetL_Sp.2.1.room_after (need := 344) hSp1
  have hCrL_S := creditLegRaw_svm_side_delta (mktK := mktK) hm hl hLiqIdx hML (hSp2.mono (by decide))
    (by rw [hSetL_F.1]; exact hFA_P.2.2.1) (by rw [hSetL_F.2.2.1]; exact hFA_P.2.1.trans hMKey)
    hSide (by rw [hSetL_F.2.1]; exact hLiqSide) (Nat.le_trans hRawClosePos (Nat.le_add_left _ _))
    (fun m => hSetL_S.2.2.2.2.2.2.2.2.2 m (hFA_P.2.2.2.2.2.2 m (hCohL m))) hCrL
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hIm, hok⟩
  have hSp3 := hCrL_S.2.1.room_after (need := 304) hSp2
  have hIm_S := kernel_requirePortfolioIm_spec lData freshCtx curSlot s3 s4 hl (hSp3.mono (by decide)) hIm
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s5, hDeb, hFree⟩
  have hSp4 := hIm_S.2.1.room_after (need := 112) hSp3
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hNoF_13 : ∀ x, inSpan fData PflOff.size x → s3.mem x = sFee.mem x := fun x hx => by
    have h23 : s3.mem x = s2.mem x := hCrL_S.1 x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hf.1 hx.1; omega)
      fun hlr => by rcases hlr with h | h
                    · exact not_inSpan_of_spansDisjoint hMF hx (hm.inSpan_sub (by decide) h)
                    · exact not_inSpan_of_spansDisjoint hFL ((syncLegFootprint_sub_pflMut hl hLiqIdx h).subset_pfl hl) hx
    have h12 : s2.mem x = s1.mem x := hSetL_S.2.2.2.2.2.2.1 fData hf hFL.symm hDF hMF x hx
    exact h23.trans (h12.trans (hM1 x fun hin => not_inSpan_of_spansDisjoint hFL hin hx))
  have hF_34 : ∀ x, inSpan fData PflOff.size x → s4.mem x = s3.mem x := fun x hx =>
    hIm_S.1 x fun hlt => by have := Nat.le_trans hf.1 hx.1; omega
  have hF_04 : ∀ x, inSpan fData PflOff.size x → s4.mem x = sFee.mem x := fun x hx => (hF_34 x hx).trans (hNoF_13 x hx)
  have hF_Lp := legPtrAt_spanValid hf hIdx
  have hAct0 : LegOff.active.toNat = 0 := rfl; have hSd1 : LegOff.side.toNat = 1 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
  have hF_EqAct : s4.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = sFee.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) :=
    hF_04 _ (legPtrAt_inSpan_pfl hf hIdx (hF_Lp.inSpan_sub (w := 1) (by decide) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by have := hF_Lp.2; rw [hStr] at this; omega), h1]; omega⟩))
  have hF_EqSide : s4.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = sFee.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) :=
    hF_04 _ (legPtrAt_inSpan_pfl hf hIdx (hF_Lp.inSpan_sub (w := 1) (by decide) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by have := hF_Lp.2; rw [hStr] at this; omega), h1]; omega⟩))
  have hF_EqMkt : readPubkey s4 (Program.legPtrAt fData slotIdx + LegOff.market) = readPubkey sFee (Program.legPtrAt fData slotIdx + LegOff.market) :=
    readPubkey_eq_of_memEqRange (hF_Lp.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hF_04 x (legPtrAt_inSpan_pfl hf hIdx (hF_Lp.inSpan_sub (by decide) hx))
  have hF_EqRaw : s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = sFee.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) :=
    readU64_eq_of_memEqRange (hF_Lp.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
      fun x hx => hF_04 x (legPtrAt_inSpan_pfl hf hIdx (hF_Lp.inSpan_sub (by decide) hx))
  have hF_EqAll : (∀ m sd, svmPflSum m sd fData s4 = svmPflSum m sd fData sFee) ∧
      (∀ m, svmPflCount m fData s4 = svmPflCount m fData sFee) ∧ (∀ m, SvmPflMktCoherent m fData s4) := by
    have hLeg : ∀ j : Nat, j < 8 →
        let lpj := Program.legPtrAt fData (UInt64.ofNat j)
        s4.readU8 (lpj + LegOff.active) = sFee.readU8 (lpj + LegOff.active) ∧
        s4.readU8 (lpj + LegOff.side) = sFee.readU8 (lpj + LegOff.side) ∧
        readPubkey s4 (lpj + LegOff.market) = readPubkey sFee (lpj + LegOff.market) ∧
        s4.readU64 (lpj + LegOff.rawBasis) = sFee.readU64 (lpj + LegOff.rawBasis) := fun j hj => by
      have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
      have hLj := legPtrAt_spanValid hf hjU
      have hL2 : (Program.legPtrAt fData (UInt64.ofNat j)).toNat + 104 < 2 ^ 64 := by have := hLj.2; rw [hStr] at this; exact this
      exact ⟨hF_04 _ (legPtrAt_inSpan_pfl hf hjU (hLj.inSpan_sub (w := 1) (by decide) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1]; omega⟩)),
             hF_04 _ (legPtrAt_inSpan_pfl hf hjU (hLj.inSpan_sub (w := 1) (by decide) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1]; omega⟩)),
             readPubkey_eq_of_memEqRange (hLj.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1 fun x hx => hF_04 x (legPtrAt_inSpan_pfl hf hjU (hLj.inSpan_sub (by decide) hx)),
             readU64_eq_of_memEqRange (hLj.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1 fun x hx => hF_04 x (legPtrAt_inSpan_pfl hf hjU (hLj.inSpan_sub (by decide) hx))⟩
    refine ⟨fun m sd => sumN_congr _ _ 8 fun j hj => by obtain ⟨h1, h2, h3, h4⟩ := hLeg j hj; unfold svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4],
            fun m => countN_congr _ _ 8 fun j hj => by obtain ⟨h1, h2, h3, h4⟩ := hLeg j hj; unfold svmLegOpen; dsimp only; rw [h1, h2, h3, h4],
            fun m j hj hA hM => by obtain ⟨h1, h2, h3, h4⟩ := hLeg j hj; rw [h2, h4]; exact hCohF m j hj (by rwa [← h1]) (by rwa [← h3])⟩
  have hDeb_S := debitLegRaw_svm_side_delta (mktK := mktK) hm hf hIdx hMF (hSp4.mono (by decide))
    (by rw [hF_EqAct]; exact hActF) (by rw [hF_EqMkt]; exact hMktF) hSide (by rw [hF_EqSide]; exact hSideF) (by rw [hF_EqRaw]; exact hSubLe) hF_EqAll.2.2 hDeb
  have hSp5 := hDeb_S.2.1.room_after (need := 72) hSp4
  have hFree_Spec := kernel_freeLegIfEmpty_spec fData slotIdx s5 sPost hf hIdx hFree
  have hFree_S := freeLegIfEmpty_preserves_svm_side hf hIdx hFree
  have hNoL_46 : ∀ x, inSpan lData PflOff.size x → sPost.mem x = s4.mem x := fun x hx => by
    have h56 : sPost.mem x = s5.mem x := hFree_Spec.1 x fun h => not_inSpan_of_spansDisjoint hFL hx (legPtrAt_inSpan_pfl hf hIdx h)
    have h45 : s5.mem x = s4.mem x := hDeb_S.1 x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hl.1 hx.1; omega)
      fun hlr => by rcases hlr with h | h
                    · exact not_inSpan_of_spansDisjoint hML hx (hm.inSpan_sub (by decide) h)
                    · exact not_inSpan_of_spansDisjoint hFL hx ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf)
    exact h56.trans h45
  have hL_Post4 := svmPfl_eq_of_mem_eq hl hNoL_46
  have hL_43 : (∀ m sd, svmPflSum m sd lData s4 = svmPflSum m sd lData s3) ∧
      (∀ m, svmPflCount m lData s4 = svmPflCount m lData s3) ∧
      (∀ m, SvmPflMktCoherent m lData s4) := by
    have hMem43 : ∀ x, inSpan lData PflOff.size x → s4.mem x = s3.mem x := fun x hx =>
      hIm_S.1 x fun hlt => by have := Nat.le_trans hl.1 hx.1; omega
    have hEq := svmPfl_eq_of_mem_eq hl hMem43
    exact ⟨hEq.1, hEq.2.1, fun m => hEq.2.2 m (hCrL_S.2.2.2.2.2.2.2 m)⟩
  have hMemOut : memEqOutside sPost.mem sFee.mem (MemStackOr (fun x =>
      inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨
      inSpan fData PflOff.size x ∨ inSpan lData PflOff.size x)) := fun x hx => by
    have hNotD : ¬ inSpan dData DexOff.size x := fun h => hx (Or.inr (Or.inl h))
    have hNotM : ¬ inSpan mData MktOff.size x := fun h => hx (Or.inr (Or.inr (Or.inl h)))
    have hNotF : ¬ inSpan fData PflOff.size x := fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hNotL : ¬ inSpan lData PflOff.size x := fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr h))))
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have h56 := hFree_Spec.1 x fun h => hNotF (legPtrAt_inSpan_pfl hf hIdx h)
    have h45 := hDeb_S.1 x fun hm2 => hm2.elim hNotSt fun hlr => hlr.elim (fun h => hNotM (hm.inSpan_sub (by decide) h)) (fun h => hNotF ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf))
    have h34 := hIm_S.1 x hNotSt
    have h23 := hCrL_S.1 x fun hm2 => hm2.elim hNotSt fun hlr => hlr.elim (fun h => hNotM (hm.inSpan_sub (by decide) h)) (fun h => hNotL ((syncLegFootprint_sub_pflMut hl hLiqIdx h).subset_pfl hl))
    have h12 := hSetL_Sp.1 x fun hm2 => hm2.elim hNotSt fun hsf => by
      rcases hsf with h | h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
      · exact hNotD (hd.inSpan_sub (by decide) h)
      · exact hNotM (hm.inSpan_sub (by decide) h)
      · exact hNotM (hm.inSpan_sub (by decide) h)
      · exact hNotM (hm.inSpan_sub (by decide) h)
      · exact hNotM (hm.inSpan_sub (by decide) h)
      · exact hNotD (hd.inSpan_sub (by decide) h)
      · exact hNotD (hd.inSpan_sub (by decide) h)
      · exact hNotM (hm.inSpan_sub (by decide) h)
      · exact hNotM (hm.inSpan_sub (by decide) h)
      · rcases h with h | h | h | h
        · exact hNotD (hd.inSpan_sub (by decide) h)
        · exact hNotM (hm.inSpan_sub (by decide) h)
        · exact hNotM (hm.inSpan_sub (by decide) h)
        · exact hNotM (hm.inSpan_sub (by decide) h)
      · exact hNotL ((syncLegFootprint_sub_pflMut hl hLiqIdx h).subset_pfl hl)
    have h01 := hM1 x hNotL
    rw [h56, h45, h34, h23, h12, h01]
  have hMktU64_Post5 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sPost.readU64 (mData + o) = s5.readU64 (mData + o) := fun o ho =>
    readU64_eq_of_memEqRange (hm.off_noWrap ho (by decide)).2.1 fun x hx =>
      hFree_Spec.1 x fun hin => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx hin) (hm.inSpan_sub ho hx)
  have hMktU64_34 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s4.readU64 (mData + o) = s3.readU64 (mData + o) := fun o ho =>
    readU64_eq_of_memEqRange (hm.off_noWrap ho (by decide)).2.1 fun x hx =>
      hIm_S.1 x fun hlt => by have := (hm.off_noWrap ho (by decide)).2.2; unfold inSpan at hx; omega
  have hMktU64_01 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s1.readU64 (mData + o) = sFee.readU64 (mData + o) := fun o ho =>
    readU64_eq_of_memEqRange (hm.off_noWrap ho (by decide)).2.1 fun x hx =>
      hM1 x fun hin => not_inSpan_of_spansDisjoint hML hin (hm.inSpan_sub ho hx)
  have hSet_Hdr := settleRefresh_preserves_hdrs hd hm hl hDM hDL hML hLiqIdx hSetL_Sp.1
  have hLegRaw_Hdr : ∀ {fX slX sa sb} (hfX : PflPtrValid fX) (hMFX : spansDisjoint mData MktOff.size fX PflOff.size)
      (hSX : slX.toNat < 8), memEqOutside sb.mem sa.mem (MemStackOr (LegRawFootprint mData fX slX)) →
      sb.readU32 (mData + 0) = sa.readU32 (mData + 0) ∧
      readPubkey sb (mData + MktOff.dex) = readPubkey sa (mData + MktOff.dex) ∧
      sb.readU32 (fX + 0) = sa.readU32 (fX + 0) ∧
      readPubkey sb (fX + PflOff.dex) = readPubkey sa (fX + PflOff.dex) := fun {fX slX sa sb} hfX hMFX hSX hM => by
    have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hNM : ∀ x, (inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.dex) 32 x) → ¬ LegRawFootprint mData _ slX x := fun x hx hlr => by
      have hxm := hx.elim (hm.inSpan_sub (by decide)) (hm.inSpan_sub (by decide))
      rcases hlr with h | h
      · rcases hx with h1 | h2; exact (mkt_hdr_disj_span hm (by decide) h).1 h1; exact (mkt_hdr_disj_span hm (by decide) h).2 h2
      · exact not_inSpan_of_spansDisjoint hMFX ((syncLegFootprint_sub_pflMut hfX hSX h).subset_pfl hfX) hxm
    have hNF : ∀ x, (inSpan (_ + 0) 4 x ∨ inSpan (_ + PflOff.dex) 32 x) → ¬ LegRawFootprint mData _ slX x := fun x hx hlr => by
      have hxf := hx.elim (hfX.inSpan_sub (by decide)) (hfX.inSpan_sub (by decide))
      rcases hlr with h | h
      · exact not_inSpan_of_spansDisjoint hMFX hxf (hm.inSpan_sub (by decide) h)
      · have := pflMut_hdr_disj hfX (syncLegFootprint_sub_pflMut hfX hSX h); exact hx.elim this.1 this.2
    exact ⟨readU32_eq_of_memEqRange (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
            (fun x hx => hM x fun hm2 => hm2.elim (fun hlt => by have := (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNM x (Or.inl hx))),
          readPubkey_eq_of_memEqRange (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1
            (fun x hx => hM x fun hm2 => hm2.elim (fun hlt => by have := (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNM x (Or.inr hx))),
          readU32_eq_of_memEqRange (hfX.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
            (fun x hx => hM x fun hm2 => hm2.elim (fun hlt => by have := (hfX.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNF x (Or.inl hx))),
          readPubkey_eq_of_memEqRange (hfX.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
            (fun x hx => hM x fun hm2 => hm2.elim (fun hlt => by have := (hfX.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNF x (Or.inr hx)))⟩
  have hCr_Hdr := hLegRaw_Hdr hl hML hLiqIdx hCrL_S.1
  have hDeb_Hdr := hLegRaw_Hdr hf hMF hIdx hDeb_S.1
  have hFree_Hdr : sPost.readU32 (mData + 0) = s5.readU32 (mData + 0) ∧
      readPubkey sPost (mData + MktOff.dex) = readPubkey s5 (mData + MktOff.dex) ∧
      sPost.readU32 (fData + 0) = s5.readU32 (fData + 0) ∧
      readPubkey sPost (fData + PflOff.dex) = readPubkey s5 (fData + PflOff.dex) :=
    ⟨readU32_eq_of_memEqRange (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
      (fun x hx => hFree_Spec.1 x fun hin => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx hin) (hm.inSpan_sub (by decide) hx)),
     readPubkey_eq_of_memEqRange (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1
      (fun x hx => hFree_Spec.1 x fun hin => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx hin) (hm.inSpan_sub (by decide) hx)),
     readU32_eq_of_memEqRange (hf.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
      (fun x hx => hFree_Spec.1 x fun hin => (pflMut_hdr_disj hf (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hf hIdx hin)))))).1 hx),
     readPubkey_eq_of_memEqRange (hf.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
      (fun x hx => hFree_Spec.1 x fun hin => (pflMut_hdr_disj hf (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hf hIdx hin)))))).2 hx)⟩
  have hIm_Hdr : s4.readU32 (mData + 0) = s3.readU32 (mData + 0) ∧
      readPubkey s4 (mData + MktOff.dex) = readPubkey s3 (mData + MktOff.dex) ∧
      s4.readU32 (lData + 0) = s3.readU32 (lData + 0) ∧
      readPubkey s4 (lData + PflOff.dex) = readPubkey s3 (lData + PflOff.dex) :=
    have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    ⟨readU32_eq_of_memEqRange (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (fun x hx => hIm_S.1 x fun hlt => by have := (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega),
     readPubkey_eq_of_memEqRange (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1 (fun x hx => hIm_S.1 x fun hlt => by have := (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega),
     readU32_eq_of_memEqRange (hl.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (fun x hx => hIm_S.1 x fun hlt => by have := (hl.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega),
     readPubkey_eq_of_memEqRange (hl.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 (fun x hx => hIm_S.1 x fun hlt => by have := (hl.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega)⟩
  have hFA_Hdr : s1.readU32 (mData + 0) = sFee.readU32 (mData + 0) ∧
      readPubkey s1 (mData + MktOff.dex) = readPubkey sFee (mData + MktOff.dex) ∧
      s1.readU32 (lData + 0) = sFee.readU32 (lData + 0) ∧
      readPubkey s1 (lData + PflOff.dex) = readPubkey sFee (lData + PflOff.dex) :=
    ⟨readU32_eq_of_memEqRange (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (fun x hx => hM1 x fun hin => not_inSpan_of_spansDisjoint hML hin (hm.inSpan_sub (by decide) hx)),
     readPubkey_eq_of_memEqRange (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1 (fun x hx => hM1 x fun hin => not_inSpan_of_spansDisjoint hML hin (hm.inSpan_sub (by decide) hx)),
     readU32_eq_of_memEqRange (hl.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (fun x hx => hFA_S.2.2 x fun hin => (pflMut_hdr_disj hl (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hl hLiqIdx hin)))))).1 hx),
     readPubkey_eq_of_memEqRange (hl.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 (fun x hx => hFA_S.2.2 x fun hin => (pflMut_hdr_disj hl (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hl hLiqIdx hin)))))).2 hx)⟩
  have hF_Hdr04 : s4.readU32 (fData + 0) = sFee.readU32 (fData + 0) ∧
      readPubkey s4 (fData + PflOff.dex) = readPubkey sFee (fData + PflOff.dex) :=
    ⟨readU32_eq_of_memEqRange (hf.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (fun x hx => hF_04 x (hf.inSpan_sub (by decide) hx)),
     readPubkey_eq_of_memEqRange (hf.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 (fun x hx => hF_04 x (hf.inSpan_sub (by decide) hx))⟩
  have hL_HdrPost4 : sPost.readU32 (lData + 0) = s4.readU32 (lData + 0) ∧
      readPubkey sPost (lData + PflOff.dex) = readPubkey s4 (lData + PflOff.dex) :=
    ⟨readU32_eq_of_memEqRange (hl.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (fun x hx => hNoL_46 x (hl.inSpan_sub (by decide) hx)),
     readPubkey_eq_of_memEqRange (hl.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 (fun x hx => hNoL_46 x (hl.inSpan_sub (by decide) hx))⟩
  have hM_Post0 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      (s2.readU64 (mData + o) = s1.readU64 (mData + o)) →
      sPost.readU64 (mData + o) = sFee.readU64 (mData + o) := fun o ho hDA h12 => by
    rw [hMktU64_Post5 o ho, hDeb_S.2.2.1 o ho hDA, hMktU64_34 o ho, hCrL_S.2.2.1 o ho hDA, h12, hMktU64_01 o ho]
  have hEqRL := hM_Post0 MktOff.rawBasisLong (by decide) (by decide) hSetL_S.1
  have hEqRS := hM_Post0 MktOff.rawBasisShort (by decide) (by decide) hSetL_S.2.1
  have hEqOiL := hM_Post0 MktOff.oiLong (by decide) (by decide) hSetL_S.2.2.1
  have hEqOiS := hM_Post0 MktOff.oiShort (by decide) (by decide) hSetL_S.2.2.2.1
  have hAct56 : sPost.readU64 (mData + MktOff.activeLegs) = s5.readU64 (mData + MktOff.activeLegs) := hMktU64_Post5 MktOff.activeLegs (by decide)
  have hAct34 : s4.readU64 (mData + MktOff.activeLegs) = s3.readU64 (mData + MktOff.activeLegs) := hMktU64_34 MktOff.activeLegs (by decide)
  have hAct12 := hSetL_S.2.2.2.2.1
  have hAct01 := hMktU64_01 MktOff.activeLegs (by decide)
  have hSumEqSide : ∀ sd : UInt8, (sd = SIDE_LONG ∨ sd = SIDE_SHORT) →
      (svmPflSum mktK sd fData sPost + svmPflSum mktK sd lData sPost =
        svmPflSum mktK sd fData sFee + svmPflSum mktK sd lData sFee) := fun sd hsd => by
    have hL5 := hL_Post4.1 mktK sd; have hL4 := hL_43.1 mktK sd
    have hL1 := hFA_P.2.2.2.2.1 mktK sd; have hL2 := hSetL_S.2.2.2.2.2.2.2.1 mktK sd
    have hF6 := hFree_S.1 mktK sd; have hF4 := hF_EqAll.1 mktK sd
    rcases hSide with rfl | rfl
    · rcases hsd with rfl | rfl
      · have hCr := hCrL_S.2.2.2.1; have hDb := hDeb_S.2.2.2.1; omega
      · have hCr := hCrL_S.2.2.2.2.1; have hDb := hDeb_S.2.2.2.2.1
        simp only [beq_self_eq_true, ↓reduceIte] at hCr hDb; omega
    · rcases hsd with rfl | rfl
      · have hCr := hCrL_S.2.2.2.2.1; have hDb := hDeb_S.2.2.2.2.1
        have hF : (SIDE_SHORT == SIDE_LONG) = false := rfl
        simp only [hF, Bool.false_eq_true, ↓reduceIte] at hCr hDb; omega
      · have hCr := hCrL_S.2.2.2.1; have hDb := hDeb_S.2.2.2.1; omega
  refine ⟨hMemOut,
    hFree_Hdr.1.trans (hDeb_Hdr.1.trans (hIm_Hdr.1.trans (hCr_Hdr.1.trans (hSet_Hdr.1.trans hFA_Hdr.1)))),
    hFree_Hdr.2.1.trans (hDeb_Hdr.2.1.trans (hIm_Hdr.2.1.trans (hCr_Hdr.2.1.trans (hSet_Hdr.2.1.trans hFA_Hdr.2.1)))),
    hFree_Hdr.2.2.1.trans (hDeb_Hdr.2.2.1.trans hF_Hdr04.1),
    hFree_Hdr.2.2.2.trans (hDeb_Hdr.2.2.2.trans hF_Hdr04.2),
    hL_HdrPost4.1.trans (hIm_Hdr.2.2.1.trans (hCr_Hdr.2.2.1.trans (hSet_Hdr.2.2.1.trans hFA_Hdr.2.2.1))),
    hL_HdrPost4.2.trans (hIm_Hdr.2.2.2.trans (hCr_Hdr.2.2.2.trans (hSet_Hdr.2.2.2.trans hFA_Hdr.2.2.2))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hSumEqSide SIDE_LONG (Or.inl rfl); rw [hEqRL]; omega
  · have := hSumEqSide SIDE_SHORT (Or.inr rfl); rw [hEqRS]; omega
  · have hC_L6 := hL_Post4.2.1 mktK; have hC_L4 := hL_43.2.1 mktK; have hC_L3 := hCrL_S.2.2.2.2.2.1
    have hC_L2 := hSetL_S.2.2.2.2.2.2.2.2.1 mktK; have hC_L1 := hFA_P.2.2.2.2.2.1 mktK
    have hC_F6 := hFree_S.2.1 mktK; have hC_F5 := hDeb_S.2.2.2.2.2.1; have hC_F4 := hF_EqAll.2.1 mktK
    rw [hAct56]; rw [hAct34] at hC_F5; rw [hAct12, hAct01] at hC_L3; omega
  · rw [hEqOiL, hEqRL]; exact hPreOi.1
  · rw [hEqOiS, hEqRS]; exact hPreOi.2
  · intro m' hm'
    have hOF := hDeb_S.2.2.2.2.2.2.1 m' hm'
    have hOL := hCrL_S.2.2.2.2.2.2.1 m' hm'
    refine ⟨fun sd => ⟨(hFree_S.1 m' sd).trans ((hOF.1 sd).trans (hF_EqAll.1 m' sd)),
        (hL_Post4.1 m' sd).trans ((hL_43.1 m' sd).trans ((hOL.1 sd).trans ((hSetL_S.2.2.2.2.2.2.2.1 m' sd).trans (hFA_P.2.2.2.2.1 m' sd))))⟩,
      (hFree_S.2.1 m').trans ((hOF.2).trans (hF_EqAll.2.1 m')),
      (hL_Post4.2.1 m').trans ((hL_43.2.1 m').trans ((hOL.2).trans ((hSetL_S.2.2.2.2.2.2.2.2.1 m').trans (hFA_P.2.2.2.2.2.1 m'))))⟩
  · exact fun m => hFree_S.2.2 m (hDeb_S.2.2.2.2.2.2.2 m)
  · exact fun m => hL_Post4.2.2 m (hL_43.2.2 m)

private theorem op12_mode0_delta
    {mData fData slotIdx curSlot rawClose : UInt64}
    {mktK : Pubkey} {side : UInt8}
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSide : side = SIDE_LONG ∨ side = SIDE_SHORT)
    (hRawClosePos : 0 < rawClose.toNat)
    {sFee sPost : SvmState}
    (hSp : StackRoom sFee 120)
    (hActF : sFee.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hMktF : readPubkey sFee (Program.legPtrAt fData slotIdx + LegOff.market) = mktK)
    (hSideF : sFee.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = side)
    (hSubLe : rawClose.toNat ≤ (sFee.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat)
    (hPreOi : (sFee.readU64 (mData + MktOff.oiLong)).toNat ≤ (sFee.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
              (sFee.readU64 (mData + MktOff.oiShort)).toNat ≤ (sFee.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hCohF : ∀ m, SvmPflMktCoherent m fData sFee)
    (hok : (do
      if (← loadU8 mData MktOff.status) == STATUS_WINDDOWN then
        if side == SIDE_LONG then
          Program.closeSingleLegSide mData MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong rawClose true
        else
          Program.closeSingleLegSide mData MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort rawClose true
      else
        let oiL ← loadU64 mData MktOff.oiLong
        let oiS ← loadU64 mData MktOff.oiShort
        let rL  ← loadU64 mData MktOff.rawBasisLong
        let rS  ← loadU64 mData MktOff.rawBasisShort
        let minOi := if oiL < oiS then oiL else oiS
        let oiSide  := if side == SIDE_LONG then oiL else oiS
        let rawSide := if side == SIDE_LONG then rL  else rS
        let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
        let mut eff := if effProp < minOi then effProp else minOi
        let rL' ← checkedSub64 rL (if side == SIDE_LONG  then rawClose else 0)
        let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
        if eff < minOi then
          let remOi := minOi - eff
          if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
            eff := minOi
        let oiL' := oiL - eff
        let oiS' := oiS - eff
        SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
        storeU64 mData MktOff.oiLong oiL'
        storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rL'
        storeU64 mData MktOff.rawBasisShort rS'
        storeU64 mData MktOff.adlLong  (← Program.deriveAdlU64 oiL' rL')
        storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      Program.debitLegRaw mData fData slotIdx rawClose curSlot
      Program.freeLegIfEmpty fData slotIdx) sFee = .ok () sPost) :
    memEqOutside sPost.mem sFee.mem (MemStackOr (fun x => inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x)) ∧
    sPost.readU32 (mData + 0) = sFee.readU32 (mData + 0) ∧
    readPubkey sPost (mData + MktOff.dex) = readPubkey sFee (mData + MktOff.dex) ∧
    sPost.readU32 (fData + 0) = sFee.readU32 (fData + 0) ∧
    readPubkey sPost (fData + PflOff.dex) = readPubkey sFee (fData + PflOff.dex) ∧
    (sPost.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSum mktK SIDE_LONG fData sFee =
      (sFee.readU64 (mData + MktOff.rawBasisLong)).toNat + svmPflSum mktK SIDE_LONG fData sPost ∧
    (sPost.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSum mktK SIDE_SHORT fData sFee =
      (sFee.readU64 (mData + MktOff.rawBasisShort)).toNat + svmPflSum mktK SIDE_SHORT fData sPost ∧
    (sPost.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fData sFee =
      (sFee.readU64 (mData + MktOff.activeLegs)).toNat + svmPflCount mktK fData sPost ∧
    (sPost.readU64 (mData + MktOff.oiLong)).toNat ≤ (sPost.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
    (sPost.readU64 (mData + MktOff.oiShort)).toNat ≤ (sPost.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
    (∀ m' : Pubkey, m' ≠ mktK →
      (∀ sd, svmPflSum m' sd fData sPost = svmPflSum m' sd fData sFee) ∧
      svmPflCount m' fData sPost = svmPflCount m' fData sFee) ∧
    (∀ m, SvmPflMktCoherent m fData sPost) := by
  have hok := bind_loadU8_ok hok
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hMktClose : ∃ sM : SvmState,
      memEqOutside sM.mem sFee.mem (MemStackOr (fun x => inSpan (mData + MktOff.oiLong) 48 x)) ∧
      StackStep sFee sM 48 ∧
      (sM.readU64 (mData + MktOff.rawBasisLong)).toNat + (if side == SIDE_LONG then rawClose.toNat else 0) =
        (sFee.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
      (sM.readU64 (mData + MktOff.rawBasisShort)).toNat + (if side == SIDE_SHORT then rawClose.toNat else 0) =
        (sFee.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
      (sM.readU64 (mData + MktOff.oiLong)).toNat ≤ (sM.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
      (sM.readU64 (mData + MktOff.oiShort)).toNat ≤ (sM.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
      (do Program.debitLegRaw mData fData slotIdx rawClose curSlot; Program.freeLegIfEmpty fData slotIdx) sM = .ok () sPost := by
    have h48_sub : ∀ {o : UInt64}, 208 ≤ o.toNat → o.toNat + 8 ≤ 256 →
        ∀ x, inSpan (mData + o) 8 x → inSpan (mData + MktOff.oiLong) 48 x := fun {o} h1 h2 x hx => by
      have hm2 : mData.toNat + 464 < 2 ^ 64 := by have := hm.2; have : MktOff.size.toNat = 464 := rfl; omega
      have hNWo := u64_add_toNat_noWrap (a := mData) (b := o) (by omega)
      have hOL : MktOff.oiLong.toNat = 208 := rfl; have h48 : (48 : UInt64).toNat = 48 := rfl
      have hNW : (mData + MktOff.oiLong).toNat = mData.toNat + 208 := u64_add_toNat_noWrap (by omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      unfold inSpan at hx ⊢; rw [hNW, h48]; rw [hNWo, h8] at hx; omega
    rcases ite_sol_cases hok with hWd | hAct
    · by_cases hs : (side == SIDE_LONG) = true
      · simp only [hs, ↓reduceIte] at hWd
        have hSideEq : side = SIDE_LONG := beq_iff_eq.mp hs
        subst hSideEq
        rw [bind_ok_iff] at hWd; rcases hWd with ⟨_, s1, hCls, hDeb⟩
        have hC := closeSingleLegSide_winddown_spec hm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hSp.mono (by decide)) hCls
        have hRLNat : (s1.readU64 (mData + MktOff.rawBasisLong)).toNat + rawClose.toNat = (sFee.readU64 (mData + MktOff.rawBasisLong)).toNat := by
          have := hC.2.2.1; have hEq := hC.2.2.2.1
          rw [hEq, u64_sub_toNat_noWrap this]; omega
        have hNotS : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
            (o = MktOff.oiShort ∨ o = MktOff.rawBasisShort) →
            s1.readU64 (mData + o) = sFee.readU64 (mData + o) := fun o ho hO => by
          refine hm.memEqOutside_readU64 ho hC.1 fun x hx hin => ?_
          rcases hin with h | h | h <;> rcases hO with rfl | rfl <;>
            exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        refine ⟨s1, memEqOutside_weaken hC.1 (fun x hm2 => hm2.elim Or.inl fun hf => Or.inr (hf.elim (h48_sub (by decide) (by decide) x) (fun hf2 => hf2.elim (h48_sub (by decide) (by decide) x) (h48_sub (by decide) (by decide) x)))),
          stackStep_mono hC.2.1 (by decide), ?_, ?_, hC.2.2.2.2 hRawClosePos hPreOi.1, ?_, hDeb⟩
        · simp only [beq_self_eq_true, ↓reduceIte]; exact hRLNat
        · have hF : (SIDE_LONG == SIDE_SHORT) = false := rfl
          simp only [hF, Bool.false_eq_true, ↓reduceIte, hNotS MktOff.rawBasisShort (by decide) (Or.inr rfl)]; omega
        · rw [hNotS MktOff.oiShort (by decide) (Or.inl rfl), hNotS MktOff.rawBasisShort (by decide) (Or.inr rfl)]
          exact hPreOi.2
      · have hsF : (side == SIDE_LONG) = false := Bool.eq_false_iff.mpr hs
        simp only [hsF, Bool.false_eq_true, ↓reduceIte] at hWd
        have hSideEq : side = SIDE_SHORT := by
          rcases hSide with rfl | rfl
          · exact absurd rfl hs
          · rfl
        subst hSideEq
        rw [bind_ok_iff] at hWd; rcases hWd with ⟨_, s1, hCls, hDeb⟩
        have hC := closeSingleLegSide_winddown_spec hm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hSp.mono (by decide)) hCls
        have hRSNat : (s1.readU64 (mData + MktOff.rawBasisShort)).toNat + rawClose.toNat = (sFee.readU64 (mData + MktOff.rawBasisShort)).toNat := by
          have := hC.2.2.1; have hEq := hC.2.2.2.1
          rw [hEq, u64_sub_toNat_noWrap this]; omega
        have hNotL : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
            (o = MktOff.oiLong ∨ o = MktOff.rawBasisLong) →
            s1.readU64 (mData + o) = sFee.readU64 (mData + o) := fun o ho hO => by
          refine hm.memEqOutside_readU64 ho hC.1 fun x hx hin => ?_
          rcases hin with h | h | h <;> rcases hO with rfl | rfl <;>
            exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        refine ⟨s1, memEqOutside_weaken hC.1 (fun x hm2 => hm2.elim Or.inl fun hf => Or.inr (hf.elim (h48_sub (by decide) (by decide) x) (fun hf2 => hf2.elim (h48_sub (by decide) (by decide) x) (h48_sub (by decide) (by decide) x)))),
          stackStep_mono hC.2.1 (by decide), ?_, ?_, ?_, hC.2.2.2.2 hRawClosePos hPreOi.2, hDeb⟩
        · have hF : (SIDE_SHORT == SIDE_LONG) = false := rfl
          simp only [hF, Bool.false_eq_true, ↓reduceIte, hNotL MktOff.rawBasisLong (by decide) (Or.inr rfl)]; omega
        · simp only [beq_self_eq_true, ↓reduceIte]; exact hRSNat
        · rw [hNotL MktOff.oiLong (by decide) (Or.inl rfl), hNotL MktOff.rawBasisLong (by decide) (Or.inr rfl)]
          exact hPreOi.1
    · have hAct := bind_loadU64_ok hAct; have hAct := bind_loadU64_ok hAct
      have hAct := bind_loadU64_ok hAct; have hAct := bind_loadU64_ok hAct
      rw [bind_ok_iff] at hAct; rcases hAct with ⟨effProp, sp1, hProp, hAct⟩
      have ⟨hAccP, hStP⟩ := proportionalOiForRawU64_frame _ _ _ effProp sFee sp1 (hSp.mono (by decide)) hProp
      rcases bind_pureM_ok (PureM.checkedSub64 _ _) hAct with ⟨rL', hSubL, hAct⟩
      rcases (checkedSub64_ok_iff _ _ _ _ _ _).mp hSubL with ⟨hLeL, _, hRL'Nat, _⟩
      rcases bind_pureM_ok (PureM.checkedSub64 _ _) hAct with ⟨rS', hSubS, hAct⟩
      rcases (checkedSub64_ok_iff _ _ _ _ _ _).mp hSubS with ⟨hLeS, _, hRS'Nat, _⟩
      have hSp1 := hStP.room_after (need := 112) hSp
      have hEffEx : ∃ (eff : UInt64) (sp2 : SvmState), AccMemUnchanged sp1 sp2 ∧ StackStep sp1 sp2 16 ∧
          (let oiL := sFee.readU64 (mData + MktOff.oiLong); let oiS := sFee.readU64 (mData + MktOff.oiShort)
           let oiL' := oiL - eff; let oiS' := oiS - eff
           (do SolanaM.require (decide (oiL' ≤ rL') && decide (oiS' ≤ rS')) PErr.invalidParams
               storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
               storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
               storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
               storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
               Program.debitLegRaw mData fData slotIdx rawClose curSlot
               Program.freeLegIfEmpty fData slotIdx) sp2 = .ok () sPost) := by
        rcases ite_sol_cases hAct with hLT | hNoLT
        · rw [bind_ok_iff] at hLT; rcases hLT with ⟨d1, sa, hD1, hLT⟩
          have ⟨_, hAccD1, hStD1⟩ := deriveAdlU64_spec _ _ d1 sp1 sa (hSp1.mono (by decide)) hD1
          rw [bind_ok_iff] at hLT; rcases hLT with ⟨d2, sb, hD2, hLT⟩
          have ⟨_, hAccD2, hStD2⟩ := deriveAdlU64_spec _ _ d2 sa sb ((hStD1.room_after (need := 104) hSp1).mono (by decide)) hD2
          rcases ite_sol_cases hLT with hSnap | hKeep
          · exact ⟨_, sb, hAccD1.trans hAccD2, hStD1.trans hStD2, hSnap⟩
          · exact ⟨_, sb, hAccD1.trans hAccD2, hStD1.trans hStD2, hKeep⟩
        · exact ⟨_, sp1, AccMemUnchanged.refl sp1, StackStep.refl sp1 16, hNoLT⟩
      rcases hEffEx with ⟨eff, sp2, hAccP2, hStP2, hStores⟩
      have hSp2 := hStP2.room_after (need := 96) hSp1
      have ⟨hOiLe, hStores⟩ := bind_require_ok hStores
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOiLe
      rw [bind_ok_iff] at hStores; rcases hStores with ⟨_, sW1, hW1, hStores⟩; rw [storeU64_ok_iff] at hW1; subst sW1
      rw [bind_ok_iff] at hStores; rcases hStores with ⟨_, sW2, hW2, hStores⟩; rw [storeU64_ok_iff] at hW2; subst sW2
      rw [bind_ok_iff] at hStores; rcases hStores with ⟨_, sW3, hW3, hStores⟩; rw [storeU64_ok_iff] at hW3; subst sW3
      rw [bind_ok_iff] at hStores; rcases hStores with ⟨_, sW4, hW4, hStores⟩; rw [storeU64_ok_iff] at hW4; subst sW4
      rw [bind_ok_iff] at hStores; rcases hStores with ⟨aL', sA1, hAd1, hStores⟩
      have ⟨_, hAccA1, hStA1⟩ := deriveAdlU64_spec _ _ aL' _ sA1
        (⟨by simp only [writeU64_stackSp]; have := hSp2.1; omega, by simp only [writeU64_stackSp]; have := hSp2.2; omega⟩) hAd1
      rw [bind_ok_iff] at hStores; rcases hStores with ⟨_, sW5, hW5, hStores⟩; rw [storeU64_ok_iff] at hW5; subst sW5
      rw [bind_ok_iff] at hStores; rcases hStores with ⟨aS', sA2, hAd2, hStores⟩
      have hSpA2 := hStA1.room_after (need := 8) ⟨by simp only [writeU64_stackSp]; have := hSp2.1; omega, by simp only [writeU64_stackSp]; have := hSp2.2; omega⟩
      have ⟨_, hAccA2, hStA2⟩ := deriveAdlU64_spec _ _ aS' _ sA2
        (⟨by simp only [writeU64_stackSp]; exact hSpA2.1, by simp only [writeU64_stackSp]; exact hSpA2.2⟩) hAd2
      rw [bind_ok_iff] at hStores; rcases hStores with ⟨_, sM, hW6, hDeb⟩; rw [storeU64_ok_iff] at hW6; subst sM
      have hMemM : memEqOutside (sA2.writeU64 (mData + MktOff.adlShort) aS').mem sFee.mem (MemStackOr (fun x => inSpan (mData + MktOff.oiLong) 48 x)) := fun x hx => by
        have hNW : ∀ {o : UInt64}, 208 ≤ o.toNat → o.toNat + 8 ≤ 256 → (mData + o).toNat + 8 ≤ 2 ^ 64 ∧ ¬ inSpan (mData + o) 8 x := fun {o} h1 h2 =>
          ⟨(hm.off_noWrap (by have : MktOff.size.toNat = 464 := rfl; omega) (by decide)).2.1, fun hin => hx (Or.inr (h48_sub h1 h2 x hin))⟩
        rw [mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
            hAccA2 x (fun h => hx (Or.inl h)),
            mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
            hAccA1 x (fun h => hx (Or.inl h)),
            mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
            mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
            mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
            mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
            hAccP2 x (fun h => hx (Or.inl h)), hAccP x (fun h => hx (Or.inl h))]
      have hStepM : StackStep sFee (sA2.writeU64 (mData + MktOff.adlShort) aS') 48 := by
        have ha1 := hStA1.1; have ha2 := hStA1.2; simp only [writeU64_stackSp] at ha1 ha2
        have hb1 := hStA2.1; have hb2 := hStA2.2; simp only [writeU64_stackSp] at hb1 hb2
        have hc1 := hStP.1; have hc2 := hStP.2; have hd1 := hStP2.1; have hd2 := hStP2.2
        dsimp only [StackStep]; simp only [writeU64_stackSp]; exact ⟨by omega, by omega⟩
      have hRdPost : ∀ o : UInt64, (o = MktOff.oiLong ∨ o = MktOff.oiShort ∨ o = MktOff.rawBasisLong ∨ o = MktOff.rawBasisShort) →
          (sA2.writeU64 (mData + MktOff.adlShort) aS').readU64 (mData + o) =
          if o = MktOff.oiLong then sFee.readU64 (mData + MktOff.oiLong) - eff
          else if o = MktOff.oiShort then sFee.readU64 (mData + MktOff.oiShort) - eff
          else if o = MktOff.rawBasisLong then rL' else rS' := fun o ho => by
        have hNWo : (mData + o).toNat + 8 ≤ 2 ^ 64 := (hm.off_noWrap (by rcases ho with rfl | rfl | rfl | rfl <;> decide) (by decide)).2.1
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hNWA2 : ∀ x, inSpan (mData + o) 8 x → ¬ inSpan (mData + MktOff.adlShort) 8 x := fun x hx =>
          spanValid_field_disj hm (by rcases ho with rfl | rfl | rfl | rfl <;> decide) (by decide) (by rcases ho with rfl | rfl | rfl | rfl <;> decide) hx
        have hNWA1 : ∀ x, inSpan (mData + o) 8 x → ¬ inSpan (mData + MktOff.adlLong) 8 x := fun x hx =>
          spanValid_field_disj hm (by rcases ho with rfl | rfl | rfl | rfl <;> decide) (by decide) (by rcases ho with rfl | rfl | rfl | rfl <;> decide) hx
        rw [readU64_eq_of_memEqRange hNWo (fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (hNWA2 x hx)),
            hm.memEqOutside_readU64 (by rcases ho with rfl | rfl | rfl | rfl <;> decide) hAccA2.to_memStackOr (fun _ _ h => h),
            readU64_eq_of_memEqRange hNWo (fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (hNWA1 x hx)),
            hm.memEqOutside_readU64 (by rcases ho with rfl | rfl | rfl | rfl <;> decide) hAccA1.to_memStackOr (fun _ _ h => h)]
        rcases ho with rfl | rfl | rfl | rfl
        · rw [readU64_eq_of_memEqRange hNWo (fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)),
              readU64_eq_of_memEqRange hNWo (fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)),
              readU64_eq_of_memEqRange hNWo (fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)),
              SvmState.readU64_writeU64_same]; rfl
        · rw [readU64_eq_of_memEqRange hNWo (fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)),
              readU64_eq_of_memEqRange hNWo (fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)),
              SvmState.readU64_writeU64_same]; rfl
        · rw [readU64_eq_of_memEqRange hNWo (fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)),
              SvmState.readU64_writeU64_same]; rfl
        · rw [SvmState.readU64_writeU64_same]; rfl
      refine ⟨_, hMemM, hStepM, ?_, ?_, ?_, ?_, hDeb⟩
      · rw [hRdPost MktOff.rawBasisLong (Or.inr (Or.inr (Or.inl rfl)))]
        simp only [show MktOff.rawBasisLong ≠ MktOff.oiLong by decide, show MktOff.rawBasisLong ≠ MktOff.oiShort by decide, ↓reduceIte]
        rw [hRL'Nat]; by_cases hs : (side == SIDE_LONG) = true
        · simp only [hs, ↓reduceIte]; have := hLeL; simp only [hs, ↓reduceIte] at this; omega
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; have := hLeL; simp only [hs, Bool.false_eq_true, ↓reduceIte] at this; have : (0 : UInt64).toNat = 0 := rfl; omega
      · rw [hRdPost MktOff.rawBasisShort (Or.inr (Or.inr (Or.inr rfl)))]
        simp only [show MktOff.rawBasisShort ≠ MktOff.oiLong by decide, show MktOff.rawBasisShort ≠ MktOff.oiShort by decide, show MktOff.rawBasisShort ≠ MktOff.rawBasisLong by decide, ↓reduceIte]
        rw [hRS'Nat]; by_cases hs : (side == SIDE_SHORT) = true
        · simp only [hs, ↓reduceIte]; have := hLeS; simp only [hs, ↓reduceIte] at this; omega
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; have := hLeS; simp only [hs, Bool.false_eq_true, ↓reduceIte] at this; have : (0 : UInt64).toNat = 0 := rfl; omega
      · rw [hRdPost MktOff.oiLong (Or.inl rfl), hRdPost MktOff.rawBasisLong (Or.inr (Or.inr (Or.inl rfl)))]
        simp only [show MktOff.rawBasisLong ≠ MktOff.oiLong by decide, show MktOff.rawBasisLong ≠ MktOff.oiShort by decide, ↓reduceIte]
        exact hOiLe.1
      · rw [hRdPost MktOff.oiShort (Or.inr (Or.inl rfl)), hRdPost MktOff.rawBasisShort (Or.inr (Or.inr (Or.inr rfl)))]
        simp only [show MktOff.rawBasisShort ≠ MktOff.oiLong by decide, show MktOff.rawBasisShort ≠ MktOff.oiShort by decide, show MktOff.rawBasisShort ≠ MktOff.rawBasisLong by decide, ↓reduceIte]
        exact hOiLe.2
  rcases hMktClose with ⟨sM, hMemM, hStM, hRL_M, hRS_M, hOiL_M, hOiS_M, hDebFree⟩
  have hNoF_M : ∀ x, inSpan fData PflOff.size x → sM.mem x = sFee.mem x := fun x hx =>
    hMemM x fun hm2 => hm2.elim (fun hlt => by have := Nat.le_trans hf.1 hx.1; omega)
      fun hin => not_inSpan_of_spansDisjoint hMF hx (hm.inSpan_sub (by decide) hin)
  have hF_EqM := svmPfl_eq_of_mem_eq hf hNoF_M
  have hLpV := legPtrAt_spanValid hf hIdx
  have hAct0 : LegOff.active.toNat = 0 := rfl; have hSd1 : LegOff.side.toNat = 1 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
  have hF_Act : sM.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = sFee.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) :=
    hNoF_M _ (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (w := 1) (by decide) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by have := hLpV.2; rw [hStr] at this; omega), h1]; omega⟩))
  have hF_Side : sM.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = sFee.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) :=
    hNoF_M _ (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (w := 1) (by decide) ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by have := hLpV.2; rw [hStr] at this; omega), h1]; omega⟩))
  have hF_Mkt : readPubkey sM (Program.legPtrAt fData slotIdx + LegOff.market) = readPubkey sFee (Program.legPtrAt fData slotIdx + LegOff.market) :=
    readPubkey_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1 fun x hx => hNoF_M x (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx))
  have hF_Raw : sM.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = sFee.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) :=
    readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1 fun x hx => hNoF_M x (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx))
  rw [bind_ok_iff] at hDebFree; rcases hDebFree with ⟨_, s1, hDeb, hFree⟩
  have hSpM := hStM.room_after (need := 72) hSp
  have hDeb_S := debitLegRaw_svm_side_delta (mktK := mktK) hm hf hIdx hMF (hSpM.mono (by decide))
    (by rw [hF_Act]; exact hActF) (by rw [hF_Mkt]; exact hMktF) hSide (by rw [hF_Side]; exact hSideF) (by rw [hF_Raw]; exact hSubLe)
    (fun m => hF_EqM.2.2 m (hCohF m)) hDeb
  have hFree_Spec := kernel_freeLegIfEmpty_spec fData slotIdx s1 sPost hf hIdx hFree
  have hFree_S := freeLegIfEmpty_preserves_svm_side hf hIdx hFree
  have hMemOut : memEqOutside sPost.mem sFee.mem (MemStackOr (fun x => inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x)) := fun x hx => by
    have hNotM : ¬ inSpan mData MktOff.size x := fun h => hx (Or.inr (Or.inl h))
    have hNotF : ¬ inSpan fData PflOff.size x := fun h => hx (Or.inr (Or.inr h))
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have h12 := hFree_Spec.1 x fun h => hNotF (legPtrAt_inSpan_pfl hf hIdx h)
    have hM1 := hDeb_S.1 x fun hm2 => hm2.elim hNotSt fun hlr => hlr.elim (fun h => hNotM (hm.inSpan_sub (by decide) h)) (fun h => hNotF ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf))
    have h0M := hMemM x fun hm2 => hm2.elim hNotSt fun h => hNotM (hm.inSpan_sub (by decide) h)
    rw [h12, hM1, h0M]
  have hMktU64_Post1 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sPost.readU64 (mData + o) = s1.readU64 (mData + o) := fun o ho =>
    readU64_eq_of_memEqRange (hm.off_noWrap ho (by decide)).2.1 fun x hx =>
      hFree_Spec.1 x fun hin => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx hin) (hm.inSpan_sub ho hx)
  have hMktU64_0M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 48 } = true →
      sM.readU64 (mData + o) = sFee.readU64 (mData + o) := fun o ho hDisj =>
    hm.memEqOutside_readU64 ho hMemM fun x hx hin =>
      spanValid_field_disj hm ho (by decide) hDisj hx hin
  have hActPost : sPost.readU64 (mData + MktOff.activeLegs) = s1.readU64 (mData + MktOff.activeLegs) := hMktU64_Post1 MktOff.activeLegs (by decide)
  have hActM0 : sM.readU64 (mData + MktOff.activeLegs) = sFee.readU64 (mData + MktOff.activeLegs) := hMktU64_0M MktOff.activeLegs (by decide) (by decide)
  have hEqNoAct : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      sPost.readU64 (mData + o) = sM.readU64 (mData + o) := fun o ho hDA =>
    (hMktU64_Post1 o ho).trans (hDeb_S.2.2.1 o ho hDA)
  have hM0_Hdr : sM.readU32 (mData + 0) = sFee.readU32 (mData + 0) ∧
      readPubkey sM (mData + MktOff.dex) = readPubkey sFee (mData + MktOff.dex) :=
    ⟨readU32_eq_of_memEqRange (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
      (fun x hx => hMemM x fun hm2 => hm2.elim (fun hlt => by have := (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) fun hin => (mkt_hdr_disj_span hm (by decide) hin).1 hx),
     readPubkey_eq_of_memEqRange (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1
      (fun x hx => hMemM x fun hm2 => hm2.elim (fun hlt => by have := (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) fun hin => (mkt_hdr_disj_span hm (by decide) hin).2 hx)⟩
  have hF0_Hdr : sM.readU32 (fData + 0) = sFee.readU32 (fData + 0) ∧
      readPubkey sM (fData + PflOff.dex) = readPubkey sFee (fData + PflOff.dex) :=
    ⟨readU32_eq_of_memEqRange (hf.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (fun x hx => hNoF_M x (hf.inSpan_sub (by decide) hx)),
     readPubkey_eq_of_memEqRange (hf.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 (fun x hx => hNoF_M x (hf.inSpan_sub (by decide) hx))⟩
  have hDeb_Hdr : s1.readU32 (mData + 0) = sM.readU32 (mData + 0) ∧
      readPubkey s1 (mData + MktOff.dex) = readPubkey sM (mData + MktOff.dex) ∧
      s1.readU32 (fData + 0) = sM.readU32 (fData + 0) ∧
      readPubkey s1 (fData + PflOff.dex) = readPubkey sM (fData + PflOff.dex) := by
    have hNM : ∀ x, (inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.dex) 32 x) → ¬ LegRawFootprint mData fData slotIdx x := fun x hx hlr => by
      have hxm := hx.elim (hm.inSpan_sub (by decide)) (hm.inSpan_sub (by decide))
      rcases hlr with h | h
      · rcases hx with h1 | h2; exact (mkt_hdr_disj_span hm (by decide) h).1 h1; exact (mkt_hdr_disj_span hm (by decide) h).2 h2
      · exact not_inSpan_of_spansDisjoint hMF ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf) hxm
    have hNF : ∀ x, (inSpan (fData + 0) 4 x ∨ inSpan (fData + PflOff.dex) 32 x) → ¬ LegRawFootprint mData fData slotIdx x := fun x hx hlr => by
      have hxf := hx.elim (hf.inSpan_sub (by decide)) (hf.inSpan_sub (by decide))
      rcases hlr with h | h
      · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
      · have := pflMut_hdr_disj hf (syncLegFootprint_sub_pflMut hf hIdx h); exact hx.elim this.1 this.2
    exact ⟨readU32_eq_of_memEqRange (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
            (fun x hx => hDeb_S.1 x fun hm2 => hm2.elim (fun hlt => by have := (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNM x (Or.inl hx))),
          readPubkey_eq_of_memEqRange (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1
            (fun x hx => hDeb_S.1 x fun hm2 => hm2.elim (fun hlt => by have := (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNM x (Or.inr hx))),
          readU32_eq_of_memEqRange (hf.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
            (fun x hx => hDeb_S.1 x fun hm2 => hm2.elim (fun hlt => by have := (hf.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNF x (Or.inl hx))),
          readPubkey_eq_of_memEqRange (hf.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
            (fun x hx => hDeb_S.1 x fun hm2 => hm2.elim (fun hlt => by have := (hf.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNF x (Or.inr hx)))⟩
  have hFree_Hdr : sPost.readU32 (mData + 0) = s1.readU32 (mData + 0) ∧
      readPubkey sPost (mData + MktOff.dex) = readPubkey s1 (mData + MktOff.dex) ∧
      sPost.readU32 (fData + 0) = s1.readU32 (fData + 0) ∧
      readPubkey sPost (fData + PflOff.dex) = readPubkey s1 (fData + PflOff.dex) :=
    ⟨readU32_eq_of_memEqRange (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
      (fun x hx => hFree_Spec.1 x fun hin => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx hin) (hm.inSpan_sub (by decide) hx)),
     readPubkey_eq_of_memEqRange (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1
      (fun x hx => hFree_Spec.1 x fun hin => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx hin) (hm.inSpan_sub (by decide) hx)),
     readU32_eq_of_memEqRange (hf.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
      (fun x hx => hFree_Spec.1 x fun hin => (pflMut_hdr_disj hf (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hf hIdx hin)))))).1 hx),
     readPubkey_eq_of_memEqRange (hf.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
      (fun x hx => hFree_Spec.1 x fun hin => (pflMut_hdr_disj hf (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hf hIdx hin)))))).2 hx)⟩
  refine ⟨hMemOut,
    hFree_Hdr.1.trans (hDeb_Hdr.1.trans hM0_Hdr.1),
    hFree_Hdr.2.1.trans (hDeb_Hdr.2.1.trans hM0_Hdr.2),
    hFree_Hdr.2.2.1.trans (hDeb_Hdr.2.2.1.trans hF0_Hdr.1),
    hFree_Hdr.2.2.2.trans (hDeb_Hdr.2.2.2.trans hF0_Hdr.2),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hEq := hEqNoAct MktOff.rawBasisLong (by decide) (by decide)
    have hF6 := hFree_S.1 mktK SIDE_LONG; have hF0 := hF_EqM.1 mktK SIDE_LONG
    rcases hSide with rfl | rfl
    · have hDb := hDeb_S.2.2.2.1; simp only [beq_self_eq_true, ↓reduceIte] at hRL_M
      rw [hEq, hF6, ← hF0]; omega
    · have hDb : svmPflSum mktK SIDE_LONG fData s1 = svmPflSum mktK SIDE_LONG fData sM := by
        have h := hDeb_S.2.2.2.2.1
        rw [show (if SIDE_SHORT == SIDE_LONG then SIDE_SHORT else SIDE_LONG) = SIDE_LONG from by decide] at h; exact h
      have hF : (SIDE_SHORT == SIDE_LONG) = false := rfl
      simp only [hF, Bool.false_eq_true, ↓reduceIte] at hRL_M
      rw [hEq, hF6, ← hF0]; omega
  · have hEq := hEqNoAct MktOff.rawBasisShort (by decide) (by decide)
    have hF6 := hFree_S.1 mktK SIDE_SHORT; have hF0 := hF_EqM.1 mktK SIDE_SHORT
    rcases hSide with rfl | rfl
    · have hDb : svmPflSum mktK SIDE_SHORT fData s1 = svmPflSum mktK SIDE_SHORT fData sM := by
        have h := hDeb_S.2.2.2.2.1
        rw [show (if SIDE_LONG == SIDE_LONG then SIDE_SHORT else SIDE_LONG) = SIDE_SHORT from by decide] at h; exact h
      have hF : (SIDE_LONG == SIDE_SHORT) = false := rfl
      simp only [hF, Bool.false_eq_true, ↓reduceIte] at hRS_M
      rw [hEq, hF6, ← hF0]; omega
    · have hDb := hDeb_S.2.2.2.1; simp only [beq_self_eq_true, ↓reduceIte] at hRS_M
      rw [hEq, hF6, ← hF0]; omega
  · have hF6 := hFree_S.2.1 mktK; have hDb := hDeb_S.2.2.2.2.2.1; have hF0 := hF_EqM.2.1 mktK
    rw [hActPost, ← hActM0, hF6, ← hF0]; omega
  · rw [hEqNoAct MktOff.oiLong (by decide) (by decide), hEqNoAct MktOff.rawBasisLong (by decide) (by decide)]; exact hOiL_M
  · rw [hEqNoAct MktOff.oiShort (by decide) (by decide), hEqNoAct MktOff.rawBasisShort (by decide) (by decide)]; exact hOiS_M
  · intro m' hm'; have hO := hDeb_S.2.2.2.2.2.2.1 m' hm'
    exact ⟨fun sd => (hFree_S.1 m' sd).trans ((hO.1 sd).trans (hF_EqM.1 m' sd)),
           (hFree_S.2.1 m').trans ((hO.2).trans (hF_EqM.2.1 m'))⟩
  · exact fun m => hFree_S.2.2 m (hDeb_S.2.2.2.2.2.2.2 m)

private theorem op12_wrong_dex_tail_hdrs
    {dData mData fData lData freshCtx mktKeyPtr slotIdx curSlot mid rawClose : UInt64} {side : UInt8}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (isMode1 : Bool)
    (hl : isMode1 = true → PflPtrValid lData)
    (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hDL : isMode1 = true → spansDisjoint dData DexOff.size lData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hML : isMode1 = true → spansDisjoint mData MktOff.size lData PflOff.size)
    (hFL : isMode1 = true → spansDisjoint fData PflOff.size lData PflOff.size)
    {sFee sPost : SvmState} (hSp : StackRoom sFee 400)
    (hok : (if isMode1 then
        (do
          let liqSlot ← Program.findOrAllocLegSlot lData mktKeyPtr mid
          let liqLp := Program.legPtrAt lData liqSlot
          let liqSide ← loadU8 liqLp LegOff.side
          SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
          let _ ← Program.settleAndRefreshLeg dData mData lData liqSlot curSlot false
          Program.creditLegRaw mData lData liqSlot side rawClose curSlot
          Program.requirePortfolioIm lData freshCtx curSlot
          Program.debitLegRaw mData fData slotIdx rawClose curSlot
          Program.freeLegIfEmpty fData slotIdx)
      else
        (do
          if (← loadU8 mData MktOff.status) == STATUS_WINDDOWN then
            if side == SIDE_LONG then
              Program.closeSingleLegSide mData MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong rawClose true
            else
              Program.closeSingleLegSide mData MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort rawClose true
          else
            let oiL ← loadU64 mData MktOff.oiLong
            let oiS ← loadU64 mData MktOff.oiShort
            let rL  ← loadU64 mData MktOff.rawBasisLong
            let rS  ← loadU64 mData MktOff.rawBasisShort
            let minOi := if oiL < oiS then oiL else oiS
            let oiSide  := if side == SIDE_LONG then oiL else oiS
            let rawSide := if side == SIDE_LONG then rL  else rS
            let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
            let mut eff := if effProp < minOi then effProp else minOi
            let rL' ← checkedSub64 rL (if side == SIDE_LONG  then rawClose else 0)
            let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
            if eff < minOi then
              let remOi := minOi - eff
              if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
                eff := minOi
            let oiL' := oiL - eff
            let oiS' := oiS - eff
            SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
            storeU64 mData MktOff.oiLong oiL'
            storeU64 mData MktOff.oiShort oiS'
            storeU64 mData MktOff.rawBasisLong rL'
            storeU64 mData MktOff.rawBasisShort rS'
            storeU64 mData MktOff.adlLong  (← Program.deriveAdlU64 oiL' rL')
            storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
          Program.debitLegRaw mData fData slotIdx rawClose curSlot
          Program.freeLegIfEmpty fData slotIdx)) sFee = .ok () sPost) :
    memEqOutside sPost.mem sFee.mem (MemStackOr (fun x =>
      inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨
      inSpan fData PflOff.size x ∨ (isMode1 = true ∧ inSpan lData PflOff.size x))) ∧
    sPost.readU32 (mData + 0) = sFee.readU32 (mData + 0) ∧
    readPubkey sPost (mData + MktOff.dex) = readPubkey sFee (mData + MktOff.dex) ∧
    sPost.readU32 (fData + 0) = sFee.readU32 (fData + 0) ∧
    readPubkey sPost (fData + PflOff.dex) = readPubkey sFee (fData + PflOff.dex) ∧
    (isMode1 = true →
      sPost.readU32 (lData + 0) = sFee.readU32 (lData + 0) ∧
      readPubkey sPost (lData + PflOff.dex) = readPubkey sFee (lData + PflOff.dex)) := by
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hDebFree : ∀ sM : SvmState, StackRoom sM 72 →
      (do Program.debitLegRaw mData fData slotIdx rawClose curSlot; Program.freeLegIfEmpty fData slotIdx) sM = .ok () sPost →
      memEqOutside sPost.mem sM.mem (MemStackOr (fun x => inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x)) ∧
      sPost.readU32 (mData + 0) = sM.readU32 (mData + 0) ∧
      readPubkey sPost (mData + MktOff.dex) = readPubkey sM (mData + MktOff.dex) ∧
      sPost.readU32 (fData + 0) = sM.readU32 (fData + 0) ∧
      readPubkey sPost (fData + PflOff.dex) = readPubkey sM (fData + PflOff.dex) := fun sM hSpM hDF => by
    rw [bind_ok_iff] at hDF; rcases hDF with ⟨_, s1, hDeb, hFree⟩
    have hDeb_S := kernel_debitLegRaw_spec mData fData slotIdx rawClose curSlot sM s1 hm hf hIdx hMF (hSpM.mono (by decide)) hDeb
    have hFree_S := kernel_freeLegIfEmpty_spec fData slotIdx s1 sPost hf hIdx hFree
    have hOut : memEqOutside sPost.mem sM.mem (MemStackOr (fun x => inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x)) := fun x hx => by
      have hNotM : ¬ inSpan mData MktOff.size x := fun h => hx (Or.inr (Or.inl h))
      have hNotF : ¬ inSpan fData PflOff.size x := fun h => hx (Or.inr (Or.inr h))
      have h12 := hFree_S.1 x fun h => hNotF (legPtrAt_inSpan_pfl hf hIdx h)
      have h01 := hDeb_S.1 x fun hm2 => hm2.elim (fun h => hx (Or.inl h))
        fun hlr => hlr.elim (fun h => hNotM (hm.inSpan_sub (by decide) h)) (fun h => hNotF ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf))
      exact h12.trans h01
    have hNM : ∀ x, (inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.dex) 32 x) → ¬ LegRawFootprint mData fData slotIdx x := fun x hx hlr => by
      have hxm := hx.elim (hm.inSpan_sub (by decide)) (hm.inSpan_sub (by decide))
      rcases hlr with h | h
      · rcases hx with h1 | h2; exact (mkt_hdr_disj_span hm (by decide) h).1 h1; exact (mkt_hdr_disj_span hm (by decide) h).2 h2
      · exact not_inSpan_of_spansDisjoint hMF ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf) hxm
    have hNF : ∀ x, (inSpan (fData + 0) 4 x ∨ inSpan (fData + PflOff.dex) 32 x) → ¬ LegRawFootprint mData fData slotIdx x := fun x hx hlr => by
      have hxf := hx.elim (hf.inSpan_sub (by decide)) (hf.inSpan_sub (by decide))
      rcases hlr with h | h
      · exact not_inSpan_of_spansDisjoint hMF hxf (hm.inSpan_sub (by decide) h)
      · have := pflMut_hdr_disj hf (syncLegFootprint_sub_pflMut hf hIdx h); exact hx.elim this.1 this.2
    refine ⟨hOut,
      (readU32_eq_of_memEqRange (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
        (fun x hx => (hFree_S.1 x fun hin => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx hin) (hm.inSpan_sub (by decide) hx)).trans
          (hDeb_S.1 x fun hm2 => hm2.elim (fun hlt => by have := (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNM x (Or.inl hx))))),
      (readPubkey_eq_of_memEqRange (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1
        (fun x hx => (hFree_S.1 x fun hin => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx hin) (hm.inSpan_sub (by decide) hx)).trans
          (hDeb_S.1 x fun hm2 => hm2.elim (fun hlt => by have := (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNM x (Or.inr hx))))),
      (readU32_eq_of_memEqRange (hf.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
        (fun x hx => (hFree_S.1 x fun hin => (pflMut_hdr_disj hf (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hf hIdx hin)))))).1 hx).trans
          (hDeb_S.1 x fun hm2 => hm2.elim (fun hlt => by have := (hf.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNF x (Or.inl hx))))),
      (readPubkey_eq_of_memEqRange (hf.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
        (fun x hx => (hFree_S.1 x fun hin => (pflMut_hdr_disj hf (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hf hIdx hin)))))).2 hx).trans
          (hDeb_S.1 x fun hm2 => hm2.elim (fun hlt => by have := (hf.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNF x (Or.inr hx)))))⟩
  cases isMode1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hok := bind_loadU8_ok hok
    have hMkt : ∃ sM : SvmState, memEqOutside sM.mem sFee.mem (MemStackOr (inSpan mData MktOff.size)) ∧
        StackStep sFee sM 48 ∧ sM.readU32 (mData + 0) = sFee.readU32 (mData + 0) ∧
        readPubkey sM (mData + MktOff.dex) = readPubkey sFee (mData + MktOff.dex) ∧
        (do Program.debitLegRaw mData fData slotIdx rawClose curSlot; Program.freeLegIfEmpty fData slotIdx) sM = .ok () sPost := by
      rcases ite_sol_cases hok with hWd | hAct
      · rcases ite_sol_cases hWd with hL | hS
        · rw [bind_ok_iff] at hL; rcases hL with ⟨_, s1, hCls, hDF⟩
          have hC := closeSingleLegSide_winddown_spec hm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hSp.mono (by decide)) hCls
          have hOut : memEqOutside s1.mem sFee.mem (MemStackOr (inSpan mData MktOff.size)) := fun x hx =>
            hC.1 x fun hm2 => hm2.elim (fun h => hx (Or.inl h))
              fun hf => hf.elim (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h)))
                (fun h => h.elim (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h))) (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h))))
          refine ⟨s1, hOut, stackStep_mono hC.2.1 (by decide),
            readU32_eq_of_memEqRange (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
              (fun x hx => hC.1 x fun hm2 => hm2.elim (fun hlt => by have := (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega)
                fun h => h.elim (fun h1 => (mkt_hdr_disj_span hm (by decide) h1).1 hx) (fun h => h.elim (fun h2 => (mkt_hdr_disj_span hm (by decide) h2).1 hx) (fun h3 => (mkt_hdr_disj_span hm (by decide) h3).1 hx))),
            readPubkey_eq_of_memEqRange (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1
              (fun x hx => hC.1 x fun hm2 => hm2.elim (fun hlt => by have := (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega)
                fun h => h.elim (fun h1 => (mkt_hdr_disj_span hm (by decide) h1).2 hx) (fun h => h.elim (fun h2 => (mkt_hdr_disj_span hm (by decide) h2).2 hx) (fun h3 => (mkt_hdr_disj_span hm (by decide) h3).2 hx))),
            hDF⟩
        · rw [bind_ok_iff] at hS; rcases hS with ⟨_, s1, hCls, hDF⟩
          have hC := closeSingleLegSide_winddown_spec hm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hSp.mono (by decide)) hCls
          have hOut : memEqOutside s1.mem sFee.mem (MemStackOr (inSpan mData MktOff.size)) := fun x hx =>
            hC.1 x fun hm2 => hm2.elim (fun h => hx (Or.inl h))
              fun hf => hf.elim (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h)))
                (fun h => h.elim (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h))) (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h))))
          refine ⟨s1, hOut, stackStep_mono hC.2.1 (by decide),
            readU32_eq_of_memEqRange (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
              (fun x hx => hC.1 x fun hm2 => hm2.elim (fun hlt => by have := (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega)
                fun h => h.elim (fun h1 => (mkt_hdr_disj_span hm (by decide) h1).1 hx) (fun h => h.elim (fun h2 => (mkt_hdr_disj_span hm (by decide) h2).1 hx) (fun h3 => (mkt_hdr_disj_span hm (by decide) h3).1 hx))),
            readPubkey_eq_of_memEqRange (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1
              (fun x hx => hC.1 x fun hm2 => hm2.elim (fun hlt => by have := (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega)
                fun h => h.elim (fun h1 => (mkt_hdr_disj_span hm (by decide) h1).2 hx) (fun h => h.elim (fun h2 => (mkt_hdr_disj_span hm (by decide) h2).2 hx) (fun h3 => (mkt_hdr_disj_span hm (by decide) h3).2 hx))),
            hDF⟩
      · have hAct := bind_loadU64_ok hAct; have hAct := bind_loadU64_ok hAct
        have hAct := bind_loadU64_ok hAct; have hAct := bind_loadU64_ok hAct
        rw [bind_ok_iff] at hAct; rcases hAct with ⟨effProp, sp1, hProp, hAct⟩
        have ⟨hAccP, hStP⟩ := proportionalOiForRawU64_frame _ _ _ effProp sFee sp1 (hSp.mono (by decide)) hProp
        rcases bind_pureM_ok (PureM.checkedSub64 _ _) hAct with ⟨rL', _, hAct⟩
        rcases bind_pureM_ok (PureM.checkedSub64 _ _) hAct with ⟨rS', _, hAct⟩
        have hSp1 := hStP.room_after (need := 112) (hSp.mono (by decide))
        have hEffEx : ∃ (eff : UInt64) (sp2 : SvmState), AccMemUnchanged sp1 sp2 ∧ StackStep sp1 sp2 16 ∧
            (let oiL := sFee.readU64 (mData + MktOff.oiLong); let oiS := sFee.readU64 (mData + MktOff.oiShort)
             let oiL' := oiL - eff; let oiS' := oiS - eff
             (do SolanaM.require (decide (oiL' ≤ rL') && decide (oiS' ≤ rS')) PErr.invalidParams
                 storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
                 storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
                 storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
                 storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
                 Program.debitLegRaw mData fData slotIdx rawClose curSlot
                 Program.freeLegIfEmpty fData slotIdx) sp2 = .ok () sPost) := by
          rcases ite_sol_cases hAct with hLT | hNoLT
          · rw [bind_ok_iff] at hLT; rcases hLT with ⟨d1, sa, hD1, hLT⟩
            have ⟨_, hAccD1, hStD1⟩ := deriveAdlU64_spec _ _ d1 sp1 sa (hSp1.mono (by decide)) hD1
            rw [bind_ok_iff] at hLT; rcases hLT with ⟨d2, sb, hD2, hLT⟩
            have ⟨_, hAccD2, hStD2⟩ := deriveAdlU64_spec _ _ d2 sa sb ((hStD1.room_after (need := 104) hSp1).mono (by decide)) hD2
            rcases ite_sol_cases hLT with hSnap | hKeep
            · exact ⟨_, sb, hAccD1.trans hAccD2, hStD1.trans hStD2, hSnap⟩
            · exact ⟨_, sb, hAccD1.trans hAccD2, hStD1.trans hStD2, hKeep⟩
          · exact ⟨_, sp1, AccMemUnchanged.refl sp1, StackStep.refl sp1 16, hNoLT⟩
        rcases hEffEx with ⟨eff, sp2, hAccP2, hStP2, hStores⟩
        have hSp2 := hStP2.room_after (need := 96) hSp1
        have ⟨_, hStores⟩ := bind_require_ok hStores
        rw [bind_ok_iff] at hStores; rcases hStores with ⟨_, sW1, hW1, hStores⟩; rw [storeU64_ok_iff] at hW1; subst sW1
        rw [bind_ok_iff] at hStores; rcases hStores with ⟨_, sW2, hW2, hStores⟩; rw [storeU64_ok_iff] at hW2; subst sW2
        rw [bind_ok_iff] at hStores; rcases hStores with ⟨_, sW3, hW3, hStores⟩; rw [storeU64_ok_iff] at hW3; subst sW3
        rw [bind_ok_iff] at hStores; rcases hStores with ⟨_, sW4, hW4, hStores⟩; rw [storeU64_ok_iff] at hW4; subst sW4
        rw [bind_ok_iff] at hStores; rcases hStores with ⟨aL', sA1, hAd1, hStores⟩
        have ⟨_, hAccA1, hStA1⟩ := deriveAdlU64_spec _ _ aL' _ sA1
          (⟨by simp only [writeU64_stackSp]; have := hSp2.1; omega, by simp only [writeU64_stackSp]; have := hSp2.2; omega⟩) hAd1
        rw [bind_ok_iff] at hStores; rcases hStores with ⟨_, sW5, hW5, hStores⟩; rw [storeU64_ok_iff] at hW5; subst sW5
        rw [bind_ok_iff] at hStores; rcases hStores with ⟨aS', sA2, hAd2, hStores⟩
        have hSpA2 := hStA1.room_after (need := 8) ⟨by simp only [writeU64_stackSp]; have := hSp2.1; omega, by simp only [writeU64_stackSp]; have := hSp2.2; omega⟩
        have ⟨_, hAccA2, hStA2⟩ := deriveAdlU64_spec _ _ aS' _ sA2
          (⟨by simp only [writeU64_stackSp]; exact hSpA2.1, by simp only [writeU64_stackSp]; exact hSpA2.2⟩) hAd2
        rw [bind_ok_iff] at hStores; rcases hStores with ⟨_, sM, hW6, hDF⟩; rw [storeU64_ok_iff] at hW6; subst sM
        have hOut : memEqOutside (sA2.writeU64 (mData + MktOff.adlShort) aS').mem sFee.mem (MemStackOr (inSpan mData MktOff.size)) := fun x hx => by
          have hMSz : MktOff.size.toNat = 464 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
          have hNW : ∀ {o : UInt64}, 208 ≤ o.toNat → o.toNat + 8 ≤ 256 → (mData + o).toNat + 8 ≤ 2 ^ 64 ∧ ¬ inSpan (mData + o) 8 x := fun {o} h1 h2 =>
            ⟨(hm.off_noWrap (by omega) (by decide)).2.1, fun hin => hx (Or.inr (hm.inSpan_sub (by omega) hin))⟩
          rw [mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
              hAccA2 x (fun h => hx (Or.inl h)),
              mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
              hAccA1 x (fun h => hx (Or.inl h)),
              mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
              mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
              mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
              mem_writeU64_outside_span _ _ x _ (hNW (by decide) (by decide)).1 (hNW (by decide) (by decide)).2,
              hAccP2 x (fun h => hx (Or.inl h)), hAccP x (fun h => hx (Or.inl h))]
        have hNW : ∀ {o : UInt64}, 208 ≤ o.toNat → o.toNat + 8 ≤ 256 → ∀ x, (inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.dex) 32 x) → ¬ inSpan (mData + o) 8 x := fun {o} h1 h2 x hx hin => by
          have hMSz : MktOff.size.toNat = 464 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
          have hDisj := mkt_hdr_disj_span hm (Or.inl ⟨by omega, by omega⟩) hin; exact hx.elim hDisj.1 hDisj.2
        have hM0 : (sA2.writeU64 (mData + MktOff.adlShort) aS').readU32 (mData + 0) = sFee.readU32 (mData + 0) :=
          readU32_eq_of_memEqRange (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 fun x hx => by
            have hlt : ¬ x.toNat < STACK_MEM_HI.toNat := by have := (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega
            rw [mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (hNW (by decide) (by decide) x (Or.inl hx)),
                hAccA2 x hlt, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (hNW (by decide) (by decide) x (Or.inl hx)),
                hAccA1 x hlt, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (hNW (by decide) (by decide) x (Or.inl hx)),
                mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (hNW (by decide) (by decide) x (Or.inl hx)),
                mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (hNW (by decide) (by decide) x (Or.inl hx)),
                mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (hNW (by decide) (by decide) x (Or.inl hx)),
                hAccP2 x hlt, hAccP x hlt]
        have hMD : readPubkey (sA2.writeU64 (mData + MktOff.adlShort) aS') (mData + MktOff.dex) = readPubkey sFee (mData + MktOff.dex) :=
          readPubkey_eq_of_memEqRange (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1 fun x hx => by
            have hlt : ¬ x.toNat < STACK_MEM_HI.toNat := by have := (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega
            rw [mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (hNW (by decide) (by decide) x (Or.inr hx)),
                hAccA2 x hlt, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (hNW (by decide) (by decide) x (Or.inr hx)),
                hAccA1 x hlt, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (hNW (by decide) (by decide) x (Or.inr hx)),
                mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (hNW (by decide) (by decide) x (Or.inr hx)),
                mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (hNW (by decide) (by decide) x (Or.inr hx)),
                mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (by decide) (by decide)).2.1 (hNW (by decide) (by decide) x (Or.inr hx)),
                hAccP2 x hlt, hAccP x hlt]
        have hSt : StackStep sFee (sA2.writeU64 (mData + MktOff.adlShort) aS') 48 := by
          have ha1 := hStA1.1; have ha2 := hStA1.2; simp only [writeU64_stackSp] at ha1 ha2
          have hb1 := hStA2.1; have hb2 := hStA2.2; simp only [writeU64_stackSp] at hb1 hb2
          have hc1 := hStP.1; have hc2 := hStP.2; have hd1 := hStP2.1; have hd2 := hStP2.2
          dsimp only [StackStep]; simp only [writeU64_stackSp]; exact ⟨by omega, by omega⟩
        exact ⟨_, hOut, hSt, hM0, hMD, hDF⟩
    rcases hMkt with ⟨sM, hOutM, hStM, hM0, hMD, hDF⟩
    have hD := hDebFree sM (hStM.room_after (need := 72) (hSp.mono (by decide))) hDF
    refine ⟨fun x hx => (hD.1 x fun hm2 => hm2.elim (fun h => hx (Or.inl h)) (fun hm3 => hx (Or.inr (hm3.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h))))))).trans
        (hOutM x fun hm2 => hm2.elim (fun h => hx (Or.inl h)) (fun h => hx (Or.inr (Or.inr (Or.inl h))))),
      hD.2.1.trans hM0, hD.2.2.1.trans hMD,
      hD.2.2.2.1.trans (readU32_eq_of_memEqRange (hf.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
        (fun x hx => hOutM x fun hm2 => hm2.elim (fun hlt => by have := (hf.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (fun hin => not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) hx) hin))),
      hD.2.2.2.2.trans (readPubkey_eq_of_memEqRange (hf.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
        (fun x hx => hOutM x fun hm2 => hm2.elim (fun hlt => by have := (hf.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (fun hin => not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) hx) hin))),
      fun h => by cases h⟩
  · simp only [↓reduceIte] at hok ⊢
    have hl := hl rfl; have hDL := hDL rfl; have hML := hML rfl; have hFL := hFL rfl
    rw [bind_ok_iff] at hok; rcases hok with ⟨liqSlot, s1, hFA, hok⟩
    have hFA_S := findOrAllocLegSlot_spec lData _ mid liqSlot sFee s1 hl hFA
    have hLiqIdx := hFA_S.1
    have hok := bind_loadU8_ok hok; have ⟨_, hok⟩ := bind_require_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, hSetL, hok⟩
    have hSp1 : StackRoom s1 400 := by unfold StackRoom at hSp ⊢; rw [hFA_S.2.1]; exact hSp
    have hSetL_Sp := kernel_settleAndRefreshLeg_spec dData mData lData liqSlot curSlot _ false s1 s2 hd hm hl hLiqIdx hDM hDL hML (hSp1.mono (by decide)) hSetL
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hCrL, hok⟩
    have hSp2 := hSetL_Sp.2.1.room_after (need := 344) hSp1
    have hCrL_S := kernel_creditLegRaw_spec mData lData liqSlot _ rawClose curSlot s2 s3 hm hl hLiqIdx hML (hSp2.mono (by decide)) hCrL
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hIm, hDebRest⟩
    have hSp3 := hCrL_S.2.1.room_after (need := 304) hSp2
    have hIm_S := kernel_requirePortfolioIm_spec lData freshCtx curSlot s3 s4 hl (hSp3.mono (by decide)) hIm
    have hSp4 := hIm_S.2.1.room_after (need := 112) hSp3
    have hD := hDebFree s4 (hSp4.mono (by decide)) hDebRest
    have hOut04 : memEqOutside s4.mem sFee.mem (MemStackOr (fun x =>
        inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan lData PflOff.size x)) := fun x hx => by
      have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
      have hNotD : ¬ inSpan dData DexOff.size x := fun h => hx (Or.inr (Or.inl h))
      have hNotM : ¬ inSpan mData MktOff.size x := fun h => hx (Or.inr (Or.inr (Or.inl h)))
      have hNotL : ¬ inSpan lData PflOff.size x := fun h => hx (Or.inr (Or.inr (Or.inr h)))
      have h34 := hIm_S.1 x hNotSt
      have h23 := hCrL_S.1 x fun hm2 => hm2.elim hNotSt fun hlr => hlr.elim (fun h => hNotM (hm.inSpan_sub (by decide) h)) (fun h => hNotL ((syncLegFootprint_sub_pflMut hl hLiqIdx h).subset_pfl hl))
      have h12 := hSetL_Sp.1 x fun hm2 => hm2.elim hNotSt fun hsf => by
        rcases hsf with h | h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
        · exact hNotD (hd.inSpan_sub (by decide) h)
        · exact hNotM (hm.inSpan_sub (by decide) h)
        · exact hNotM (hm.inSpan_sub (by decide) h)
        · exact hNotM (hm.inSpan_sub (by decide) h)
        · exact hNotM (hm.inSpan_sub (by decide) h)
        · exact hNotD (hd.inSpan_sub (by decide) h)
        · exact hNotD (hd.inSpan_sub (by decide) h)
        · exact hNotM (hm.inSpan_sub (by decide) h)
        · exact hNotM (hm.inSpan_sub (by decide) h)
        · rcases h with h | h | h | h
          · exact hNotD (hd.inSpan_sub (by decide) h)
          · exact hNotM (hm.inSpan_sub (by decide) h)
          · exact hNotM (hm.inSpan_sub (by decide) h)
          · exact hNotM (hm.inSpan_sub (by decide) h)
        · exact hNotL ((syncLegFootprint_sub_pflMut hl hLiqIdx h).subset_pfl hl)
      have h01 := hFA_S.2.2 x fun hin => hNotL (legPtrAt_inSpan_pfl hl hLiqIdx hin)
      rw [h34, h23, h12, h01]
    have hSet_Hdr := settleRefresh_preserves_hdrs hd hm hl hDM hDL hML hLiqIdx hSetL_Sp.1
    have hLegRaw_M_L : s3.readU32 (mData + 0) = s2.readU32 (mData + 0) ∧
        readPubkey s3 (mData + MktOff.dex) = readPubkey s2 (mData + MktOff.dex) ∧
        s3.readU32 (lData + 0) = s2.readU32 (lData + 0) ∧
        readPubkey s3 (lData + PflOff.dex) = readPubkey s2 (lData + PflOff.dex) := by
      have hNM : ∀ x, (inSpan (mData + 0) 4 x ∨ inSpan (mData + MktOff.dex) 32 x) → ¬ LegRawFootprint mData lData liqSlot x := fun x hx hlr => by
        have hxm := hx.elim (hm.inSpan_sub (by decide)) (hm.inSpan_sub (by decide))
        rcases hlr with h | h
        · rcases hx with h1 | h2; exact (mkt_hdr_disj_span hm (by decide) h).1 h1; exact (mkt_hdr_disj_span hm (by decide) h).2 h2
        · exact not_inSpan_of_spansDisjoint hML ((syncLegFootprint_sub_pflMut hl hLiqIdx h).subset_pfl hl) hxm
      have hNL : ∀ x, (inSpan (lData + 0) 4 x ∨ inSpan (lData + PflOff.dex) 32 x) → ¬ LegRawFootprint mData lData liqSlot x := fun x hx hlr => by
        have hxl := hx.elim (hl.inSpan_sub (by decide)) (hl.inSpan_sub (by decide))
        rcases hlr with h | h
        · exact not_inSpan_of_spansDisjoint hML hxl (hm.inSpan_sub (by decide) h)
        · have := pflMut_hdr_disj hl (syncLegFootprint_sub_pflMut hl hLiqIdx h); exact hx.elim this.1 this.2
      exact ⟨readU32_eq_of_memEqRange (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (fun x hx => hCrL_S.1 x fun hm2 => hm2.elim (fun hlt => by have := (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNM x (Or.inl hx))),
             readPubkey_eq_of_memEqRange (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1 (fun x hx => hCrL_S.1 x fun hm2 => hm2.elim (fun hlt => by have := (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNM x (Or.inr hx))),
             readU32_eq_of_memEqRange (hl.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (fun x hx => hCrL_S.1 x fun hm2 => hm2.elim (fun hlt => by have := (hl.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNL x (Or.inl hx))),
             readPubkey_eq_of_memEqRange (hl.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 (fun x hx => hCrL_S.1 x fun hm2 => hm2.elim (fun hlt => by have := (hl.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNL x (Or.inr hx)))⟩
    have hPost4_L : sPost.readU32 (lData + 0) = s4.readU32 (lData + 0) ∧
        readPubkey sPost (lData + PflOff.dex) = readPubkey s4 (lData + PflOff.dex) :=
      ⟨readU32_eq_of_memEqRange (hl.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
        (fun x hx => hD.1 x fun hm2 => hm2.elim (fun hlt => by have := (hl.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega)
          (fun hin => hin.elim (fun h => not_inSpan_of_spansDisjoint hML (hl.inSpan_sub (by decide) hx) h) (fun h => not_inSpan_of_spansDisjoint hFL (hl.inSpan_sub (by decide) hx) h))),
       readPubkey_eq_of_memEqRange (hl.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
        (fun x hx => hD.1 x fun hm2 => hm2.elim (fun hlt => by have := (hl.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega)
          (fun hin => hin.elim (fun h => not_inSpan_of_spansDisjoint hML (hl.inSpan_sub (by decide) hx) h) (fun h => not_inSpan_of_spansDisjoint hFL (hl.inSpan_sub (by decide) hx) h)))⟩
    have h04_F : s4.readU32 (fData + 0) = sFee.readU32 (fData + 0) ∧
        readPubkey s4 (fData + PflOff.dex) = readPubkey sFee (fData + PflOff.dex) :=
      ⟨readU32_eq_of_memEqRange (hf.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
        (fun x hx => hOut04 x fun hm2 => hm2.elim (fun hlt => by have := (hf.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega)
          (fun hin => hin.elim (fun h => not_inSpan_of_spansDisjoint hDF (hf.inSpan_sub (by decide) hx) h)
            (fun h => h.elim (fun h => not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) hx) h) (fun h => not_inSpan_of_spansDisjoint hFL.symm (hf.inSpan_sub (by decide) hx) h)))),
       readPubkey_eq_of_memEqRange (hf.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
        (fun x hx => hOut04 x fun hm2 => hm2.elim (fun hlt => by have := (hf.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega)
          (fun hin => hin.elim (fun h => not_inSpan_of_spansDisjoint hDF (hf.inSpan_sub (by decide) hx) h)
            (fun h => h.elim (fun h => not_inSpan_of_spansDisjoint hMF (hf.inSpan_sub (by decide) hx) h) (fun h => not_inSpan_of_spansDisjoint hFL.symm (hf.inSpan_sub (by decide) hx) h))))⟩
    have h01_ML : s1.readU32 (mData + 0) = sFee.readU32 (mData + 0) ∧
        readPubkey s1 (mData + MktOff.dex) = readPubkey sFee (mData + MktOff.dex) ∧
        s1.readU32 (lData + 0) = sFee.readU32 (lData + 0) ∧
        readPubkey s1 (lData + PflOff.dex) = readPubkey sFee (lData + PflOff.dex) :=
      ⟨readU32_eq_of_memEqRange (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (fun x hx => hFA_S.2.2 x fun hin => not_inSpan_of_spansDisjoint hML (legPtrAt_inSpan_pfl hl hLiqIdx hin) (hm.inSpan_sub (by decide) hx)),
       readPubkey_eq_of_memEqRange (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1 (fun x hx => hFA_S.2.2 x fun hin => not_inSpan_of_spansDisjoint hML (legPtrAt_inSpan_pfl hl hLiqIdx hin) (hm.inSpan_sub (by decide) hx)),
       readU32_eq_of_memEqRange (hl.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (fun x hx => hFA_S.2.2 x fun hin => (pflMut_hdr_disj hl (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hl hLiqIdx hin)))))).1 hx),
       readPubkey_eq_of_memEqRange (hl.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 (fun x hx => hFA_S.2.2 x fun hin => (pflMut_hdr_disj hl (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hl hLiqIdx hin)))))).2 hx)⟩
    have h34_ML : s4.readU32 (mData + 0) = s3.readU32 (mData + 0) ∧
        readPubkey s4 (mData + MktOff.dex) = readPubkey s3 (mData + MktOff.dex) ∧
        s4.readU32 (lData + 0) = s3.readU32 (lData + 0) ∧
        readPubkey s4 (lData + PflOff.dex) = readPubkey s3 (lData + PflOff.dex) :=
      ⟨readU32_eq_of_memEqRange (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (fun x hx => hIm_S.1 x fun hlt => by have := (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega),
       readPubkey_eq_of_memEqRange (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1 (fun x hx => hIm_S.1 x fun hlt => by have := (hm.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega),
       readU32_eq_of_memEqRange (hl.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 (fun x hx => hIm_S.1 x fun hlt => by have := (hl.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega),
       readPubkey_eq_of_memEqRange (hl.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1 (fun x hx => hIm_S.1 x fun hlt => by have := (hl.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega)⟩
    refine ⟨fun x hx => by
        have h1 := hD.1 x fun hm2 => by
          rcases hm2 with h | h | h
          · exact hx (Or.inl h)
          · exact hx (Or.inr (Or.inr (Or.inl h)))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
        have h2 := hOut04 x fun hm2 => by
          rcases hm2 with h | h | h | h
          · exact hx (Or.inl h)
          · exact hx (Or.inr (Or.inl h))
          · exact hx (Or.inr (Or.inr (Or.inl h)))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr ⟨by trivial, h⟩))))
        exact h1.trans h2,
      hD.2.1.trans (h34_ML.1.trans (hLegRaw_M_L.1.trans (hSet_Hdr.1.trans h01_ML.1))),
      hD.2.2.1.trans (h34_ML.2.1.trans (hLegRaw_M_L.2.1.trans (hSet_Hdr.2.1.trans h01_ML.2.1))),
      hD.2.2.2.1.trans h04_F.1,
      hD.2.2.2.2.trans h04_F.2,
      fun _ => ⟨hPost4_L.1.trans (h34_ML.2.2.1.trans (hLegRaw_M_L.2.2.1.trans (hSet_Hdr.2.2.1.trans h01_ML.2.2.1))),
                hPost4_L.2.trans (h34_ML.2.2.2.trans (hLegRaw_M_L.2.2.2.trans (hSet_Hdr.2.2.2.trans h01_ML.2.2.2)))⟩⟩

private theorem op12_mode1_commit_case
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {pflKeys : List Pubkey}
    (hAll : ChainAllMktsSideRawSumInv df c pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    {h0 : 0 < metas.length} {h1 : 1 < metas.length} {h2 : 2 < metas.length}
    {h3 : 3 < metas.length} {h5 : 5 < metas.length} {h7m : 7 < metas.length}
    {hasFee : Bool}
    {dData mData fData lData slotV slotTok mktKeyPtr freshCtx : Ptr}
    {slotIdx curSlot rawClose mid rawB : UInt64} {side : UInt8}
    {sPre sFee sPost : SvmState}
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hnd7 : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; exact h7m)).isDup = false)
    (hWrt0 : metaIsWritable metas (metas[0]'h0).key = true)
    (hWrt1 : metaIsWritable metas (metas[1]'h1).key = true)
    (hWrt2 : metaIsWritable metas (metas[2]'h2).key = true)
    (hWrt7 : metaIsWritable metas (metas[7]'h7m).key = true)
    {d mOp pOp lOp : ChainAcct}
    (hDGet : c.accts (metas[0]'h0).key = some d) (hLiveD : isLiveDexAcct df.percProgId d)
    (hMGet : c.accts (metas[1]'h1).key = some mOp) (hLiveMOp : isLiveMktAcct df.percProgId mOp)
    (hDexMOp : acctMktDex mOp = (metas[0]'h0).key) (hMSz : mOp.data.size = MktOff.size.toNat)
    (hPGet : c.accts (metas[2]'h2).key = some pOp) (hLiveP : isLivePflAcct df.percProgId pOp)
    (hDexP : acctPflDex pOp = (metas[0]'h0).key)
    (hLGet : c.accts (metas[7]'h7m).key = some lOp) (hLiveL : isLivePflAcct df.percProgId lOp)
    (hDexL : acctPflDex lOp = (metas[0]'h0).key)
    (hmData : mData = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
    (hDData : dData = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
    (hFData : fData = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
    (hLData : lData = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))
    (hTokEq : slotTok = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
    (hVEq : slotV = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
    (hIdx : slotIdx.toNat < 8)
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfP : PflPtrValid fData) (hlV : PflPtrValid lData)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDP : spansDisjoint dData DexOff.size fData PflOff.size)
    (hDisjDL : spansDisjoint dData DexOff.size lData PflOff.size)
    (hDisjMP : spansDisjoint mData MktOff.size fData PflOff.size)
    (hDisjML : spansDisjoint mData MktOff.size lData PflOff.size)
    (hDisjPL : spansDisjoint fData PflOff.size lData PflOff.size)
    (hK1NW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hDisjK1_L : spansDisjoint lData PflOff.size mktKeyPtr 32)
    (hLDataEq : ∀ x, lData.toNat ≤ x.toNat → sFee.mem x = sPre.mem x)
    (hSideRaw : side ≠ 0 ∧ 0 < rawB.toNat)
    (hRawClosePos : 0 < rawClose.toNat)
    (hSpFee : StackRoom sFee 500)
    (hFee_MKey : readPubkey sFee mktKeyPtr = (metas[1]'h1).key)
    (hFee_SlotAct : sFee.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hFee_SlotMkt : readPubkey sFee (Program.legPtrAt fData slotIdx + LegOff.market) = (metas[1]'h1).key)
    (hFee_SlotSide : sFee.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = side)
    (hFee_SlotRaw : sFee.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = rawB)
    (hFee_SubLe : rawClose.toNat ≤ (sFee.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat)
    (hFee_F_Sum : (∀ m sd, svmPflSum m sd fData sFee = svmPflSum m sd fData sPre) ∧
      (∀ m, svmPflCount m fData sFee = svmPflCount m fData sPre) ∧
      ((∀ m, SvmPflMktCoherent m fData sPre) → ∀ m, SvmPflMktCoherent m fData sFee))
    (hFee_Mkt012 : (sFee.readU64 (mData + MktOff.rawBasisLong) = sPre.readU64 (mData + MktOff.rawBasisLong)) ∧
      (sFee.readU64 (mData + MktOff.rawBasisShort) = sPre.readU64 (mData + MktOff.rawBasisShort)) ∧
      (sFee.readU64 (mData + MktOff.oiLong) = sPre.readU64 (mData + MktOff.oiLong)) ∧
      (sFee.readU64 (mData + MktOff.oiShort) = sPre.readU64 (mData + MktOff.oiShort)) ∧
      (sFee.readU64 (mData + MktOff.activeLegs) = sPre.readU64 (mData + MktOff.activeLegs)) ∧
      (sFee.readU32 (mData + 0) = sPre.readU32 (mData + 0)) ∧
      (readPubkey sFee (mData + MktOff.dex) = readPubkey sPre (mData + MktOff.dex)) ∧
      (sFee.readU32 (fData + 0) = sPre.readU32 (fData + 0)) ∧
      (readPubkey sFee (fData + PflOff.dex) = readPubkey sPre (fData + PflOff.dex)))
    (hFeePreOut : memEqOutside sFee.mem sPre.mem
      (MemStackOr (Op12WriteFootprint dData mData fData 0 slotV slotTok false hasFee)))
    (hSplOwnersPre : hasFee = true →
      readPubkey sPre (AccountView.ownerPtr slotV) = splTokenProgId ∧
      readPubkey sPre (AccountView.ownerPtr slotTok) = splTokenProgId)
    (hFeeInfoPre : hasFee = true →
      sPre.readU64 (slotV + ABI.accDataLenOffset) = 165 ∧ sPre.readU64 (slotTok + ABI.accDataLenOffset) = 165)
    (hsPreMem : sPre = serializeTx c metas signers ix df.percProgId)
    (hTail : (do
      let liqSlot ← Program.findOrAllocLegSlot lData mktKeyPtr mid
      let liqLp := Program.legPtrAt lData liqSlot
      let liqSide ← loadU8 liqLp LegOff.side
      SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData lData liqSlot curSlot false
      Program.creditLegRaw mData lData liqSlot side rawClose curSlot
      Program.requirePortfolioIm lData freshCtx curSlot
      Program.debitLegRaw mData fData slotIdx rawClose curSlot
      Program.freeLegIfEmpty fData slotIdx) sFee = .ok () sPost) :
    let c' := commitTx c metas signers sPost
    ChainAllMktsSideRawSumInv df c' pflKeys ∧ ChainAllPflLegCoherent df c' := by
  subst hmData hDData hFData hLData hTokEq hVEq hsPreMem
  by_cases hDex : (metas[0]'h0).key = df.dexKey
  · have hDexMOp' : acctMktDex mOp = df.dexKey := hDexMOp.trans hDex
    have hDexP' : acctPflDex pOp = df.dexKey := hDexP.trans hDex
    have hDexL' : acctPflDex lOp = df.dexKey := hDexL.trans hDex
    have hCohP_pre := (txSlot_pfl_sum_count_coh_pre hB h2 hnd2 hPGet hLiveP hDexP' (fun _ _ => rfl)).2.2 hAllCoh
    have hCohL_pre := (txSlot_pfl_sum_count_coh_pre hB h7m hnd7 hLGet hLiveL hDexL' (fun _ _ => rfl)).2.2 hAllCoh
    have hCohL_fee : ∀ m, SvmPflMktCoherent m (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))
          (serializeTx c metas signers ix df.percProgId) →
        SvmPflMktCoherent m (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) sFee :=
      (svmPfl_eq_of_mem_eq hlV fun x hx => hLDataEq x hx.1).2.2
    have hSideOk : side = SIDE_LONG ∨ side = SIDE_SHORT := by
      have hC := hFee_F_Sum.2.2 hCohP_pre (metas[1]'h1).key slotIdx.toNat hIdx (by rw [UInt64.ofNat_toNat]; exact hFee_SlotAct) (by rw [UInt64.ofNat_toNat]; exact hFee_SlotMkt)
      rw [UInt64.ofNat_toNat, hFee_SlotSide, hFee_SlotRaw] at hC
      rcases hC with ⟨hFl, _⟩ | ⟨hSs, _⟩
      · exact absurd hFl hSideRaw.1
      · exact hSs
    obtain ⟨_, _, m0, hM0, _, _, _, _, _, hOiLPre, hOiSPre⟩ := hAll.2.2 (metas[1]'h1).key mOp hMGet hLiveMOp hDexMOp'
    rw [hMGet] at hM0; cases hM0
    have hPreOiFee : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.oiLong)).toNat ≤
          (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.rawBasisLong)).toNat ∧
        (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.oiShort)).toNat ≤
          (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.rawBasisShort)).toNat := by
      rw [hFee_Mkt012.2.2.1, hFee_Mkt012.1, hFee_Mkt012.2.2.2.1, hFee_Mkt012.2.1,
          serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.oiLong (by rw [hMSz]; decide),
          serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.rawBasisLong (by rw [hMSz]; decide),
          serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.oiShort (by rw [hMSz]; decide),
          serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.rawBasisShort (by rw [hMSz]; decide)]
      exact ⟨hOiLPre, hOiSPre⟩
    have hD1 := op12_mode1_delta hdV hmV hfP hlV hIdx hDisjDM hDisjDP hDisjDL hDisjMP hDisjML hDisjPL hK1NW hDisjK1_L
      hSideOk hRawClosePos (hSpFee.mono (by decide)) hFee_MKey hFee_SlotAct hFee_SlotMkt hFee_SlotSide hFee_SubLe
      hPreOiFee (hFee_F_Sum.2.2 hCohP_pre) (fun m => hCohL_fee m (hCohL_pre m)) hTail
    have hL_FeeEq := svmPfl_eq_of_mem_eq hlV fun x hx => hLDataEq x hx.1
    have hL_HdrFee : sFee.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + 0) =
          (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + 0) ∧
        readPubkey sFee (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + PflOff.dex) =
          readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + PflOff.dex) :=
      ⟨readU32_eq_of_memEqRange (hlV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
        fun x hx => hLDataEq x (hlV.inSpan_sub (by decide) hx).1,
       readPubkey_eq_of_memEqRange (hlV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
        fun x hx => hLDataEq x (hlV.inSpan_sub (by decide) hx).1⟩
    refine op12_commitTx_preserves hB hAll hAllCoh h0 h1 h2 h3 h5 true hasFee (fun _ => h7m)
      (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
      (fun _ => ⟨by decide, by decide, by decide, by decide, by decide⟩)
      hnd0 hnd1 hnd2 hnd3 hnd5 (fun _ => hnd7) hWrt0 hWrt1 hWrt2 (fun _ => hWrt7)
      hDGet hLiveD hMGet hLiveMOp hDexMOp hPGet hLiveP hDexP hSplOwnersPre
      (fun x hx => by
        have h1 := hD1.1 x fun hm2 => by
          rcases hm2 with h | h | h | h | h
          · exact hx (Or.inl h)
          · exact hx (Or.inr (Or.inl h))
          · exact hx (Or.inr (Or.inr (Or.inl h)))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))
        have h2 := hFeePreOut x fun hm2 => by
          rcases hm2 with h | h | h | h | ⟨hL, _⟩ | ⟨hF, hS⟩
          · exact hx (Or.inl h)
          · exact hx (Or.inr (Or.inl h))
          · exact hx (Or.inr (Or.inr (Or.inl h)))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · cases hL
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, hS⟩)))))
        exact h1.trans h2)
      ⟨hD1.2.1.trans hFee_Mkt012.2.2.2.2.2.1, hD1.2.2.1.trans hFee_Mkt012.2.2.2.2.2.2.1⟩
      ⟨hD1.2.2.2.1.trans hFee_Mkt012.2.2.2.2.2.2.2.1, hD1.2.2.2.2.1.trans hFee_Mkt012.2.2.2.2.2.2.2.2⟩
      (fun _ => ⟨lOp, hLGet, hLiveL, hDexL, hD1.2.2.2.2.2.2.1.trans hL_HdrFee.2, hD1.2.2.2.2.2.1.trans hL_HdrFee.1⟩)
      hFeeInfoPre (fun _ => by
        simp only [↓reduceDIte]
        have hSL := hD1.2.2.2.2.2.2.2.1; have hSS := hD1.2.2.2.2.2.2.2.2.1; have hSC := hD1.2.2.2.2.2.2.2.2.2.1
        rw [hFee_Mkt012.1, hFee_F_Sum.1 _ SIDE_LONG, hL_FeeEq.1 _ SIDE_LONG] at hSL
        rw [hFee_Mkt012.2.1, hFee_F_Sum.1 _ SIDE_SHORT, hL_FeeEq.1 _ SIDE_SHORT] at hSS
        rw [hFee_Mkt012.2.2.2.2.1, hFee_F_Sum.2.1 _, hL_FeeEq.2.1 _] at hSC
        refine ⟨hSL, hSS, hSC, hD1.2.2.2.2.2.2.2.2.2.2.1, hD1.2.2.2.2.2.2.2.2.2.2.2.1, fun m' hm' => ?_,
          fun _ => hD1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          fun _ => hD1.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        have hO := hD1.2.2.2.2.2.2.2.2.2.2.2.2.1 m' hm'
        exact ⟨fun sd => ⟨(hO.1 sd).1.trans (hFee_F_Sum.1 m' sd), (hO.1 sd).2.trans (hL_FeeEq.1 m' sd)⟩,
          hO.2.1.trans (hFee_F_Sum.2.1 m'), hO.2.2.trans (hL_FeeEq.2.1 m')⟩)
  · have hW := op12_wrong_dex_tail_hdrs hdV hmV hfP true (fun _ => hlV) hIdx hDisjDM hDisjDP (fun _ => hDisjDL) hDisjMP (fun _ => hDisjML) (fun _ => hDisjPL) (hSpFee.mono (by decide)) hTail
    have hL_HdrFee : sFee.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + 0) =
          (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + 0) ∧
        readPubkey sFee (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + PflOff.dex) =
          readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + PflOff.dex) :=
      ⟨readU32_eq_of_memEqRange (hlV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
        fun x hx => hLDataEq x (hlV.inSpan_sub (by decide) hx).1,
       readPubkey_eq_of_memEqRange (hlV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
        fun x hx => hLDataEq x (hlV.inSpan_sub (by decide) hx).1⟩
    refine op12_commitTx_preserves hB hAll hAllCoh h0 h1 h2 h3 h5 true hasFee (fun _ => h7m)
      (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
      (fun _ => ⟨by decide, by decide, by decide, by decide, by decide⟩)
      hnd0 hnd1 hnd2 hnd3 hnd5 (fun _ => hnd7) hWrt0 hWrt1 hWrt2 (fun _ => hWrt7)
      hDGet hLiveD hMGet hLiveMOp hDexMOp hPGet hLiveP hDexP hSplOwnersPre
      (fun x hx => by
        have h1 := hW.1 x fun hm2 => by
          rcases hm2 with h | h | h | h | ⟨_, h⟩
          · exact hx (Or.inl h)
          · exact hx (Or.inr (Or.inl h))
          · exact hx (Or.inr (Or.inr (Or.inl h)))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))
        have h2 := hFeePreOut x fun hm2 => by
          rcases hm2 with h | h | h | h | ⟨hL, _⟩ | ⟨hF, hS⟩
          · exact hx (Or.inl h)
          · exact hx (Or.inr (Or.inl h))
          · exact hx (Or.inr (Or.inr (Or.inl h)))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · cases hL
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, hS⟩)))))
        exact h1.trans h2)
      ⟨hW.2.1.trans hFee_Mkt012.2.2.2.2.2.1, hW.2.2.1.trans hFee_Mkt012.2.2.2.2.2.2.1⟩
      ⟨hW.2.2.2.1.trans hFee_Mkt012.2.2.2.2.2.2.2.1, hW.2.2.2.2.1.trans hFee_Mkt012.2.2.2.2.2.2.2.2⟩
      (fun _ => ⟨lOp, hLGet, hLiveL, hDexL, (hW.2.2.2.2.2 rfl).2.trans hL_HdrFee.2, (hW.2.2.2.2.2 rfl).1.trans hL_HdrFee.1⟩)
      hFeeInfoPre (fun hd => absurd hd hDex)

private theorem op12_mode0_commit_case
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {pflKeys : List Pubkey}
    (hAll : ChainAllMktsSideRawSumInv df c pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    {h0 : 0 < metas.length} {h1 : 1 < metas.length} {h2 : 2 < metas.length}
    {h3 : 3 < metas.length} {h5 : 5 < metas.length}
    {hasFee : Bool}
    {dData mData fData slotV slotTok : Ptr}
    {slotIdx curSlot rawClose rawB : UInt64} {side : UInt8}
    {sPre sFee sPost : SvmState}
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hWrt0 : metaIsWritable metas (metas[0]'h0).key = true)
    (hWrt1 : metaIsWritable metas (metas[1]'h1).key = true)
    (hWrt2 : metaIsWritable metas (metas[2]'h2).key = true)
    {d mOp pOp : ChainAcct}
    (hDGet : c.accts (metas[0]'h0).key = some d) (hLiveD : isLiveDexAcct df.percProgId d)
    (hMGet : c.accts (metas[1]'h1).key = some mOp) (hLiveMOp : isLiveMktAcct df.percProgId mOp)
    (hDexMOp : acctMktDex mOp = (metas[0]'h0).key) (hMSz : mOp.data.size = MktOff.size.toNat)
    (hPGet : c.accts (metas[2]'h2).key = some pOp) (hLiveP : isLivePflAcct df.percProgId pOp)
    (hDexP : acctPflDex pOp = (metas[0]'h0).key)
    (hmData : mData = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
    (hDData : dData = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
    (hFData : fData = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
    (hTokEq : slotTok = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
    (hVEq : slotV = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
    (hIdx : slotIdx.toNat < 8)
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfP : PflPtrValid fData)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDP : spansDisjoint dData DexOff.size fData PflOff.size)
    (hDisjMP : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSideRaw : side ≠ 0 ∧ 0 < rawB.toNat)
    (hRawClosePos : 0 < rawClose.toNat)
    (hSpFee : StackRoom sFee 500)
    (hFee_SlotAct : sFee.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hFee_SlotMkt : readPubkey sFee (Program.legPtrAt fData slotIdx + LegOff.market) = (metas[1]'h1).key)
    (hFee_SlotSide : sFee.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = side)
    (hFee_SlotRaw : sFee.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = rawB)
    (hFee_SubLe : rawClose.toNat ≤ (sFee.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat)
    (hFee_F_Sum : (∀ m sd, svmPflSum m sd fData sFee = svmPflSum m sd fData sPre) ∧
      (∀ m, svmPflCount m fData sFee = svmPflCount m fData sPre) ∧
      ((∀ m, SvmPflMktCoherent m fData sPre) → ∀ m, SvmPflMktCoherent m fData sFee))
    (hFee_Mkt012 : (sFee.readU64 (mData + MktOff.rawBasisLong) = sPre.readU64 (mData + MktOff.rawBasisLong)) ∧
      (sFee.readU64 (mData + MktOff.rawBasisShort) = sPre.readU64 (mData + MktOff.rawBasisShort)) ∧
      (sFee.readU64 (mData + MktOff.oiLong) = sPre.readU64 (mData + MktOff.oiLong)) ∧
      (sFee.readU64 (mData + MktOff.oiShort) = sPre.readU64 (mData + MktOff.oiShort)) ∧
      (sFee.readU64 (mData + MktOff.activeLegs) = sPre.readU64 (mData + MktOff.activeLegs)) ∧
      (sFee.readU32 (mData + 0) = sPre.readU32 (mData + 0)) ∧
      (readPubkey sFee (mData + MktOff.dex) = readPubkey sPre (mData + MktOff.dex)) ∧
      (sFee.readU32 (fData + 0) = sPre.readU32 (fData + 0)) ∧
      (readPubkey sFee (fData + PflOff.dex) = readPubkey sPre (fData + PflOff.dex)))
    (hFeePreOut : memEqOutside sFee.mem sPre.mem
      (MemStackOr (Op12WriteFootprint dData mData fData 0 slotV slotTok false hasFee)))
    (hSplOwnersPre : hasFee = true →
      readPubkey sPre (AccountView.ownerPtr slotV) = splTokenProgId ∧
      readPubkey sPre (AccountView.ownerPtr slotTok) = splTokenProgId)
    (hFeeInfoPre : hasFee = true →
      sPre.readU64 (slotV + ABI.accDataLenOffset) = 165 ∧ sPre.readU64 (slotTok + ABI.accDataLenOffset) = 165)
    (hsPreMem : sPre = serializeTx c metas signers ix df.percProgId)
    (hTail : (do
      let mktSt ← loadU8 mData MktOff.status
      if mktSt == STATUS_WINDDOWN then
        if side == SIDE_LONG then
          Program.closeSingleLegSide mData MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong rawClose true
        else
          Program.closeSingleLegSide mData MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort rawClose true
      else
        let oiL ← loadU64 mData MktOff.oiLong
        let oiS ← loadU64 mData MktOff.oiShort
        let rL  ← loadU64 mData MktOff.rawBasisLong
        let rS  ← loadU64 mData MktOff.rawBasisShort
        let minOi := if oiL < oiS then oiL else oiS
        let oiSide  := if side == SIDE_LONG then oiL else oiS
        let rawSide := if side == SIDE_LONG then rL  else rS
        let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
        let mut eff := if effProp < minOi then effProp else minOi
        let rL' ← checkedSub64 rL (if side == SIDE_LONG  then rawClose else 0)
        let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
        if eff < minOi then
          let remOi := minOi - eff
          if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
            eff := minOi
        let oiL' := oiL - eff
        let oiS' := oiS - eff
        SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
        storeU64 mData MktOff.oiLong oiL'
        storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rL'
        storeU64 mData MktOff.rawBasisShort rS'
        storeU64 mData MktOff.adlLong  (← Program.deriveAdlU64 oiL' rL')
        storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      Program.debitLegRaw mData fData slotIdx rawClose curSlot
      Program.freeLegIfEmpty fData slotIdx) sFee = .ok () sPost) :
    let c' := commitTx c metas signers sPost
    ChainAllMktsSideRawSumInv df c' pflKeys ∧ ChainAllPflLegCoherent df c' := by
  subst hmData hDData hFData hTokEq hVEq hsPreMem
  by_cases hDex : (metas[0]'h0).key = df.dexKey
  · have hDexMOp' : acctMktDex mOp = df.dexKey := hDexMOp.trans hDex
    have hDexP' : acctPflDex pOp = df.dexKey := hDexP.trans hDex
    have hCohP_pre := (txSlot_pfl_sum_count_coh_pre hB h2 hnd2 hPGet hLiveP hDexP' (fun _ _ => rfl)).2.2 hAllCoh
    have hSideOk : side = SIDE_LONG ∨ side = SIDE_SHORT := by
      have hC := hFee_F_Sum.2.2 hCohP_pre (metas[1]'h1).key slotIdx.toNat hIdx (by rw [UInt64.ofNat_toNat]; exact hFee_SlotAct) (by rw [UInt64.ofNat_toNat]; exact hFee_SlotMkt)
      rw [UInt64.ofNat_toNat, hFee_SlotSide, hFee_SlotRaw] at hC
      rcases hC with ⟨hFl, _⟩ | ⟨hSs, _⟩
      · exact absurd hFl hSideRaw.1
      · exact hSs
    obtain ⟨_, _, m0, hM0, _, _, _, _, _, hOiLPre, hOiSPre⟩ := hAll.2.2 (metas[1]'h1).key mOp hMGet hLiveMOp hDexMOp'
    rw [hMGet] at hM0; cases hM0
    have hPreOiFee : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.oiLong)).toNat ≤
          (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.rawBasisLong)).toNat ∧
        (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.oiShort)).toNat ≤
          (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.rawBasisShort)).toNat := by
      rw [hFee_Mkt012.2.2.1, hFee_Mkt012.1, hFee_Mkt012.2.2.2.1, hFee_Mkt012.2.1,
          serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.oiLong (by rw [hMSz]; decide),
          serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.rawBasisLong (by rw [hMSz]; decide),
          serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.oiShort (by rw [hMSz]; decide),
          serializeTx_slot_readU64_at c metas signers ix df.percProgId hB h1 hnd1 hMGet MktOff.rawBasisShort (by rw [hMSz]; decide)]
      exact ⟨hOiLPre, hOiSPre⟩
    have hD0 := op12_mode0_delta hmV hfP hIdx hDisjMP hSideOk hRawClosePos (hSpFee.mono (by decide))
      hFee_SlotAct hFee_SlotMkt hFee_SlotSide hFee_SubLe hPreOiFee (hFee_F_Sum.2.2 hCohP_pre) hTail
    refine op12_commitTx_preserves (jL := 0) hB hAll hAllCoh h0 h1 h2 h3 h5 false hasFee (fun h => by cases h)
      (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
      (fun h => by cases h) hnd0 hnd1 hnd2 hnd3 hnd5 (fun h => by cases h) hWrt0 hWrt1 hWrt2 (fun h => by cases h)
      hDGet hLiveD hMGet hLiveMOp hDexMOp hPGet hLiveP hDexP hSplOwnersPre
      (fun x hx => by
        have h1 := hD0.1 x fun hm2 => by
          rcases hm2 with h | h | h
          · exact hx (Or.inl h)
          · exact hx (Or.inr (Or.inr (Or.inl h)))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
        have h2 := hFeePreOut x fun hm2 => by
          rcases hm2 with h | h | h | h | ⟨hL, _⟩ | ⟨hF, hS⟩
          · exact hx (Or.inl h)
          · exact hx (Or.inr (Or.inl h))
          · exact hx (Or.inr (Or.inr (Or.inl h)))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · cases hL
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, hS⟩)))))
        exact h1.trans h2)
      ⟨hD0.2.1.trans hFee_Mkt012.2.2.2.2.2.1, hD0.2.2.1.trans hFee_Mkt012.2.2.2.2.2.2.1⟩
      ⟨hD0.2.2.2.1.trans hFee_Mkt012.2.2.2.2.2.2.2.1, hD0.2.2.2.2.1.trans hFee_Mkt012.2.2.2.2.2.2.2.2⟩
      (fun h => by cases h) hFeeInfoPre (fun _ => by
        have hF : (false = true) = False := by decide
        simp only [hF, ↓reduceDIte]
        have hSL := hD0.2.2.2.2.2.1; have hSS := hD0.2.2.2.2.2.2.1; have hSC := hD0.2.2.2.2.2.2.2.1
        rw [hFee_Mkt012.1, hFee_F_Sum.1 _ SIDE_LONG] at hSL
        rw [hFee_Mkt012.2.1, hFee_F_Sum.1 _ SIDE_SHORT] at hSS
        rw [hFee_Mkt012.2.2.2.2.1, hFee_F_Sum.2.1 _] at hSC
        refine ⟨hSL, hSS, hSC, hD0.2.2.2.2.2.2.2.2.1, hD0.2.2.2.2.2.2.2.2.2.1, fun m' hm' => ?_,
          fun _ => hD0.2.2.2.2.2.2.2.2.2.2.2⟩
        have hO := hD0.2.2.2.2.2.2.2.2.2.2.1 m' hm'
        exact ⟨fun sd => (hO.1 sd).trans (hFee_F_Sum.1 m' sd), hO.2.trans (hFee_F_Sum.2.1 m')⟩)
  · have hW := op12_wrong_dex_tail_hdrs (lData := 0) (mktKeyPtr := 0) (freshCtx := 0) (mid := 0) hdV hmV hfP false (fun h => by cases h) hIdx hDisjDM hDisjDP (fun h => by cases h) hDisjMP
      (fun h => by cases h) (fun h => by cases h) (hSpFee.mono (by decide)) hTail
    refine op12_commitTx_preserves (jL := 0) hB hAll hAllCoh h0 h1 h2 h3 h5 false hasFee (fun h => by cases h)
      (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
      (fun h => by cases h) hnd0 hnd1 hnd2 hnd3 hnd5 (fun h => by cases h) hWrt0 hWrt1 hWrt2 (fun h => by cases h)
      hDGet hLiveD hMGet hLiveMOp hDexMOp hPGet hLiveP hDexP hSplOwnersPre
      (fun x hx => by
        have h1 := hW.1 x fun hm2 => by
          rcases hm2 with h | h | h | h | ⟨hL, _⟩
          · exact hx (Or.inl h)
          · exact hx (Or.inr (Or.inl h))
          · exact hx (Or.inr (Or.inr (Or.inl h)))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · cases hL
        have h2 := hFeePreOut x fun hm2 => by
          rcases hm2 with h | h | h | h | ⟨hL, _⟩ | ⟨hF, hS⟩
          · exact hx (Or.inl h)
          · exact hx (Or.inr (Or.inl h))
          · exact hx (Or.inr (Or.inr (Or.inl h)))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · cases hL
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, hS⟩)))))
        exact h1.trans h2)
      ⟨hW.2.1.trans hFee_Mkt012.2.2.2.2.2.1, hW.2.2.1.trans hFee_Mkt012.2.2.2.2.2.2.1⟩
      ⟨hW.2.2.2.1.trans hFee_Mkt012.2.2.2.2.2.2.2.1, hW.2.2.2.2.1.trans hFee_Mkt012.2.2.2.2.2.2.2.2⟩
      (fun h => by cases h) hFeeInfoPre (fun hd => absurd hd hDex)

private theorem op12_slot_len165 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {s2 : SvmState}
    (hLenEq : s2.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size)
    (h165 : s2.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165) :
    (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by
  have hIJ := serializeTx_slot_info c metas signers ix progId hB hj hndJ
  have hLt : (c.acctOrEmpty (metas[j]'hj).key).data.size < 2 ^ 64 := by have := hIJ.2.1; omega
  have := h165; rw [hLenEq] at this
  have := congrArg UInt64.toNat this; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at this; exact this

private theorem op12_fee_disj_data {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndI : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {sz : UInt64} (hFit : sz.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size)
    (hJ165 : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165)
    {x : Ptr} (hxi : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) sz x) :
    ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) 65 x ∧
    ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) 8 x ∧
    ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) 8 x := by
  have hII := serializeTx_slot_info c metas signers ix progId hB hi hndI
  have hIJ := serializeTx_slot_info c metas signers ix progId hB hj hndJ
  have hDJ88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIJ.2.1; omega)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl; have h65 : (65 : UInt64).toNat = 65 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h165n : (UInt64.ofNat 165).toNat = 165 := by decide
  have hNW64 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := 64)
    (by have := hIJ.2.1; rw [hJ165] at this; omega)
  have hNW72 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := ABI.accLamportsOffset)
    (by have := hIJ.2.1; omega)
  have hDisj := txSlot_disj_data_any progId hB hi hj hne hndI hndJ (li := sz)
    (lj := UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size) hFit (by rw [UInt64.toNat_ofNat']; exact Nat.mod_le _ _)
  have hSub65 : ∀ y, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) 65 y →
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
        (UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size) y := fun y hy => by
    have ha := hy.1; have hb := hy.2; rw [hNW64] at ha hb
    unfold inSpan; rw [hJ165, h165n]; exact ⟨by omega, by omega⟩
  have hSub8 : ∀ y, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) 8 y →
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
        (UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size) y := fun y hy => by
    have ha := hy.1; have hb := hy.2; rw [hNW64] at ha hb
    unfold inSpan; rw [hJ165, h165n]; exact ⟨by omega, by omega⟩
  refine ⟨fun h => not_inSpan_of_spansDisjoint hDisj (hSub65 x h) hxi,
          fun h => not_inSpan_of_spansDisjoint hDisj (hSub8 x h) hxi, fun h => ?_⟩
  have hSlots := serializeTx_nonDup_disj_slots c metas signers ix progId hB hi hj hne hndI hndJ
  have hDI88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hII.2.1; omega)
  have := hxi.1; have := hxi.2; have ha := h.1; have hb := h.2; rw [hNW72] at ha hb
  rcases hSlots with h1 | h2 <;> omega

private theorem op12_fee_disj_hdr {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndI : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {p len : UInt64}
    (hpLo : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat ≤ p.toNat)
    (hpUp : p.toNat + len.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88)
    (hJ165 : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165)
    {x : Ptr} (hx : inSpan p len x) :
    ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) 65 x ∧
    ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) 8 x ∧
    ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) 8 x := by
  have hII := serializeTx_slot_info c metas signers ix progId hB hi hndI
  have hIJ := serializeTx_slot_info c metas signers ix progId hB hj hndJ
  have hSlots := serializeTx_nonDup_disj_slots c metas signers ix progId hB hj hi hne.symm hndJ hndI
  have hDJ88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIJ.2.1; omega)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl; have h65 : (65 : UInt64).toNat = 65 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have hNW64 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := 64) (by have := hIJ.2.1; omega)
  have hNW72 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := ABI.accLamportsOffset) (by have := hIJ.2.1; omega)
  have := hx.1; have := hx.2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have ha := h.1; have hb := h.2; rw [hNW64, hDJ88] at ha hb; rcases hSlots with h1 | h2 <;> omega
  · have ha := h.1; have hb := h.2; rw [hNW64, hDJ88] at ha hb; rcases hSlots with h1 | h2 <;> omega
  · have ha := h.1; have hb := h.2; rw [hNW72] at ha hb; rcases hSlots with h1 | h2 <;> omega

private theorem nextCursor_of_hdr_mem_eq
    {s s0 : SvmState} {acc next : AccountView}
    (hU8 : s.readU8 acc = s0.readU8 acc)
    (hU64 : (s0.readU8 acc == ABI.nonDupMarker) = true →
      s.readU64 (acc + ABI.accDataLenOffset) = s0.readU64 (acc + ABI.accDataLenOffset))
    (h0 : AccountView.nextCursor acc s0 = .ok next s0) :
    AccountView.nextCursor acc s = .ok next s := by
  have ⟨_, hNext⟩ := (nextCursor_ok_iff acc next s0 s0).mp h0
  rw [nextCursor_ok_iff]; refine ⟨rfl, ?_⟩
  rw [hU8]
  cases hM : (s0.readU8 acc == ABI.nonDupMarker) <;> simp only [hM, Bool.false_eq_true, ↓reduceIte] at hNext ⊢
  · exact hNext
  · rw [hU64 hM]; exact hNext

private abbrev op12_tail_prog
    (specs : List SerializedAccSpec) (ixLen : UInt64)
    (slotD slotM slotP slotTP dData mData fData : Ptr)
    (slotIdx curSlot shortfall mid : UInt64) (mode side : UInt8)
    (rawClose freshCtx : Ptr) : SolanaM Unit :=
  if mode == 1 then do
    SolanaM.require (shortfall == 0) PErr.insufficientMargin
    SolanaM.require (UInt64.ofNat specs.length >= 9) Err.notEnoughAccountKeys
    let liqPfl ← AccountView.nextCursor slotTP
    let liqOwner ← AccountView.nextCursor liqPfl
    Program.requireNonDup liqPfl; Program.requireNonDup liqOwner; Program.requireSigner liqOwner; Program.requireWritable liqPfl
    Program.requireKeyNe (AccountView.keyPtr slotP) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
    Program.checkOwnedMagic liqPfl (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) PflOff.size MAGIC_PORTFOLIO
    let lData := AccountView.dataPtr liqPfl
    Program.requireKeyEq (AccountView.keyPtr slotD) (lData + PflOff.dex) PErr.dexMismatch
    Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
    let oiSide ← loadU64 mData (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
    SolanaM.require (oiSide > 0) PErr.adlHaircutActive
    let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr slotM) mid
    let liqLp := Program.legPtrAt lData liqSlot
    let liqSide ← loadU8 liqLp LegOff.side
    SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
    let _ ← Program.settleAndRefreshLeg dData mData lData liqSlot curSlot false
    Program.creditLegRaw mData lData liqSlot side rawClose curSlot
    Program.requirePortfolioIm lData freshCtx curSlot
    Program.debitLegRaw mData fData slotIdx rawClose curSlot
    Program.freeLegIfEmpty fData slotIdx
  else do
    let mktSt ← loadU8 mData MktOff.status
    if mktSt == STATUS_WINDDOWN then
      if side == SIDE_LONG then
        Program.closeSingleLegSide mData MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong rawClose true
      else
        Program.closeSingleLegSide mData MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort rawClose true
    else
      let oiL ← loadU64 mData MktOff.oiLong
      let oiS ← loadU64 mData MktOff.oiShort
      let rL  ← loadU64 mData MktOff.rawBasisLong
      let rS  ← loadU64 mData MktOff.rawBasisShort
      let minOi := if oiL < oiS then oiL else oiS
      let oiSide  := if side == SIDE_LONG then oiL else oiS
      let rawSide := if side == SIDE_LONG then rL  else rS
      let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
      let mut eff := if effProp < minOi then effProp else minOi
      let rL' ← checkedSub64 rL (if side == SIDE_LONG  then rawClose else 0)
      let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
      if eff < minOi then
        let remOi := minOi - eff
        if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
          eff := minOi
      let oiL' := oiL - eff
      let oiS' := oiS - eff
      SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
      storeU64 mData MktOff.oiLong oiL'
      storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'
      storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong  (← Program.deriveAdlU64 oiL' rL')
      storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
    Program.debitLegRaw mData fData slotIdx rawClose curSlot
    Program.freeLegIfEmpty fData slotIdx

private theorem op12_post_fee_dispatch
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {pflKeys : List Pubkey}
    (hAll : ChainAllMktsSideRawSumInv df c pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    {h0 : 0 < metas.length} {h1 : 1 < metas.length} {h2 : 2 < metas.length}
    {h3 : 3 < metas.length} {h5 : 5 < metas.length} {h6 : 6 < metas.length}
    {hasFee : Bool}
    {slotD slotM slotP slotTok slotV slotTP dData mData fData freshCtx : Ptr}
    {slotIdx curSlot rawB shortfall rawClose mid : UInt64} {mode side : UInt8}
    {s0 s1 s2 sFee sPost : SvmState}
    (hv0 : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size))
    (hS0Mem : ∀ x, s0.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hWrt0 : metaIsWritable metas (metas[0]'h0).key = true)
    (hWrt1 : metaIsWritable metas (metas[1]'h1).key = true)
    (hWrt2 : metaIsWritable metas (metas[2]'h2).key = true)
    {d mOp pOp : ChainAcct}
    (hDGet : c.accts (metas[0]'h0).key = some d) (hDSz : d.data.size = DexOff.size.toNat) (hLiveD : isLiveDexAcct df.percProgId d)
    (hMGet : c.accts (metas[1]'h1).key = some mOp) (hMSz : mOp.data.size = MktOff.size.toNat) (hLiveMOp : isLiveMktAcct df.percProgId mOp) (hDexMOp : acctMktDex mOp = (metas[0]'h0).key)
    (hPGet : c.accts (metas[2]'h2).key = some pOp) (hPSz : pOp.data.size = PflOff.size.toNat) (hLiveP : isLivePflAcct df.percProgId pOp) (hDexP : acctPflDex pOp = (metas[0]'h0).key)
    (hDEq : slotD = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    (hMEq : slotM = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
    (hPEq : slotP = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    (hTokEq : slotTok = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
    (hVEq : slotV = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
    (hTPEq : slotTP = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
    (hDData : dData = AccountView.dataPtr slotD)
    (hMData : mData = AccountView.dataPtr slotM)
    (hFData : fData = AccountView.dataPtr slotP)
    (hIdx : slotIdx.toNat < 8)
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfP : PflPtrValid fData)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDP : spansDisjoint dData DexOff.size fData PflOff.size)
    (hDisjMP : spansDisjoint mData MktOff.size fData PflOff.size)
    (hIVault : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat ∧
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 +
        (c.acctOrEmpty (metas[5]'h5).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hITok : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat ∧
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + 88 +
        (c.acctOrEmpty (metas[3]'h3).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hLpAct1 : s1.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0)
    (hReqLegMkt : Program.requireKeyEq (AccountView.keyPtr slotM) (Program.legPtrAt fData slotIdx + LegOff.market) PErr.marketMismatch s1 = .ok () s1)
    (hSideRaw : side ≠ 0 ∧ 0 < rawB.toNat)
    (hRawClosePos : 0 < rawClose.toNat) (hRawCloseLe : rawClose.toNat ≤ rawB.toNat)
    (hSet2_S : (s2.readU64 (mData + MktOff.rawBasisLong) = s1.readU64 (mData + MktOff.rawBasisLong)) ∧
      (s2.readU64 (mData + MktOff.rawBasisShort) = s1.readU64 (mData + MktOff.rawBasisShort)) ∧
      (s2.readU64 (mData + MktOff.oiLong) = s1.readU64 (mData + MktOff.oiLong)) ∧
      (s2.readU64 (mData + MktOff.oiShort) = s1.readU64 (mData + MktOff.oiShort)) ∧
      (s2.readU64 (mData + MktOff.activeLegs) = s1.readU64 (mData + MktOff.activeLegs)) ∧
      ((∀ m sd, svmPflSum m sd fData s2 = svmPflSum m sd fData s1) ∧
       (∀ m, svmPflCount m fData s2 = svmPflCount m fData s1) ∧
       (∀ m, SvmPflMktCoherent m fData s1 → SvmPflMktCoherent m fData s2)))
    (hSet2_F : s2.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) = s1.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ∧
      s2.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = s1.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ∧
      readPubkey s2 (Program.legPtrAt fData slotIdx + LegOff.market) = readPubkey s1 (Program.legPtrAt fData slotIdx + LegOff.market) ∧
      s2.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = s1.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis))
    (hSet2_F_Side : side = s1.readU8 (Program.legPtrAt fData slotIdx + LegOff.side))
    (hSet2_F_Raw : rawB = s1.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis))
    (hSet2_Hdr : s2.readU32 (mData + 0) = s1.readU32 (mData + 0) ∧ readPubkey s2 (mData + MktOff.dex) = readPubkey s1 (mData + MktOff.dex) ∧
      s2.readU32 (fData + 0) = s1.readU32 (fData + 0) ∧ readPubkey s2 (fData + PflOff.dex) = readPubkey s1 (fData + PflOff.dex))
    (hS1Acc : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hS2Out012 : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan dData DexOff.size x → ¬ inSpan mData MktOff.size x → ¬ inSpan fData PflOff.size x →
      s2.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hHdrDisj : ∀ {idx} (hidx : idx < metas.length), idx ≠ 0 → idx ≠ 1 → idx ≠ 2 →
      ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false → ∀ {p len : UInt64},
      p.toNat + len.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat + 88 →
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat ≤ p.toNat →
      ∀ x, (inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ PflMutableFootprint fData x) → ¬ inSpan p len x)
    (hS2SlotHdr : ∀ {idx} (hidx : idx < metas.length), idx ≠ 0 → idx ≠ 1 → idx ≠ 2 →
      ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false → ∀ {p len : UInt64},
      p.toNat + len.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat + 88 →
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat ≤ p.toNat →
      ∀ x, inSpan p len x → s2.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hSrcLen2 : s2.readU64 (slotV + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[5]'h5).key).data.size)
    (hDstLen2 : s2.readU64 (slotTok + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[3]'h3).key).data.size)
    (hSpFee : StackRoom sFee 1500)
    (hFeeOwners : hasFee = true → accOwner s2 slotV = splTokenProgId ∧ accOwner s2 slotTok = splTokenProgId ∧
      s2.readU64 (slotV + ABI.accDataLenOffset) = 165 ∧ s2.readU64 (slotTok + ABI.accDataLenOffset) = 165)
    (hFeeMem : memEqOutside sFee.mem s2.mem (MemStackOr (Op12FeeFootprint dData fData slotIdx slotV slotTok hasFee)))
    (hTail : op12_tail_prog (txAccSpecs c metas signers) (UInt64.ofNat ix.size)
        slotD slotM slotP slotTP dData mData fData slotIdx curSlot shortfall mid mode side rawClose freshCtx sFee = .ok () sPost) :
    let c' := commitTx c metas signers sPost
    ChainAllMktsSideRawSumInv df c' pflKeys ∧ ChainAllPflLegCoherent df c' := by
  subst hDEq hMEq hPEq hTokEq hVEq hTPEq hDData hMData hFData
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let slotD := accPtr ACC_MEM_LO specs 0; let slotM := accPtr ACC_MEM_LO specs 1
  let slotP := accPtr ACC_MEM_LO specs 2; let slotTok := accPtr ACC_MEM_LO specs 3
  let slotV := accPtr ACC_MEM_LO specs 5; let slotTP := accPtr ACC_MEM_LO specs 6
  let dData := AccountView.dataPtr slotD; let mData := AccountView.dataPtr slotM
  let fData := AccountView.dataPtr slotP
  change DexPtrValid dData at hdV; change MktPtrValid mData at hmV; change PflPtrValid fData at hfP
  change spansDisjoint dData DexOff.size mData MktOff.size at hDisjDM
  change spansDisjoint dData DexOff.size fData PflOff.size at hDisjDP
  change spansDisjoint mData MktOff.size fData PflOff.size at hDisjMP
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hLegS : PflOff.legStride.toNat = 104 := rfl
  have hPflS : PflOff.size.toNat = 976 := rfl
  have hMktS : MktOff.size.toNat = 464 := rfl
  have hDexS : DexOff.size.toNat = 136 := rfl
  have hHdrS : PflOff.headerSize.toNat = 144 := rfl
  have hCapO : PflOff.capital.toNat = 88 := rfl
  have hTLO : PflOff.totalLockedMm.toNat = 16 := rfl
  have hActO : LegOff.active.toNat = 0 := rfl
  have hSideO : LegOff.side.toNat = 1 := rfl
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hAO : ABI.accDataOffset.toNat = 88 := rfl
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h5_165 : hasFee = true → (c.acctOrEmpty (metas[5]'h5).key).data.size = 165 := fun hF =>
    op12_slot_len165 (progId := df.percProgId) hB h5 hnd5 hSrcLen2 (hFeeOwners hF).2.2.1
  have h3_165 : hasFee = true → (c.acctOrEmpty (metas[3]'h3).key).data.size = 165 := fun hF =>
    op12_slot_len165 (progId := df.percProgId) hB h3 hnd3 hDstLen2 (hFeeOwners hF).2.2.2
  have hMktFit : MktOff.size.toNat ≤ (c.acctOrEmpty (metas[1]'h1).key).data.size := by unfold Chain.acctOrEmpty; rw [hMGet, hMSz]; decide
  have hPflFit : PflOff.size.toNat ≤ (c.acctOrEmpty (metas[2]'h2).key).data.size := by unfold Chain.acctOrEmpty; rw [hPGet, hPSz]; decide
  have hDexFit : DexOff.size.toNat ≤ (c.acctOrEmpty (metas[0]'h0).key).data.size := by unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; decide
  have hMktFee_mem : ∀ x, inSpan mData MktOff.size x → sFee.mem x = s2.mem x := fun x hxm =>
    hFeeMem x fun hm2 => hm2.elim (fun hlt => by have := hxm.1; have := hmV.1; omega) fun hff => by
      rcases hff with h | h | h | h | h | ⟨hF, h | h | h | h⟩
      · exact not_inSpan_of_spansDisjoint hDisjDM hxm (hdV.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjDM hxm (hdV.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMP (hfP.inSpan_sub (by decide) h) hxm
      · exact not_inSpan_of_spansDisjoint hDisjMP (hfP.inSpan_sub (by decide) h) hxm
      · exact not_inSpan_of_spansDisjoint hDisjMP (legPtrAt_inSpan_pfl hfP hIdx ((legPtrAt_spanValid hfP hIdx).inSpan_sub (by decide) h)) hxm
      · exact (op12_fee_disj_data (progId := df.percProgId) hB h1 h5 (by decide) hnd1 hnd5 hMktFit (h5_165 hF) hxm).1 h
      · exact (op12_fee_disj_data (progId := df.percProgId) hB h1 h3 (by decide) hnd1 hnd3 hMktFit (h3_165 hF) hxm).2.1 h
      · exact (op12_fee_disj_data (progId := df.percProgId) hB h1 h5 (by decide) hnd1 hnd5 hMktFit (h5_165 hF) hxm).2.2 h
      · exact (op12_fee_disj_data (progId := df.percProgId) hB h1 h3 (by decide) hnd1 hnd3 hMktFit (h3_165 hF) hxm).2.2 h
  have hMktFee : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sFee.readU64 (mData + o) = s2.readU64 (mData + o) := fun o ho =>
    readU64_eq_of_memEqRange (hmV.off_noWrap ho (by decide)).2.1 fun x hx => hMktFee_mem x (hmV.inSpan_sub ho hx)
  have hFeeNoF_Leg : ∀ j : Nat, j < 8 →
      let lpj := Program.legPtrAt fData (UInt64.ofNat j)
      sFee.readU8 (lpj + LegOff.active) = s2.readU8 (lpj + LegOff.active) ∧
      sFee.readU8 (lpj + LegOff.side) = s2.readU8 (lpj + LegOff.side) ∧
      readPubkey sFee (lpj + LegOff.market) = readPubkey s2 (lpj + LegOff.market) ∧
      sFee.readU64 (lpj + LegOff.rawBasis) = s2.readU64 (lpj + LegOff.rawBasis) := fun j hj => by
    have hjU : (UInt64.ofNat j).toNat < 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
    have hLj := legPtrAt_spanValid hfP hjU
    have hNotFee_Leg : ∀ o w : UInt64, o.toNat + w.toNat ≤ 56 → ∀ x, inSpan (Program.legPtrAt fData (UInt64.ofNat j) + o) w x →
        ¬ Op12FeeFootprint dData fData slotIdx slotV slotTok hasFee x := fun o w h56 x hx hff => by
      have hxf := legPtrAt_inSpan_pfl hfP hjU (hLj.inSpan_sub (by omega) hx)
      rcases hff with h | h | h | h | h | ⟨hF, h | h | h | h⟩
      · exact not_inSpan_of_spansDisjoint hDisjDP hxf (hdV.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjDP hxf (hdV.inSpan_sub (by decide) h)
      · have := inSpan_add_bounds (by have := hfP.2; omega) h; have := legPtrAt_toNat hfP hjU
        have h1 := inSpan_add_bounds (by have := hLj.2; have : PflOff.legStride.toNat = 104 := rfl; omega) hx
        have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.capital.toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
      · have := inSpan_add_bounds (by have := hfP.2; omega) h; have := legPtrAt_toNat hfP hjU
        have h1 := inSpan_add_bounds (by have := hLj.2; have : PflOff.legStride.toNat = 104 := rfl; omega) hx
        have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
      · by_cases hEq : UInt64.ofNat j = slotIdx
        · rw [hEq] at hx
          have h96 : LegOff.lockedMm.toNat = 96 := rfl
          exact spanValid_field_disj (legPtrAt_spanValid hfP hIdx) (by omega) (by decide)
            (by simp only [FieldSpan.disjoint, Bool.or_eq_true, decide_eq_true_eq, h96]; left; omega) hx h
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hfP hjU hIdx hEq)
            ((legPtrAt_spanValid hfP hIdx).inSpan_sub (by decide) h) (hLj.inSpan_sub (by omega) hx)
      · exact (op12_fee_disj_data (progId := df.percProgId) hB h2 h5 (by decide) hnd2 hnd5 hPflFit (h5_165 hF) hxf).1 h
      · exact (op12_fee_disj_data (progId := df.percProgId) hB h2 h3 (by decide) hnd2 hnd3 hPflFit (h3_165 hF) hxf).2.1 h
      · exact (op12_fee_disj_data (progId := df.percProgId) hB h2 h5 (by decide) hnd2 hnd5 hPflFit (h5_165 hF) hxf).2.2 h
      · exact (op12_fee_disj_data (progId := df.percProgId) hB h2 h3 (by decide) hnd2 hnd3 hPflFit (h3_165 hF) hxf).2.2 h
    have hLp2 : (Program.legPtrAt fData (UInt64.ofNat j)).toNat + 104 < 2 ^ 64 := by have := hLj.2; rw [hLegS] at this; exact this
    exact ⟨hFeeMem _ (fun hm2 => hm2.elim (fun hlt => by have := (hLj.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).2.2; omega)
              (hNotFee_Leg LegOff.active 1 (by decide) _ ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1n]; omega⟩)),
           hFeeMem _ (fun hm2 => hm2.elim (fun hlt => by have := (hLj.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).2.2; omega)
              (hNotFee_Leg LegOff.side 1 (by decide) _ ⟨Nat.le_refl _, by rw [u64_add_toNat_noWrap (by omega), h1n]; omega⟩)),
           readPubkey_eq_of_memEqRange (hLj.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
             (fun x hx => hFeeMem x fun hm2 => hm2.elim (fun hlt => by have := (hLj.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNotFee_Leg LegOff.market 32 (by decide) x hx)),
           readU64_eq_of_memEqRange (hLj.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
             (fun x hx => hFeeMem x fun hm2 => hm2.elim (fun hlt => by have := (hLj.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hNotFee_Leg LegOff.rawBasis 8 (by decide) x hx))⟩
  have hFeeHdr : sFee.readU32 (mData + 0) = s2.readU32 (mData + 0) ∧
      readPubkey sFee (mData + MktOff.dex) = readPubkey s2 (mData + MktOff.dex) ∧
      sFee.readU32 (fData + 0) = s2.readU32 (fData + 0) ∧
      readPubkey sFee (fData + PflOff.dex) = readPubkey s2 (fData + PflOff.dex) := by
    have hFee_PflHdr : ∀ o len : UInt64, (o = 0 ∧ len = 4 ∨ o = PflOff.dex ∧ len = 32) →
        ∀ x, inSpan (fData + o) len x → ¬ Op12FeeFootprint dData fData slotIdx slotV slotTok hasFee x := fun o len ho x hx hff => by
      have hxf := hfP.inSpan_sub (by rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) hx
      rcases hff with h | h | h | h | h | ⟨hF, h | h | h | h⟩
      · exact not_inSpan_of_spansDisjoint hDisjDP hxf (hdV.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjDP hxf (hdV.inSpan_sub (by decide) h)
      · rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (pflMut_hdr_disj hfP (Or.inr (Or.inl h))).1 hx; exact (pflMut_hdr_disj hfP (Or.inr (Or.inl h))).2 hx
      · rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (pflMut_hdr_disj hfP (Or.inl h)).1 hx; exact (pflMut_hdr_disj hfP (Or.inl h)).2 hx
      · have hMut : PflMutableFootprint fData x := Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfP hIdx ((legPtrAt_spanValid hfP hIdx).inSpan_sub (by decide) h)))))
        rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (pflMut_hdr_disj hfP hMut).1 hx; exact (pflMut_hdr_disj hfP hMut).2 hx
      · exact (op12_fee_disj_data (progId := df.percProgId) hB h2 h5 (by decide) hnd2 hnd5 hPflFit (h5_165 hF) hxf).1 h
      · exact (op12_fee_disj_data (progId := df.percProgId) hB h2 h3 (by decide) hnd2 hnd3 hPflFit (h3_165 hF) hxf).2.1 h
      · exact (op12_fee_disj_data (progId := df.percProgId) hB h2 h5 (by decide) hnd2 hnd5 hPflFit (h5_165 hF) hxf).2.2 h
      · exact (op12_fee_disj_data (progId := df.percProgId) hB h2 h3 (by decide) hnd2 hnd3 hPflFit (h3_165 hF) hxf).2.2 h
    exact ⟨readU32_eq_of_memEqRange (hmV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
        (fun x hx => hMktFee_mem x (hmV.inSpan_sub (by decide) hx)),
      readPubkey_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1
        (fun x hx => hMktFee_mem x (hmV.inSpan_sub (by decide) hx)),
      readU32_eq_of_memEqRange (hfP.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
        (fun x hx => hFeeMem x fun hm2 => hm2.elim (fun hlt => by have := (hfP.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hFee_PflHdr 0 4 (Or.inl ⟨rfl, rfl⟩) x hx)),
      readPubkey_eq_of_memEqRange (hfP.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
        (fun x hx => hFeeMem x fun hm2 => hm2.elim (fun hlt => by have := (hfP.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.2; unfold inSpan at hx; omega) (hFee_PflHdr PflOff.dex 32 (Or.inr ⟨rfl, rfl⟩) x hx))⟩
  have hFeePreOut : memEqOutside sFee.mem sPre.mem
      (MemStackOr (Op12WriteFootprint dData mData fData 0 slotV slotTok false hasFee)) := fun x hx => by
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have hNotD : ¬ inSpan dData DexOff.size x := fun h => hx (Or.inr (Or.inl h))
    have hNotM : ¬ inSpan mData MktOff.size x := fun h => hx (Or.inr (Or.inr (Or.inl h)))
    have hNotF : ¬ inSpan fData PflOff.size x := fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hNotFeeSpan : ∀ hF : hasFee = true, ¬ inSpan (AccountView.dataPtr slotV + 64) 65 x ∧
        ¬ inSpan (AccountView.dataPtr slotTok + 64) 8 x ∧ ¬ inSpan (slotV + ABI.accLamportsOffset) 8 x ∧
        ¬ inSpan (slotTok + ABI.accLamportsOffset) 8 x := fun hF =>
      ⟨fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, Or.inl h⟩))))),
       fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, Or.inr (Or.inl h)⟩))))),
       fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, Or.inr (Or.inr (Or.inl h))⟩))))),
       fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hF, Or.inr (Or.inr (Or.inr h))⟩)))))⟩
    have hF2 := hFeeMem x fun hm2 => hm2.elim hNotSt fun hff => by
      rcases hff with h | h | h | h | h | ⟨hF, h⟩
      · exact hNotD (hdV.inSpan_sub (by decide) h)
      · exact hNotD (hdV.inSpan_sub (by decide) h)
      · exact hNotF (hfP.inSpan_sub (by decide) h)
      · exact hNotF (hfP.inSpan_sub (by decide) h)
      · exact hNotF (legPtrAt_inSpan_pfl hfP hIdx ((legPtrAt_spanValid hfP hIdx).inSpan_sub (by decide) h))
      · rcases h with h | h | h | h
        · exact (hNotFeeSpan hF).1 h
        · exact (hNotFeeSpan hF).2.1 h
        · exact (hNotFeeSpan hF).2.2.1 h
        · exact (hNotFeeSpan hF).2.2.2 h
    exact hF2.trans (hS2Out012 x (Nat.le_of_not_lt hNotSt) hNotD hNotM hNotF)
  have hS1_PflEq := svmPfl_eq_of_mem_eq hfP fun x hx => hS1Acc x (Nat.le_trans hfP.1 hx.1)
  have hFee_F_Sum : (∀ m sd, svmPflSum m sd fData sFee = svmPflSum m sd fData sPre) ∧
      (∀ m, svmPflCount m fData sFee = svmPflCount m fData sPre) ∧
      ((∀ m, SvmPflMktCoherent m fData sPre) → ∀ m, SvmPflMktCoherent m fData sFee) := by
    have hS1_2 := hSet2_S.2.2.2.2.2
    refine ⟨fun m sd => ?_, fun m => ?_, fun hC m => ?_⟩
    · change sumN (svmLegSideRaw m sd fData sFee) 8 = svmPflSum m sd fData sPre
      rw [sumN_congr (svmLegSideRaw m sd fData sFee) (svmLegSideRaw m sd fData s2) 8 fun j hj => by
        obtain ⟨h1, h2, h3, h4⟩ := hFeeNoF_Leg j hj; unfold svmLegSideRaw; dsimp only; rw [h1, h2, h3, h4]]
      exact (hS1_2.1 m sd).trans (hS1_PflEq.1 m sd)
    · change countN (svmLegOpen m fData sFee) 8 = svmPflCount m fData sPre
      rw [countN_congr (svmLegOpen m fData sFee) (svmLegOpen m fData s2) 8 fun j hj => by
        obtain ⟨h1, h2, h3, h4⟩ := hFeeNoF_Leg j hj; unfold svmLegOpen; dsimp only; rw [h1, h2, h3, h4]]
      exact (hS1_2.2.1 m).trans (hS1_PflEq.2.1 m)
    · intro j hj lp hAct hMkt
      obtain ⟨h1, h2, h3, h4⟩ := hFeeNoF_Leg j hj
      dsimp only [lp] at hAct hMkt ⊢
      rw [h2, h4]; exact hS1_2.2.2 m (hS1_PflEq.2.2 m (hC m)) j hj (by rwa [← h1]) (by rwa [← h3])
  have hFee_SlotAct : sFee.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 := by
    have h := (hFeeNoF_Leg slotIdx.toNat hIdx).1; rw [UInt64.ofNat_toNat] at h; rw [h, hSet2_F.1]; exact hLpAct1
  have hFee_SlotMkt : readPubkey sFee (Program.legPtrAt fData slotIdx + LegOff.market) = (metas[1]'h1).key := by
    have h := (hFeeNoF_Leg slotIdx.toNat hIdx).2.2.1; rw [UInt64.ofNat_toNat] at h
    rw [h, hSet2_F.2.2.1]
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
    have h1NW : (AccountView.keyPtr slotM).toNat + 32 ≤ 2 ^ 64 := by
      have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
      dsimp only [slotM, specs]; unfold AccountView.keyPtr
      rw [u64_add_toNat_noWrap (by have := hI1.2.1; omega)]; have := hI1.2.1; omega
    have hK1 : readPubkey s1 (AccountView.keyPtr slotM) = (metas[1]'h1).key := by
      have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
      dsimp only [slotM, specs] at h1NW ⊢
      exact (readPubkey_eq_of_memEqRange h1NW fun x hx => hS1Acc x (by
        unfold AccountView.keyPtr at hx
        have hK8 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accKeyOffset).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 8 := u64_add_toNat_noWrap (by have := hI1.2.1; omega)
        unfold inSpan at hx; rw [hK8] at hx; have := hI1.1; omega)).trans hI1.2.2.2.1
    exact ((prog_requireKeyEq_ok_iff ..).mp hReqLegMkt).1.symm.trans hK1
  have hFee_SlotSide : sFee.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = side := by
    have h := (hFeeNoF_Leg slotIdx.toNat hIdx).2.1; rw [UInt64.ofNat_toNat] at h; rw [h, hSet2_F.2.1, ← hSet2_F_Side]
  have hFee_SlotRaw : sFee.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = rawB := by
    have h := (hFeeNoF_Leg slotIdx.toNat hIdx).2.2.2; rw [UInt64.ofNat_toNat] at h; rw [h, hSet2_F.2.2.2, ← hSet2_F_Raw]
  have hFee_SubLe : rawClose.toNat ≤ (sFee.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat := by
    rw [hFee_SlotRaw]; exact hRawCloseLe
  have hFee_Mkt012 : (sFee.readU64 (mData + MktOff.rawBasisLong) = sPre.readU64 (mData + MktOff.rawBasisLong)) ∧
      (sFee.readU64 (mData + MktOff.rawBasisShort) = sPre.readU64 (mData + MktOff.rawBasisShort)) ∧
      (sFee.readU64 (mData + MktOff.oiLong) = sPre.readU64 (mData + MktOff.oiLong)) ∧
      (sFee.readU64 (mData + MktOff.oiShort) = sPre.readU64 (mData + MktOff.oiShort)) ∧
      (sFee.readU64 (mData + MktOff.activeLegs) = sPre.readU64 (mData + MktOff.activeLegs)) ∧
      (sFee.readU32 (mData + 0) = sPre.readU32 (mData + 0)) ∧
      (readPubkey sFee (mData + MktOff.dex) = readPubkey sPre (mData + MktOff.dex)) ∧
      (sFee.readU32 (fData + 0) = sPre.readU32 (fData + 0)) ∧
      (readPubkey sFee (fData + PflOff.dex) = readPubkey sPre (fData + PflOff.dex)) := by
    have hS1_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s1.readU64 (mData + o) = sPre.readU64 (mData + o) := fun o ho =>
      readU64_eq_of_memEqRange (hmV.off_noWrap ho (by decide)).2.1 fun x hx => hS1Acc x (Nat.le_trans hmV.1 (hmV.inSpan_sub ho hx).1)
    exact ⟨(hMktFee _ (by decide)).trans (hSet2_S.1.trans (hS1_M _ (by decide))),
      (hMktFee _ (by decide)).trans (hSet2_S.2.1.trans (hS1_M _ (by decide))),
      (hMktFee _ (by decide)).trans (hSet2_S.2.2.1.trans (hS1_M _ (by decide))),
      (hMktFee _ (by decide)).trans (hSet2_S.2.2.2.1.trans (hS1_M _ (by decide))),
      (hMktFee _ (by decide)).trans (hSet2_S.2.2.2.2.1.trans (hS1_M _ (by decide))),
      hFeeHdr.1.trans (hSet2_Hdr.1.trans (readU32_eq_of_memEqRange (hmV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
        fun x hx => hS1Acc x (Nat.le_trans hmV.1 (hmV.inSpan_sub (by decide) hx).1))),
      hFeeHdr.2.1.trans (hSet2_Hdr.2.1.trans (readPubkey_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.dex) (w := 32) (by decide) (by decide)).2.1
        fun x hx => hS1Acc x (Nat.le_trans hmV.1 (hmV.inSpan_sub (by decide) hx).1))),
      hFeeHdr.2.2.1.trans (hSet2_Hdr.2.2.1.trans (readU32_eq_of_memEqRange (hfP.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
        fun x hx => hS1Acc x (Nat.le_trans hfP.1 (hfP.inSpan_sub (by decide) hx).1))),
      hFeeHdr.2.2.2.trans (hSet2_Hdr.2.2.2.trans (readPubkey_eq_of_memEqRange (hfP.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
        fun x hx => hS1Acc x (Nat.le_trans hfP.1 (hfP.inSpan_sub (by decide) hx).1)))⟩
  have hSplOwnersPre : hasFee = true →
      readPubkey sPre (AccountView.ownerPtr slotV) = splTokenProgId ∧
      readPubkey sPre (AccountView.ownerPtr slotTok) = splTokenProgId := fun hF => by
    have ⟨hO5, hO3, _, _⟩ := hFeeOwners hF
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
    dsimp only [slotV, slotTok, specs] at hO5 hO3 ⊢
    have hOV := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hIVault.2; omega)
    have hOT := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (by have := hITok.2; omega)
    have hV40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accOwnerOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 40 := u64_add_toNat_noWrap (by have := hIVault.2; omega)
    have hT40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accOwnerOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + 40 := u64_add_toNat_noWrap (by have := hITok.2; omega)
    have hEqV := readPubkey_eq_of_memEqRange (by rw [hOV]; have := hIVault.2; omega) fun x hx =>
      hS2SlotHdr h5 (by decide) (by decide) (by decide) hnd5 (p := AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) (len := 32)
        (by rw [hOV]; omega) (by rw [hOV]; omega) x hx
    have hEqT := readPubkey_eq_of_memEqRange (by rw [hOT]; have := hITok.2; omega) fun x hx =>
      hS2SlotHdr h3 (by decide) (by decide) (by decide) hnd3 (p := AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) (len := 32)
        (by rw [hOT]; omega) (by rw [hOT]; omega) x hx
    exact ⟨hEqV.symm.trans hO5, hEqT.symm.trans hO3⟩
  have hFeeInfoPre : hasFee = true → sPre.readU64 (slotV + ABI.accDataLenOffset) = 165 ∧ sPre.readU64 (slotTok + ABI.accDataLenOffset) = 165 := fun hF => by
    have ⟨_, _, hL5, hL3⟩ := hFeeOwners hF
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    dsimp only [slotV, slotTok, specs] at hL5 hL3 ⊢
    have hDLV : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 80 := u64_add_toNat_noWrap (by have := hIVault.2; omega)
    have hDLT : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + 80 := u64_add_toNat_noWrap (by have := hITok.2; omega)
    have hEqV := readU64_eq_of_memEqRange (by rw [hDLV]; have := hIVault.2; omega) fun x hx =>
      hS2SlotHdr h5 (by decide) (by decide) (by decide) hnd5 (p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) (len := 8)
        (by rw [hDLV]; omega) (by rw [hDLV]; omega) x hx
    have hEqT := readU64_eq_of_memEqRange (by rw [hDLT]; have := hITok.2; omega) fun x hx =>
      hS2SlotHdr h3 (by decide) (by decide) (by decide) hnd3 (p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) (len := 8)
        (by rw [hDLT]; omega) (by rw [hDLT]; omega) x hx
    exact ⟨hEqV.symm.trans hL5, hEqT.symm.trans hL3⟩
  have hGeSlot_agrees : ∀ (k : Nat) (hk : k < metas.length), 7 ≤ k → ∀ x, (accPtr ACC_MEM_LO specs k).toNat ≤ x.toNat →
      sFee.mem x = sPre.mem x := fun k hk h7k x hx => by
    have hAbove : ∀ {i} (hi : i < metas.length) (hik : i < k)
        (hndI : (specs[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false),
        (accPtr ACC_MEM_LO specs i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤ x.toNat := fun {i} hi hik hndI => by
      dsimp only [specs] at *
      have hi' : i < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hi
      have hk' : k < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hk
      have hpi := hv0.accPtr_toNat (Nat.le_of_lt hi')
      have hpk := hv0.accPtr_toNat (Nat.le_of_lt hk')
      have hLe : accOffsetNat (txAccSpecs c metas signers) i + ((txAccSpecs c metas signers)[i]'hi').stride.toNat ≤ accOffsetNat (txAccSpecs c metas signers) k := by
        rw [← accOffsetNat_succ hi']; exact accOffsetNat_mono (Nat.succ_le_of_lt hik) (Nat.le_of_lt hk')
      have hV := hv0.slotsValid i hi'; unfold ValidAccSlot at hV; simp only [hndI, Bool.false_eq_true, ↓reduceIte] at hV
      have hBnd := accStride_bounds ((txAccSpecs c metas signers)[i]'hi').dataLen hV.2.2.2.2.2.2.2.2
      have hStr : ((txAccSpecs c metas signers)[i]'hi').stride = (((txAccSpecs c metas signers)[i]'hi').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        unfold SerializedAccSpec.stride; simp [hndI]
      have hFlds := txAccSpecs_nonDup_fields c metas signers hi hndI
      have hSz := hB.2.1 (metas[i]'hi) (List.getElem_mem hi)
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hAdd : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      have hDN : ((txAccSpecs c metas signers)[i]'hi').dataLen.toNat = (c.acctOrEmpty (metas[i]'hi).key).data.size := by
        rw [hFlds.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [hStr] at hLe; omega
    have hNotSlotData : ∀ {i} (hi : i < metas.length) (hik : i < k)
        (hndI : (specs[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) {sz : UInt64},
        sz.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs i)) sz x := fun {i} hi hik hndI {sz} hFit hin => by
      dsimp only [specs] at *
      have hII := serializeTx_slot_info c metas signers ix df.percProgId hB hi hndI
      have hD88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hII.2.1; omega)
      have hA := hAbove hi hik hndI; have := hin.1; have := hin.2; omega
    have hNotLam : ∀ {i} (hi : i < metas.length) (hik : i < k)
        (hndI : (specs[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false),
        ¬ inSpan (accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset) 8 x := fun {i} hi hik hndI hin => by
      dsimp only [specs] at *
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have hII := serializeTx_slot_info c metas signers ix df.percProgId hB hi hndI
      have hNW72 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (b := ABI.accLamportsOffset) (by have := hII.2.1; omega)
      have hA := hAbove hi hik hndI; have := hin.1; have := hin.2; omega
    have hxAcc : ACC_MEM_LO.toNat ≤ x.toNat := by
      have hk' : k < specs.length := by rw [txAccSpecs_length]; exact hk
      have hpk := hv0.accPtr_toNat (Nat.le_of_lt hk'); dsimp only [specs] at hx; omega
    refine hFeePreOut x fun hm2 => hm2.elim (fun hlt => by omega) fun hwf => ?_
    rcases hwf with h | h | h | ⟨hL, _⟩ | ⟨hF, h | h | h | h⟩
    · exact hNotSlotData h0 (by omega) hnd0 hDexFit h
    · exact hNotSlotData h1 (by omega) hnd1 hMktFit h
    · exact hNotSlotData h2 (by omega) hnd2 hPflFit h
    · cases hL
    · exact hNotSlotData h5 (by omega) hnd5 (sz := 165) (by rw [h5_165 hF]; decide) (by
        dsimp only [slotV, specs] at h
        have h64 : (64 : UInt64).toNat = 64 := rfl; have h65 : (65 : UInt64).toNat = 65 := rfl; have h165 : (165 : UInt64).toNat = 165 := rfl
        have hD88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hIVault.2; omega)
        have hNW64 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) (b := 64) (by rw [hD88]; have := hIVault.2; omega)
        have hL0 := h.1; have hH0 := h.2; rw [hNW64, hD88] at hL0 hH0
        dsimp only [specs]; unfold inSpan; exact ⟨by omega, by omega⟩)
    · exact hNotSlotData h3 (by omega) hnd3 (sz := 165) (by rw [h3_165 hF]; decide) (by
        dsimp only [slotTok, specs] at h
        have h64 : (64 : UInt64).toNat = 64 := rfl; have h165 : (165 : UInt64).toNat = 165 := rfl
        have hD88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (by have := hITok.2; omega)
        have hNW64 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) (b := 64) (by rw [hD88]; have := hITok.2; omega)
        have hL0 := h.1; have hH0 := h.2; rw [hNW64, hD88] at hL0 hH0
        dsimp only [specs]; unfold inSpan; exact ⟨by omega, by omega⟩)
    · exact hNotLam h5 (by omega) hnd5 h
    · exact hNotLam h3 (by omega) hnd3 h
  by_cases hMode1 : (mode == 1) = true
  · dsimp only [op12_tail_prog] at hTail
    simp only [hMode1, ↓reduceIte] at hTail
    have ⟨_, hTail⟩ := bind_require_ok hTail
    have ⟨hN9, hTail⟩ := bind_require_ok hTail
    have h9 : 9 ≤ metas.length := by
      have hGe9 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN9)
      have hLen := hB.1; have hM : MAX_TX_ACCOUNTS < 2 ^ 64 := by decide
      rw [txAccSpecs_length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hGe9; exact hGe9
    have h7m : 7 < metas.length := by omega
    have h8m : 8 < metas.length := by omega
    have hITP := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hSlot6Hdr : ∀ x, inSpan slotTP 88 x → sFee.mem x = s0.mem x := fun x hx => by
      dsimp only [slotTP, specs] at hx ⊢
      refine (hFeeMem x fun hm2 => hm2.elim (fun hlt => by have := hITP.1; unfold inSpan at hx; omega) fun hff => ?_).trans
        ((hS2SlotHdr h6 (by decide) (by decide) (by decide) hnd6 (p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (len := 88)
          (Nat.le_refl _) (Nat.le_refl _) x hx).trans (hS0Mem x).symm)
      rcases hff with h | h | h | h | h | ⟨hF, h | h | h | h⟩
      · exact hHdrDisj h6 (by decide) (by decide) (by decide) hnd6 (Nat.le_refl _) (Nat.le_refl _) x (Or.inl (hdV.inSpan_sub (by decide) h)) hx
      · exact hHdrDisj h6 (by decide) (by decide) (by decide) hnd6 (Nat.le_refl _) (Nat.le_refl _) x (Or.inl (hdV.inSpan_sub (by decide) h)) hx
      · exact hHdrDisj h6 (by decide) (by decide) (by decide) hnd6 (Nat.le_refl _) (Nat.le_refl _) x (Or.inr (Or.inr (Or.inr (Or.inl h)))) hx
      · exact hHdrDisj h6 (by decide) (by decide) (by decide) hnd6 (Nat.le_refl _) (Nat.le_refl _) x (Or.inr (Or.inr (Or.inl h))) hx
      · have hMut : PflMutableFootprint fData x :=
          Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfP hIdx ((legPtrAt_spanValid hfP hIdx).inSpan_sub (by decide) h)))))
        exact hHdrDisj h6 (by decide) (by decide) (by decide) hnd6 (Nat.le_refl _) (Nat.le_refl _) x (Or.inr (Or.inr hMut)) hx
      · exact (op12_fee_disj_hdr (progId := df.percProgId) hB h6 h5 (by decide) hnd6 hnd5 (len := 88) (Nat.le_refl _) (Nat.le_refl _) (h5_165 hF) hx).1 h
      · exact (op12_fee_disj_hdr (progId := df.percProgId) hB h6 h3 (by decide) hnd6 hnd3 (len := 88) (Nat.le_refl _) (Nat.le_refl _) (h3_165 hF) hx).2.1 h
      · exact (op12_fee_disj_hdr (progId := df.percProgId) hB h6 h5 (by decide) hnd6 hnd5 (len := 88) (Nat.le_refl _) (Nat.le_refl _) (h5_165 hF) hx).2.2 h
      · exact (op12_fee_disj_hdr (progId := df.percProgId) hB h6 h3 (by decide) hnd6 hnd3 (len := 88) (Nat.le_refl _) (Nat.le_refl _) (h3_165 hF) hx).2.2 h
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨liqPfl, _, hNC7, hTail⟩
    have hNC6_eq : AccountView.nextCursor slotTP sFee = .ok (accPtr ACC_MEM_LO specs 7) sFee :=
      nextCursor_of_hdr_mem_eq
        (hSlot6Hdr slotTP ⟨by dsimp only [slotTP, specs]; exact Nat.le_refl _, by dsimp only [slotTP, specs]; have := hITP.2.1; omega⟩)
        (fun _ => by
          dsimp only [slotTP, specs]
          have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
          have hDL : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + ABI.accDataLenOffset).toNat =
              (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat + 80 := u64_add_toNat_noWrap (by have := hITP.2.1; omega)
          exact readU64_eq_of_memEqRange (by rw [hDL]; have := hITP.2.1; omega)
            fun x hx => hSlot6Hdr x (by dsimp only [slotTP, specs]; unfold inSpan at hx ⊢; rw [hDL] at hx; omega))
        (hv0.nextCursor_at (k := 6) (by rw [txAccSpecs_length]; exact h6))
    rw [hNC6_eq] at hNC7; cases hNC7
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨liqOwner, _, hNC8, hTail⟩
    have hNC7_eq : AccountView.nextCursor (accPtr ACC_MEM_LO specs 7) sFee = .ok (accPtr ACC_MEM_LO specs 8) sFee :=
      nextCursor_of_hdr_mem_eq
        ((hGeSlot_agrees 7 h7m (by omega) _ (Nat.le_refl _)).trans (hS0Mem _).symm)
        (fun hM => by
          dsimp only [specs] at hM ⊢
          have hnd7' : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; exact h7m)).isDup = false :=
            slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h7m) (of_decide_eq_true hM)
          have hIL' := serializeTx_slot_info c metas signers ix df.percProgId hB h7m hnd7'
          have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
          have hDL : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + ABI.accDataLenOffset).toNat =
              (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).toNat + 80 := u64_add_toNat_noWrap (by have := hIL'.2.1; omega)
          exact readU64_eq_of_memEqRange (by rw [hDL]; have := hIL'.2.1; omega) fun x hx =>
            (hGeSlot_agrees 7 h7m (by omega) x (by dsimp only [specs]; unfold inSpan at hx; rw [hDL] at hx; omega)).trans (hS0Mem x).symm)
        (hv0.nextCursor_at (k := 7) (by rw [txAccSpecs_length]; exact h7m))
    rw [hNC7_eq] at hNC8; cases hNC8
    rcases bind_pureM_ok (pureM_prog_requireNonDup _) hTail with ⟨_, hND7, hTail⟩
    rcases bind_pureM_ok (pureM_prog_requireNonDup _) hTail with ⟨_, hND8, hTail⟩
    have hnd7 : (specs[7]'(by rw [txAccSpecs_length]; exact h7m)).isDup = false := by
      have hEq7 : sFee.readU8 (accPtr ACC_MEM_LO specs 7) = sPre.readU8 (accPtr ACC_MEM_LO specs 7) :=
        hGeSlot_agrees 7 h7m (by omega) _ (Nat.le_refl _)
      have hR : s0.mem (accPtr ACC_MEM_LO specs 7) = ABI.nonDupMarker := by
        have hR0 := ((prog_requireNonDup_ok_iff ..).mp hND7).1
        change sFee.mem _ = _ at hR0
        change sFee.mem _ = sPre.mem _ at hEq7
        rw [hEq7, ← hS0Mem] at hR0; exact hR0
      exact slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h7m) hR
    have hIL := serializeTx_slot_info c metas signers ix df.percProgId hB h7m hnd7
    have hS7Eq : ∀ x, (accPtr ACC_MEM_LO specs 7).toNat ≤ x.toNat → sFee.mem x = sPre.mem x :=
      fun x hx => hGeSlot_agrees 7 h7m (by omega) x hx
    rcases bind_pureM_ok (pureM_prog_requireSigner _) hTail with ⟨_, _, hTail⟩
    rcases bind_pureM_ok (pureM_prog_requireWritable _) hTail with ⟨_, hW7, hTail⟩
    have hWrt7 : metaIsWritable metas (metas[7]'h7m).key = true := by
      have h2 : ABI.accIsWritableOffset.toNat = 2 := rfl
      have hWOff : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + ABI.accIsWritableOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).toNat + 2 := u64_add_toNat_noWrap (by have := hIL.2.1; omega)
      have hEq := hS7Eq (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + ABI.accIsWritableOffset) (by dsimp only [specs]; rw [hWOff]; omega)
      have hR := ((prog_requireWritable_ok_iff ..).mp hW7).1
      rw [show sFee.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + ABI.accIsWritableOffset) =
          sPre.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + ABI.accIsWritableOffset) from hEq] at hR
      exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h7m hnd7 hR
    rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hTail with ⟨_, _, hTail⟩
    rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hTail with ⟨_, hChk7, hTail⟩
    have hPidFee : readPubkey sFee (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = df.percProgId :=
      serializeTx_pidPtr_agree hB fun x hx => by
        have hDisjP := serializeTx_nonDup_disj_progId c metas signers ix df.percProgId hB h7m hnd7
        dsimp only [specs] at *
        exact hS7Eq x (by have := hDisjP.1; have := hx.1; omega)
    have ⟨lOp, hLGet, hLOwn, hLSz, hLMag⟩ :=
      slot_checkOwnedMagic_of_mem_eq hB h7m hnd7 (by decide) (fun x hx => hS7Eq x (by unfold inSpanNat at hx; exact hx.1)) hChk7 hPidFee
    have hLiveL : isLivePflAcct df.percProgId lOp := ⟨hLOwn, hLSz, hLMag⟩
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hTail with ⟨_, hReqL, hTail⟩
    have hDexL : acctPflDex lOp = (metas[0]'h0).key := by
      have hID := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
      have h8 : ABI.accKeyOffset.toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
      have hK8 : (AccountView.keyPtr slotD).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 8 := by
        dsimp only [slotD, specs]; unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by have := hID.2.1; omega)]; rfl
      have hK0 : readPubkey sFee (AccountView.keyPtr slotD) = (metas[0]'h0).key := by
        have hK1 : ∀ x, inSpan (AccountView.keyPtr slotD) 32 x → sFee.mem x = sPre.mem x := fun x hx => by
          dsimp only [slotD, dData, specs] at hx ⊢
          have hK8_0 : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat =
              (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 8 := by
            unfold AccountView.keyPtr; exact u64_add_toNat_noWrap (by have := hID.2.1; omega)
          have hD0 : ∀ {i0} (hi0 : i0 < metas.length) (hne : i0 ≠ 0) (hndI : ((txAccSpecs c metas signers)[i0]'(by rw [txAccSpecs_length]; exact hi0)).isDup = false) {sz : UInt64},
              sz.toNat ≤ (c.acctOrEmpty (metas[i0]'hi0).key).data.size → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i0)) sz x := fun {i0} hi0 hne hndI {sz} hFit hin => by
            have hI0' := serializeTx_slot_info c metas signers ix df.percProgId hB hi0 hndI
            have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hi0 h0 hne hndI hnd0
            have hD88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i0) (by have := hI0'.2.1; omega)
            have := hin.1; have := hin.2; have := hx.1; have := hx.2; rcases hDJ with h1' | h2' <;> omega
          have hNot0 : ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x := fun hin => by
            have hD88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hID.2.1; omega)
            have := hin.1; have := hx.2; omega
          exact hFeePreOut x fun hm2 => hm2.elim (fun hlt => by have := hID.1; have := hx.1; omega) fun hwf => by
            rcases hwf with h | h | h | ⟨hL, _⟩ | ⟨hF, h | h | h | h⟩
            · exact hNot0 h
            · exact hD0 h1 (by decide) hnd1 hMktFit h
            · exact hD0 h2 (by decide) hnd2 hPflFit h
            · cases hL
            · exact (op12_fee_disj_hdr (progId := df.percProgId) hB h0 h5 (by decide) hnd0 hnd5 (len := 32) (by rw [hK8_0]; omega) (by rw [hK8_0]; omega) (h5_165 hF) hx).1 h
            · exact (op12_fee_disj_hdr (progId := df.percProgId) hB h0 h3 (by decide) hnd0 hnd3 (len := 32) (by rw [hK8_0]; omega) (by rw [hK8_0]; omega) (h3_165 hF) hx).2.1 h
            · exact (op12_fee_disj_hdr (progId := df.percProgId) hB h0 h5 (by decide) hnd0 hnd5 (len := 32) (by rw [hK8_0]; omega) (by rw [hK8_0]; omega) (h5_165 hF) hx).2.2 h
            · exact (op12_fee_disj_hdr (progId := df.percProgId) hB h0 h3 (by decide) hnd0 hnd3 (len := 32) (by rw [hK8_0]; omega) (by rw [hK8_0]; omega) (h3_165 hF) hx).2.2 h
        exact (readPubkey_eq_of_memEqRange (by dsimp only [slotD, specs] at hK8 ⊢; rw [hK8]; have := hID.2.1; omega) hK1).trans hID.2.2.2.1
      have hlV0 := txSlot_spanValid df.percProgId hB h7m hnd7 hLGet (sz := PflOff.size) hLSz
      have hD88_7 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by have := hIL.2.1; omega)
      have hLD := (readPubkey_eq_of_memEqRange (hlV0.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide)).2.1
        fun x hx => hS7Eq x (by dsimp only [specs]; exact Nat.le_trans (by omega) (hlV0.inSpan_sub (by decide) hx).1)).trans
        (serializeTx_slot_readPubkey_at c metas signers ix df.percProgId hB h7m hnd7 hLGet PflOff.dex (by rw [hLSz]; decide))
      exact hLD.symm.trans (((prog_requireKeyEq_ok_iff ..).mp hReqL).1.symm.trans hK0)
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hTail with ⟨_, _, hTail⟩
    have hTail := bind_loadU64_ok hTail
    have ⟨_, hTail⟩ := bind_require_ok hTail
    let slotL := accPtr ACC_MEM_LO specs 7; let lData := AccountView.dataPtr slotL
    have hlV := txSlot_spanValid df.percProgId hB h7m hnd7 hLGet (sz := PflOff.size) hLSz
    have hDisjDL := txSlot_disj_data_any df.percProgId hB h0 h7m (by decide) hnd0 hnd7 (li := DexOff.size) (lj := PflOff.size)
      hDexFit (by change _ ≤ _; unfold Chain.acctOrEmpty; rw [hLGet, hLSz]; decide)
    have hDisjML := txSlot_disj_data_any df.percProgId hB h1 h7m (by decide) hnd1 hnd7 (li := MktOff.size) (lj := PflOff.size)
      hMktFit (by change _ ≤ _; unfold Chain.acctOrEmpty; rw [hLGet, hLSz]; decide)
    have hDisjPL := txSlot_disj_data_any df.percProgId hB h2 h7m (by decide) hnd2 hnd7 (li := PflOff.size) (lj := PflOff.size)
      hPflFit (by change _ ≤ _; unfold Chain.acctOrEmpty; rw [hLGet, hLSz]; decide)
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
    have hK1NW : (AccountView.keyPtr slotM).toNat + 32 ≤ 2 ^ 64 := by
      have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
      dsimp only [slotM, specs]; unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by have := hI1.2.1; omega)]; have := hI1.2.1; omega
    have hDisjK1_L : spansDisjoint lData PflOff.size (AccountView.keyPtr slotM) 32 := by
      dsimp only [lData, slotL, slotM, specs]
      have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
      have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h7m (by decide) hnd1 hnd7
      have hDL := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by have := hIL.2.1; omega)
      have hK8 : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 8 := by
        unfold AccountView.keyPtr; exact u64_add_toNat_noWrap (by have := hI1.2.1; omega)
      have hLS : (c.acctOrEmpty (metas[7]'h7m).key).data.size = 976 := by dsimp only [Chain.acctOrEmpty]; rw [hLGet, hLSz]; exact hPflS
      have hMS2 : (c.acctOrEmpty (metas[1]'h1).key).data.size = 464 := by dsimp only [Chain.acctOrEmpty]; rw [hMGet, hMSz]; exact hMktS
      unfold spansDisjoint; rcases hDJ with h1' | h2'
      · right; omega
      · left; omega
    have hFee_MKey : readPubkey sFee (AccountView.keyPtr slotM) = (metas[1]'h1).key := by
      have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
      dsimp only [slotM, specs] at hK1NW ⊢
      have hK8 : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 8 := by
        unfold AccountView.keyPtr; exact u64_add_toNat_noWrap (by have := hI1.2.1; omega)
      have hM0_disj : ∀ {i0} (hi0 : i0 < metas.length) (hne : i0 ≠ 1)
          (hndI : ((txAccSpecs c metas signers)[i0]'(by rw [txAccSpecs_length]; exact hi0)).isDup = false) {sz : UInt64},
          sz.toNat ≤ (c.acctOrEmpty (metas[i0]'hi0).key).data.size →
          ∀ x, inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) 32 x →
            ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i0)) sz x := fun {i0} hi0 hne hndI {sz} hFit x hx hin => by
        have hI0' := serializeTx_slot_info c metas signers ix df.percProgId hB hi0 hndI
        have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hi0 h1 hne hndI hnd1
        have hD88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i0) (by have := hI0'.2.1; omega)
        have := hin.1; have := hin.2; have := hx.1; have := hx.2; rcases hDJ with h1' | h2' <;> omega
      exact (readPubkey_eq_of_memEqRange hK1NW fun x hx => by
        have hNotM : ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x := fun hin => by
          have hD88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
          have := hin.1; unfold inSpan at hx; omega
        have hF_M := hFeeMem x fun hm2 => hm2.elim (fun hlt => by have := hI1.1; unfold inSpan at hx; omega) fun hff => by
          rcases hff with h | h | h | h | h | ⟨hF, h | h | h | h⟩
          · exact hM0_disj h0 (by decide) hnd0 hDexFit x hx (hdV.inSpan_sub (by decide) h)
          · exact hM0_disj h0 (by decide) hnd0 hDexFit x hx (hdV.inSpan_sub (by decide) h)
          · exact hM0_disj h2 (by decide) hnd2 hPflFit x hx (hfP.inSpan_sub (by decide) h)
          · exact hM0_disj h2 (by decide) hnd2 hPflFit x hx (hfP.inSpan_sub (by decide) h)
          · exact hM0_disj h2 (by decide) hnd2 hPflFit x hx (legPtrAt_inSpan_pfl hfP hIdx ((legPtrAt_spanValid hfP hIdx).inSpan_sub (by decide) h))
          · exact (op12_fee_disj_hdr (progId := df.percProgId) hB h1 h5 (by decide) hnd1 hnd5 (len := 32) (by rw [hK8]; omega) (by rw [hK8]; omega) (h5_165 hF) hx).1 h
          · exact (op12_fee_disj_hdr (progId := df.percProgId) hB h1 h3 (by decide) hnd1 hnd3 (len := 32) (by rw [hK8]; omega) (by rw [hK8]; omega) (h3_165 hF) hx).2.1 h
          · exact (op12_fee_disj_hdr (progId := df.percProgId) hB h1 h5 (by decide) hnd1 hnd5 (len := 32) (by rw [hK8]; omega) (by rw [hK8]; omega) (h5_165 hF) hx).2.2 h
          · exact (op12_fee_disj_hdr (progId := df.percProgId) hB h1 h3 (by decide) hnd1 hnd3 (len := 32) (by rw [hK8]; omega) (by rw [hK8]; omega) (h3_165 hF) hx).2.2 h
        have hS2_M := hS2Out012 x (by have := hI1.1; unfold inSpan at hx; omega)
          (fun h => hM0_disj h0 (by decide) hnd0 hDexFit x hx h)
          hNotM
          (fun h => hM0_disj h2 (by decide) hnd2 hPflFit x hx h)
        exact hF_M.trans hS2_M).trans hI1.2.2.2.1
    have hD88_7' := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 7) (by dsimp only [specs]; have := hIL.2.1; omega)
    exact op12_mode1_commit_case (h3 := h3) (h5 := h5) hB hAll hAllCoh hnd0 hnd1 hnd2 hnd3 hnd5 hnd7 hWrt0 hWrt1 hWrt2 hWrt7
      hDGet hLiveD hMGet hLiveMOp hDexMOp hMSz hPGet hLiveP hDexP hLGet hLiveL hDexL
      rfl rfl rfl rfl rfl rfl hIdx hdV hmV hfP hlV hDisjDM hDisjDP hDisjDL hDisjMP hDisjML hDisjPL
      hK1NW hDisjK1_L (fun x hx => hS7Eq x (by dsimp only [specs] at hD88_7' hx ⊢; omega))
      hSideRaw hRawClosePos (hSpFee.mono (by decide)) hFee_MKey hFee_SlotAct hFee_SlotMkt hFee_SlotSide hFee_SlotRaw
      hFee_SubLe hFee_F_Sum hFee_Mkt012 hFeePreOut hSplOwnersPre hFeeInfoPre rfl hTail
  · dsimp only [op12_tail_prog] at hTail
    simp only [hMode1, Bool.false_eq_true, ↓reduceIte] at hTail
    exact op12_mode0_commit_case (h3 := h3) (h5 := h5) hB hAll hAllCoh hnd0 hnd1 hnd2 hnd3 hnd5 hWrt0 hWrt1 hWrt2
      hDGet hLiveD hMGet hLiveMOp hDexMOp hMSz hPGet hLiveP hDexP rfl rfl rfl rfl rfl hIdx
      hdV hmV hfP hDisjDM hDisjDP hDisjMP hSideRaw hRawClosePos (hSpFee.mono (by decide))
      hFee_SlotAct hFee_SlotMkt hFee_SlotSide hFee_SlotRaw hFee_SubLe hFee_F_Sum hFee_Mkt012
      hFeePreOut hSplOwnersPre hFeeInfoPre rfl hTail

/-- **Gap §2.3b `Op 12` (`Program.handleLiquidate`) Preservation (`chainAllMktsSideRawSumInv_preserved_by_op12_liquidate`)**:
    Compiled `Program.handleLiquidate` preserves `ChainAllMktsSideRawSumInv df _ pflKeys` AND
    `ChainAllPflLegCoherent df _` across BOTH `mode = 0` (Pure ADL + WindDown bankrupt leg closure)
    AND `mode = 1` (Counterparty Takeover), including optional SPL token liquidation fee transfer! -/
theorem chainAllMktsSideRawSumInv_preserved_by_op12_liquidate
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave df.percProgId hCpi)
    (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey}
    (hAll : ChainAllMktsSideRawSumInv df c pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    {sPost : SvmState}
    (hRun : Program.handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    let c' := commitTx c metas signers sPost
    ChainAllMktsSideRawSumInv df c' pflKeys ∧ ChainAllPflLegCoherent df c' := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨s0, hS0Def⟩ : ∃ s0, s0 = serializeTxWithCpi c metas signers ix df.percProgId hCpi := ⟨_, rfl⟩
  have hS0Mem : ∀ x, s0.mem x = sPre.mem x := fun x => by rw [hS0Def]; rfl
  have hS0Sp : s0.stackSp = STACK_MEM_HI := by rw [hS0Def]; exact (serializeTx_resets_runtime c metas signers ix df.percProgId).1
  have hS0Cpi : s0.cpiHandler = hCpi := by rw [hS0Def]; rfl
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  have hv0 : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    @validSerializedInput_of_mem_eq sPre s0 _ _ _ (funext hS0Mem) hv
  let specs := txAccSpecs c metas signers
  have hRun' : Program.handleLiquidate ACC_MEM_LO s0 = .ok () sPost := by rw [hS0Def]; exact hRun
  unfold Program.handleLiquidate at hRun'
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨⟨nAcc, dex, ixSl, pidPtr⟩, sParse, hParse, hRun'⟩
  rw [hv0.parseIxOnly_valid] at hParse; cases hParse
  have ⟨hN7, hRun'⟩ := bind_require_ok hRun'
  have h7 : 7 ≤ metas.length := by
    have hGe7 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN7)
    have hLen := hB.1; have hM : MAX_TX_ACCOUNTS < 2 ^ 64 := by decide
    rw [txAccSpecs_length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hGe7; exact hGe7
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  have h4 : 4 < metas.length := by omega
  have h5 : 5 < metas.length := by omega
  have h6 : 6 < metas.length := by omega
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨mkt, _, hNC1, hRun'⟩; rw [hv0.nextCursor_at (k := 0) (by rw [txAccSpecs_length]; exact h0)] at hNC1; cases hNC1
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨pfl, _, hNC2, hRun'⟩; rw [hv0.nextCursor_at (k := 1) (by rw [txAccSpecs_length]; exact h1)] at hNC2; cases hNC2
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨liqTok, _, hNC3, hRun'⟩; rw [hv0.nextCursor_at (k := 2) (by rw [txAccSpecs_length]; exact h2)] at hNC3; cases hNC3
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨mint, _, hNC4, hRun'⟩; rw [hv0.nextCursor_at (k := 3) (by rw [txAccSpecs_length]; exact h3)] at hNC4; cases hNC4
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨vaultPda, _, hNC5, hRun'⟩; rw [hv0.nextCursor_at (k := 4) (by rw [txAccSpecs_length]; exact h4)] at hNC5; cases hNC5
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨tokProg, _, hNC6, hRun'⟩; rw [hv0.nextCursor_at (k := 5) (by rw [txAccSpecs_length]; exact h5)] at hNC6; cases hNC6
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND0, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND1, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND2, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND3, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND4, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND5, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hRun' with ⟨_, hND6, hRun'⟩
  have hnd0 : (specs[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false := slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h0) ((prog_requireNonDup_ok_iff ..).mp hND0).1
  have hnd1 : (specs[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false := slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h1) ((prog_requireNonDup_ok_iff ..).mp hND1).1
  have hnd2 : (specs[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false := slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h2) ((prog_requireNonDup_ok_iff ..).mp hND2).1
  have hnd3 : (specs[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false := slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h3) ((prog_requireNonDup_ok_iff ..).mp hND3).1
  have hnd5 : (specs[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false := slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h5) ((prog_requireNonDup_ok_iff ..).mp hND5).1
  have hnd6 : (specs[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false := slot_isDup_false_of_nonDup hv0 (by rw [txAccSpecs_length]; exact h6) ((prog_requireNonDup_ok_iff ..).mp hND6).1
  rcases bind_pureM_ok (loadOptU8_pure _ _ _) hRun' with ⟨mode, _, hRun'⟩
  have ⟨hModeLe, hRun'⟩ := bind_require_ok hRun'
  rcases bind_pureM_ok (loadOptU64_pure _ _ _) hRun' with ⟨reqQty, _, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun' with ⟨_, hW0, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun' with ⟨_, hW1, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRun' with ⟨_, hW2, hRun'⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 (by rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW0).1)
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 (by rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW1).1)
  have hWrt2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 (by rw [← hS0Mem]; exact ((prog_requireWritable_ok_iff ..).mp hW2).1)
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun' with ⟨_, hChk0, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun' with ⟨_, hChk1, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRun' with ⟨_, hChk2, hRun'⟩
  have hPidS0 : readPubkey s0 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = df.percProgId :=
    serializeTx_pidPtr_agree hB (fun x _ => hS0Mem x)
  have ⟨d, hDGet, hDOwn, hDSz, hDMag⟩ := slot_checkOwnedMagic_of_mem_eq hB h0 hnd0 (by decide) (fun x _ => hS0Mem x) hChk0 hPidS0
  have ⟨mOp, hMGet, hMOwn, hMSz, hMMag⟩ := slot_checkOwnedMagic_of_mem_eq hB h1 hnd1 (by decide) (fun x _ => hS0Mem x) hChk1 hPidS0
  have ⟨pOp, hPGet, hPOwn, hPSz, hPMag⟩ := slot_checkOwnedMagic_of_mem_eq hB h2 hnd2 (by decide) (fun x _ => hS0Mem x) hChk2 hPidS0
  have hLiveD : isLiveDexAcct df.percProgId d := ⟨hDOwn, hDSz, hDMag⟩
  have hLiveMOp : isLiveMktAcct df.percProgId mOp := ⟨hMOwn, hMSz, hMMag⟩
  have hLiveP : isLivePflAcct df.percProgId pOp := ⟨hPOwn, hPSz, hPMag⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, hReqM, hRun'⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, hReqP, hRun'⟩
  have hDexMOp : acctMktDex mOp = (metas[0]'h0).key := slot_mktDex_eq_of_requireKeyEq hB h0 h1 hnd0 hnd1 hMGet hMSz (fun x _ => hS0Mem x) hReqM
  have hDexP : acctPflDex pOp = (metas[0]'h0).key := slot_pflDex_eq_of_requireKeyEq hB h0 h2 hnd0 hnd2 hPGet hPSz (fun x _ => hS0Mem x) hReqP
  rcases bind_pureM_ok (pureM_checkDexVaultAndMint _ _ _ _) hRun' with ⟨_, hChkDVM, hRun'⟩
  have hTokKey0 : accKey s0 (accPtr ACC_MEM_LO specs 6) = splTokenProgId :=
    ((prog_checkDexVaultAndMint_ok_iff ..).mp hChkDVM).2.2.2.1
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hRun' with ⟨_, _, hRun'⟩
  have hRun' := bind_loadU8_ok hRun'
  have ⟨_, hRun'⟩ := bind_require_ok hRun'
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨curSlot, s1, hClk, hRun'⟩
  have hS0Room : StackRoom s0 2500 := ⟨by rw [hS0Sp]; decide, by rw [hS0Sp]; exact Nat.le_refl _⟩
  have ⟨_, hAcc01, hSt01⟩ := getClockSlot_step curSlot s0 s1 (hS0Room.mono (by decide)) hClk
  have hCpi1 : s1.cpiHandler = hCpi := (getClockSlot_cpiHandler hClk).trans hS0Cpi
  rcases bind_pureM_ok (checkOracleFresh_pure _ _) hRun' with ⟨_, _, hRun'⟩
  have hRun' := bind_loadU64_ok hRun'
  rcases bind_pureM_ok (findLegLoop_pure _ _ _) hRun' with ⟨slotIdx, hFind, hRun'⟩
  have ⟨hSlotLt, hRun'⟩ := bind_require_ok hRun'
  have hIdx : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotLt)
  have hFind_F := findLegLoop_found (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) _ 0 slotIdx s1 _ hFind hIdx
  have hLpAct1 : s1.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdx + LegOff.active) ≠ 0 := hFind_F.2.1
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRun' with ⟨_, hReqLegMkt, hRun'⟩
  have hRun' := bind_loadU8_ok hRun'
  have hRun' := bind_loadU64_ok hRun'
  have ⟨hSideRaw, hRun'⟩ := bind_require_ok hRun'
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hSideRaw
  let side : UInt8 := s1.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdx + LegOff.side)
  let rawB : UInt64 := s1.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdx + LegOff.rawBasis)
  have hRawBPos : 0 < rawB.toNat := hSideRaw.2
  rw [bind_ok_iff] at hRun'; rcases hRun' with ⟨shortfall, s2, hSet2, hRun'⟩
  let slotD := accPtr ACC_MEM_LO specs 0; let slotM := accPtr ACC_MEM_LO specs 1
  let slotP := accPtr ACC_MEM_LO specs 2; let slotTok := accPtr ACC_MEM_LO specs 3
  let slotV := accPtr ACC_MEM_LO specs 5; let slotTP := accPtr ACC_MEM_LO specs 6
  let dData := AccountView.dataPtr slotD; let mData := AccountView.dataPtr slotM
  let fData := AccountView.dataPtr slotP
  have hdV := txSlot_spanValid df.percProgId hB h0 hnd0 hDGet (sz := DexOff.size) hDSz
  have hmV := txSlot_spanValid df.percProgId hB h1 hnd1 hMGet (sz := MktOff.size) hMSz
  have hfP := txSlot_spanValid df.percProgId hB h2 hnd2 hPGet (sz := PflOff.size) hPSz
  have hDisjDM := txSlot_disj_data_any df.percProgId hB h0 h1 (by decide) hnd0 hnd1 (li := DexOff.size) (lj := MktOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hMSz]; decide)
  have hDisjDP := txSlot_disj_data_any df.percProgId hB h0 h2 (by decide) hnd0 hnd2 (li := DexOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hPGet, hPSz]; decide)
  have hDisjMP := txSlot_disj_data_any df.percProgId hB h1 h2 (by decide) hnd1 hnd2 (li := MktOff.size) (lj := PflOff.size)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hMGet, hMSz]; decide)
    (by change _ ≤ (c.acctOrEmpty _).data.size; unfold Chain.acctOrEmpty; rw [hPGet, hPSz]; decide)
  have hSp1 := hSt01.room_after (need := 2400) (hS0Room.mono (by decide))
  have hSet2_Sp := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot shortfall (mode == 0) s1 s2 hdV hmV hfP hIdx hDisjDM hDisjDP hDisjMP (hSp1.mono (by decide)) hSet2
  have hSet2_S := settleAndRefreshLeg_preserves_svm_side hdV hmV hfP hIdx hDisjDM hDisjDP hDisjMP (hSp1.mono (by decide)) hSet2
  have hSet2_F := settleAndRefreshLeg_preserves_slot_fields hdV hmV hfP hIdx hDisjDM hDisjDP hDisjMP (hSp1.mono (by decide)) hSet2
  have hSet2_Hdr := settleRefresh_preserves_hdrs hdV hmV hfP hDisjDM hDisjDP hDisjMP hIdx hSet2_Sp.1
  have hCpi2 : s2.cpiHandler = hCpi := (settleAndRefreshLeg_cpiHandler dData mData fData slotIdx curSlot shortfall (mode == 0) s1 s2 hSet2).trans hCpi1
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hS1Acc : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = sPre.mem x := fun x hx => (hAcc01 x (by omega)).trans (hS0Mem x)
  have hS2Out012 : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan dData DexOff.size x → ¬ inSpan mData MktOff.size x → ¬ inSpan fData PflOff.size x →
      s2.mem x = sPre.mem x := fun x hx hD hM hP => by
    refine (hSet2_Sp.1 x fun hm2 => hm2.elim (fun hlt => by omega) fun hsf => ?_).trans (hS1Acc x hx)
    rcases hsf with h | h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
    · exact hD (hdV.inSpan_sub (by decide) h)
    · exact hM (hmV.inSpan_sub (by decide) h)
    · exact hM (hmV.inSpan_sub (by decide) h)
    · exact hM (hmV.inSpan_sub (by decide) h)
    · exact hM (hmV.inSpan_sub (by decide) h)
    · exact hD (hdV.inSpan_sub (by decide) h)
    · exact hD (hdV.inSpan_sub (by decide) h)
    · exact hM (hmV.inSpan_sub (by decide) h)
    · exact hM (hmV.inSpan_sub (by decide) h)
    · rcases h with h | h | h | h
      · exact hD (hdV.inSpan_sub (by decide) h)
      · exact hM (hmV.inSpan_sub (by decide) h)
      · exact hM (hmV.inSpan_sub (by decide) h)
      · exact hM (hmV.inSpan_sub (by decide) h)
    · exact hP ((syncLegFootprint_sub_pflMut hfP hIdx h).subset_pfl hfP)
  have hITok := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hIVault := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hITP := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hAO : ABI.accDataOffset.toNat = 88 := rfl
  have hHdrDisj : ∀ {idx} (hidx : idx < metas.length) (hne0 : idx ≠ 0) (hne1 : idx ≠ 1) (hne2 : idx ≠ 2)
      (hndI : (specs[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false) {p len : UInt64},
      p.toNat + len.toNat ≤ (accPtr ACC_MEM_LO specs idx).toNat + 88 → (accPtr ACC_MEM_LO specs idx).toNat ≤ p.toNat →
      ∀ x, (inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ PflMutableFootprint fData x) → ¬ inSpan p len x := fun {idx} hidx hne0 hne1 hne2 hndI {p} {len} hUp hLo x hx hin => by
    dsimp only [specs] at hUp hLo
    have hD_any : ∀ {i0} (hi0 : i0 < metas.length) (hne : i0 ≠ idx) (hnd0' : (specs[i0]'(by rw [txAccSpecs_length]; exact hi0)).isDup = false)
        {sz : UInt64}, sz.toNat ≤ (c.acctOrEmpty (metas[i0]'hi0).key).data.size →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs i0)) sz x := fun {i0} hi0 hne hnd0' {sz} hFit hin0 => by
      dsimp only [specs] at hin0
      have hI0' := serializeTx_slot_info c metas signers ix df.percProgId hB hi0 hnd0'
      have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hi0 hidx hne hnd0' hndI
      have hD88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i0) (by have := hI0'.2.1; omega)
      have := hin0.1; have := hin0.2; have := hin.1; have := hin.2
      rcases hDJ with h1 | h2 <;> omega
    rcases hx with h | h | h
    · exact hD_any h0 hne0.symm hnd0 (by unfold Chain.acctOrEmpty; rw [hDGet, hDSz]; decide) h
    · exact hD_any h1 hne1.symm hnd1 (by unfold Chain.acctOrEmpty; rw [hMGet, hMSz]; decide) h
    · exact hD_any h2 hne2.symm hnd2 (by unfold Chain.acctOrEmpty; rw [hPGet, hPSz]; decide) (h.subset_pfl hfP)
  have hS2SlotHdr : ∀ {idx} (hidx : idx < metas.length) (hne0 : idx ≠ 0) (hne1 : idx ≠ 1) (hne2 : idx ≠ 2)
      (hndI : (specs[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false) {p len : UInt64},
      p.toNat + len.toNat ≤ (accPtr ACC_MEM_LO specs idx).toNat + 88 → (accPtr ACC_MEM_LO specs idx).toNat ≤ p.toNat →
      ∀ x, inSpan p len x → s2.mem x = sPre.mem x := fun {idx} hidx hne0 hne1 hne2 hndI {p} {len} hUp hLo x hx => by
    dsimp only [specs] at hUp hLo
    have hII := serializeTx_slot_info c metas signers ix df.percProgId hB hidx hndI
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hx.1; omega
    refine hS2Out012 x (Nat.le_trans (Nat.le_of_lt hSep) hxLo) (fun h => hHdrDisj hidx hne0 hne1 hne2 hndI hUp hLo x (Or.inl h) hx)
      (fun h => hHdrDisj hidx hne0 hne1 hne2 hndI hUp hLo x (Or.inr (Or.inl h)) hx)
      (fun h => ?_)
    have hDJ := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 hidx (Ne.symm hne2) hnd2 hndI
    have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
    have hD88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hI2.2.1; omega)
    have hFit : PflOff.size.toNat ≤ (c.acctOrEmpty (metas[2]'h2).key).data.size := by unfold Chain.acctOrEmpty; rw [hPGet, hPSz]; decide
    dsimp only [fData, slotP, specs] at h
    have := h.1; have := h.2; have := hx.1; have := hx.2
    rcases hDJ with h1 | h2' <;> omega
  have hTok2 : accKey s2 slotTP = splTokenProgId := by
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
    have hNW := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (by have := hITP.2.1; omega)
    have hNW32 : (AccountView.keyPtr slotTP).toNat + 32 ≤ 2 ^ 64 := by dsimp only [slotTP, specs]; rw [hNW]; have := hITP.2.1; omega
    have hK8 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + ABI.accKeyOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat + 8 :=
      u64_add_toNat_noWrap (by have := hITP.2.1; omega)
    have hEqPre : readPubkey s2 (AccountView.keyPtr slotTP) = readPubkey sPre (AccountView.keyPtr slotTP) :=
      readPubkey_eq_of_memEqRange hNW32 fun x hx =>
        hS2SlotHdr h6 (by decide) (by decide) (by decide) hnd6 (by dsimp only [slotTP, specs]; unfold AccountView.keyPtr; rw [hK8]; omega) (by dsimp only [slotTP, specs]; unfold AccountView.keyPtr; rw [hK8]; omega) x hx
    exact hEqPre.trans ((readPubkey_eq_of_memEqRange hNW32 fun x _ => (hS0Mem x).symm).trans hTokKey0)
  have hNoSlotHdr : ∀ x, (inSpan dData DexOff.size x ∨ PflMutableFootprint fData x) →
      ¬ inSpan (slotTP + ABI.accKeyOffset) 32 x ∧
      ¬ inSpan (slotV + ABI.accDataLenOffset) 8 x ∧ ¬ inSpan (slotTok + ABI.accDataLenOffset) 8 x ∧
      ¬ inSpan (slotV + ABI.accOwnerOffset) 32 x ∧ ¬ inSpan (slotTok + ABI.accOwnerOffset) 32 x := fun x hx => by
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl; have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have hK8 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + ABI.accKeyOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat + 8 := u64_add_toNat_noWrap (by have := hITP.2.1; omega)
    have hDLV : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 80 := u64_add_toNat_noWrap (by have := hIVault.2.1; omega)
    have hDLT : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + 80 := u64_add_toNat_noWrap (by have := hITok.2.1; omega)
    have hOV : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accOwnerOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 40 := u64_add_toNat_noWrap (by have := hIVault.2.1; omega)
    have hOT : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accOwnerOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + 40 := u64_add_toNat_noWrap (by have := hITok.2.1; omega)
    have hIn : inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ PflMutableFootprint fData x :=
      hx.elim Or.inl (fun h => Or.inr (Or.inr h))
    exact ⟨hHdrDisj h6 (by decide) (by decide) (by decide) hnd6 (by dsimp only [specs]; rw [hK8]; omega) (by dsimp only [specs]; rw [hK8]; omega) x hIn,
           hHdrDisj h5 (by decide) (by decide) (by decide) hnd5 (by dsimp only [specs]; rw [hDLV]; omega) (by dsimp only [specs]; rw [hDLV]; omega) x hIn,
           hHdrDisj h3 (by decide) (by decide) (by decide) hnd3 (by dsimp only [specs]; rw [hDLT]; omega) (by dsimp only [specs]; rw [hDLT]; omega) x hIn,
           hHdrDisj h5 (by decide) (by decide) (by decide) hnd5 (by dsimp only [specs]; rw [hOV]; omega) (by dsimp only [specs]; rw [hOV]; omega) x hIn,
           hHdrDisj h3 (by decide) (by decide) (by decide) hnd3 (by dsimp only [specs]; rw [hOT]; omega) (by dsimp only [specs]; rw [hOT]; omega) x hIn⟩
  have hSrcLen2 : s2.readU64 (slotV + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[5]'h5).key).data.size := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
    have hDLV : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 80 := u64_add_toNat_noWrap (by have := hIVault.2.1; omega)
    exact (readU64_eq_of_memEqRange (by dsimp only [slotV, specs]; rw [hDLV]; have := hIVault.2.1; omega) fun x hx =>
      hS2SlotHdr h5 (by decide) (by decide) (by decide) hnd5 (by dsimp only [specs]; rw [hDLV]; omega) (by dsimp only [specs]; rw [hDLV]; omega) x hx).trans hIVault.2.2.2.2.2.2.1
  have hDstLen2 : s2.readU64 (slotTok + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[3]'h3).key).data.size := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
    have hDLT : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + 80 := u64_add_toNat_noWrap (by have := hITok.2.1; omega)
    exact (readU64_eq_of_memEqRange (by dsimp only [slotTok, specs]; rw [hDLT]; have := hITok.2.1; omega) fun x hx =>
      hS2SlotHdr h3 (by decide) (by decide) (by decide) hnd3 (by dsimp only [specs]; rw [hDLT]; omega) (by dsimp only [specs]; rw [hDLT]; omega) x hx).trans hITok.2.2.2.2.2.2.1
  have hSp2 := hSet2_Sp.2.1.room_after (need := 2300) (hSp1.mono (by decide))
  have hFeeRes := handleLiquidate_fee_section
    (jp := op12_tail_prog specs (UInt64.ofNat ix.size) slotD slotM slotP slotTP dData mData fData
      slotIdx curSlot shortfall (s1.readU64 (mData + MktOff.marketId)) mode side)
    hPol hdV hfP hIdx hRawBPos hCpi2 (hSp2.mono (by decide)) hTok2
    ⟨hITP.1, by dsimp only [slotTP, specs]; have := hITP.2.1; omega⟩
    ⟨hIVault.1, by
      have hSz5 : (UInt64.ofNat (c.acctOrEmpty (metas[5]'h5).key).data.size).toNat = (c.acctOrEmpty (metas[5]'h5).key).data.size := by
        have := hIVault.2.1; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [hSrcLen2, hSz5]; have := hIVault.2.1; omega⟩
    ⟨hITok.1, by
      have hSz3 : (UInt64.ofNat (c.acctOrEmpty (metas[3]'h3).key).data.size).toNat = (c.acctOrEmpty (metas[3]'h3).key).data.size := by
        have := hITok.2.1; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [hDstLen2, hSz3]; have := hITok.2.1; omega⟩
    hNoSlotHdr hRun'
  rcases hFeeRes with ⟨hasFee, rawClose, freshCtx, sFee, hRawClosePos, hRawCloseLe, _, hStFee, _, hFeeOwners, hFeeMem, hTail⟩
  have hSpFee := hStFee.room_after (need := 1500) hSp2
  exact op12_post_fee_dispatch (h6 := h6) hB hAll hAllCoh hv0 hS0Mem hnd0 hnd1 hnd2 hnd3 hnd5 hnd6
    hWrt0 hWrt1 hWrt2 hDGet hDSz hLiveD hMGet hMSz hLiveMOp hDexMOp hPGet hPSz hLiveP hDexP
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hIdx hdV hmV hfP hDisjDM hDisjDP hDisjMP ⟨hIVault.1, hIVault.2.1⟩ ⟨hITok.1, hITok.2.1⟩
    hLpAct1 hReqLegMkt hSideRaw hRawClosePos hRawCloseLe
    ⟨hSet2_S.1, hSet2_S.2.1, hSet2_S.2.2.1, hSet2_S.2.2.2.1, hSet2_S.2.2.2.2.1, hSet2_S.2.2.2.2.2.2.2⟩
    hSet2_F rfl rfl hSet2_Hdr
    hS1Acc hS2Out012 hHdrDisj hS2SlotHdr hSrcLen2 hDstLen2 hSpFee hFeeOwners hFeeMem (mid := s1.readU64 (mData + MktOff.marketId)) hTail

/-- **Gap §2.3b Per-Market `Op 12` (`Program.handleLiquidate`) Preservation (`sideRawSumInv_preserved_by_op12_liquidate`)** -/
theorem sideRawSumInv_preserved_by_op12_liquidate
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave df.percProgId hCpi)
    (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey} {mktKey : Pubkey}
    (hAll : ChainAllMktsSideRawSumInv df c pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    {sPost : SvmState}
    (hRun : Program.handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    let c' := commitTx c metas signers sPost
    (∀ m', c'.accts mktKey = some m' → isLiveMktAcct df.percProgId m' → acctMktDex m' = df.dexKey →
      ChainMktSideRawSumInv df c' mktKey pflKeys) ∧ ChainAllPflLegCoherent df c' := by
  have ⟨hAll', hCoh'⟩ := chainAllMktsSideRawSumInv_preserved_by_op12_liquidate hPol hB hAll hAllCoh hRun
  exact ⟨fun m' hM' hLM' hDM' => hAll'.2.2 mktKey m' hM' hLM' hDM', hCoh'⟩

/-- Dispatch wrapper for `Op 12` (`IxOp.liquidate`) via `executeChainTxnWithCpi`. -/
theorem dispatch_liquidate_preserves_sideRawSumInv
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave df.percProgId hCpi)
    (hB : AgaveTxBounds c metas signers ix)
    {pflKeys : List Pubkey}
    (hAll : ChainAllMktsSideRawSumInv df c pflKeys) (hAllCoh : ChainAllPflLegCoherent df c)
    (hIxLen : 1 ≤ ix.size) (hIxOp : byteArrayRead ix 0 = IxOp.liquidate) :
    let c' := executeChainTxnWithCpi c df.percProgId Program.dispatch metas signers ix hCpi
    ChainAllMktsSideRawSumInv df c' pflKeys ∧ ChainAllPflLegCoherent df c' := by
  refine executeChainTxnWithCpi_preserves (Inv := fun ch => ChainAllMktsSideRawSumInv df ch pflKeys ∧ ChainAllPflLegCoherent df ch) ⟨hAll, hAllCoh⟩ fun sPost hDisp => ?_
  let sPre := serializeTx c metas signers ix df.percProgId
  let s0 := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  have hS0Mem : ∀ x, s0.mem x = sPre.mem x := fun _ => rfl
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  have hv0 : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    @validSerializedInput_of_mem_eq sPre s0 _ _ _ (funext hS0Mem) hv
  unfold Program.dispatch at hDisp
  rw [bind_ok_iff] at hDisp; rcases hDisp with ⟨⟨_, _, ixSl, _⟩, _, hP0, hDisp⟩
  rw [hv0.parseIxOnly_valid] at hP0; cases hP0
  have ⟨_, hDisp⟩ := bind_require_ok hDisp
  have hOp := bind_loadU8_ok hDisp
  have hIx0 : s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 0) = IxOp.liquidate := by
    change s0.mem _ = _; rw [u64_add_0, hS0Mem]
    have h := serializeTx_ix_readU8 c metas signers ix df.percProgId hB 0 hIxLen
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h; exact h.trans hIxOp
  rw [hIx0] at hOp
  simp only [show (IxOp.liquidate == IxOp.initDex) = false from by decide,
    show (IxOp.liquidate == IxOp.createMarket) = false from by decide,
    show (IxOp.liquidate == IxOp.updateOracle) = false from by decide,
    show (IxOp.liquidate == IxOp.initPortfolio) = false from by decide,
    show (IxOp.liquidate == IxOp.depositCollateral) = false from by decide,
    show (IxOp.liquidate == IxOp.withdrawCollateral) = false from by decide,
    show (IxOp.liquidate == IxOp.depositInsurance) = false from by decide,
    show (IxOp.liquidate == IxOp.withdrawInsurance) = false from by decide,
    show (IxOp.liquidate == IxOp.refreshLeg) = false from by decide,
    show (IxOp.liquidate == IxOp.trade) = false from by decide,
    show (IxOp.liquidate == IxOp.liquidate) = true from rfl,
    Bool.false_eq_true, ↓reduceIte] at hOp
  exact chainAllMktsSideRawSumInv_preserved_by_op12_liquidate hPol hB hAll hAllCoh hOp

end Percolator.Verify.ProofC_WindDownLiveness

