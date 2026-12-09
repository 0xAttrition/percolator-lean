import Percolator.Verify.TypedVaultSpecs
import Percolator.Verify.TypedWindDownAndLiveness
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.SymExec

namespace Percolator.Verify.TypedWindDownTrace

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.ChainLiveness
open LeanSVM.Input
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.StructFrameAuto
open Percolator.Verify.TypedWindDownAndLiveness
open Percolator.TypedAccounts

private theorem step_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {b : β} {s s1 s' : SvmState}
    (hm : m s = .ok a s1) (hf : f a s1 = .ok b s') : (m >>= f) s = .ok b s' :=
  (do_bind_ok_iff ..).mpr ⟨a, s1, hm, hf⟩

private theorem step_st8 {β : Type} {p o : UInt64} {v : UInt8} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f () (s.writeU8 (p + o) v) = .ok b s') : (storeU8 p o v >>= f) s = .ok b s' :=
  step_ok ((storeU8_ok_iff ..).mpr rfl) hf

private theorem step_st64 {β : Type} {p o v : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f () (s.writeU64 (p + o) v) = .ok b s') : (storeU64 p o v >>= f) s = .ok b s' :=
  step_ok ((storeU64_ok_iff ..).mpr rfl) hf

private theorem readbackAbove {s t : SvmState} {lo : UInt64}
    (h : ∀ x, lo.toNat ≤ x.toNat → t.mem x = s.mem x) :
    MemBelowBoundOr lo.toNat s t (fun _ => False) :=
  fun x hx => h x (Nat.le_of_not_gt (not_or.mp hx).1)

theorem op7_readU32_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 4 ≤ 2 ^ 64) : s2.readU32 p = s1.readU32 p :=
  (readbackAbove hEq).readU32_eq_of_disj hpLo hpNW (fun _ _ h => h)

theorem op7_readU64_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 8 ≤ 2 ^ 64) : s2.readU64 p = s1.readU64 p :=
  (readbackAbove hEq).readU64_eq_of_disj hpLo hpNW (fun _ _ h => h)

theorem op7_readPubkey_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 32 ≤ 2 ^ 64) : readPubkey s2 p = readPubkey s1 p :=
  (readbackAbove hEq).readPubkey_eq_of_disj hpLo hpNW (fun _ _ h => h)

/-! SPL Token v1 PDA-signed transfer liveness. -/

private theorem accountHeaderAbove {s t : SvmState} {a : AccountView}
    (h : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x)
    (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hi : a.toNat + 88 < 2 ^ 64) :
    t.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) ∧
    t.mem (a + ABI.accIsSignerOffset) = s.mem (a + ABI.accIsSignerOffset) ∧
    t.mem (a + ABI.accIsWritableOffset) = s.mem (a + ABI.accIsWritableOffset) := by
  have offset (off : UInt64) (fit : off.toNat + 1 ≤ 88) :
      (a + off).toNat = a.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have lenOff : ABI.accDataLenOffset.toNat = 80 := rfl
  have len := offset ABI.accDataLenOffset (by decide)
  have signer := offset ABI.accIsSignerOffset (by decide)
  have writable := offset ABI.accIsWritableOffset (by decide)
  exact ⟨op7_readU64_of_eqHi h (by omega) (by omega), h _ (by omega), h _ (by omega)⟩

private theorem memReadBytes_eq_of_mem_eq (m1 m2 : UInt64 → UInt8) (p : UInt64) (n : Nat)
    (hp : p.toNat + n ≤ 2 ^ 64) (hEq : ∀ x : UInt64, inSpanNat p n x → m1 x = m2 x) :
    memReadBytes m1 p n = memReadBytes m2 p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold memReadBytes
    have h0 := hEq p ⟨Nat.le_refl _, by omega⟩
    cases k with
    | zero => simp [memReadBytes, h0]
    | succ k' =>
      have h1 : (p + 1).toNat = p.toNat + 1 := by have : (1 : UInt64).toNat = 1 := rfl; rw [u64_add_toNat_noWrap (by
        omega), this]
      rw [h0, ih (p + 1) (by omega) (fun x hx => hEq x ⟨by have := hx.1; omega, by have := hx.2; omega⟩)]

private theorem writeInstruction_total (p pk mp nm dp dl : UInt64) (s : SvmState) :
    ∃ s', CPI.writeInstruction p pk mp nm dp dl s = .ok () s' := ⟨_, rfl⟩

private theorem offsetNat (base off : UInt64) (n : Nat) (val : off.toNat = n)
    (fit : base.toNat + n < 2 ^ 64) : (base + off).toNat = base.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), val]

private theorem offsetsNat (base a b : UInt64) (m n : Nat) (ha : a.toNat = m) (hb : b.toNat = n)
    (fit : base.toNat + (m + n) < 2 ^ 64) : (base + a + b).toNat = base.toNat + (m + n) := by
  have first := offsetNat base a m ha (by omega)
  rw [offsetNat (base + a) b n hb (by omega), first]
  omega

private def pda3Buffer {α : Type} (src mint dst auth : AccountView) (tag : UInt32)
    (key : Ptr) (bump : UInt8) (k : Ptr → Ptr → SolanaM α) : SolanaM α := do
  let p ← stackAlloc 104
  storeU64 p 0 src
  storeU64 p 8 mint
  storeU64 p 16 dst
  storeU64 p 24 auth
  let seed := p + 32
  let signers := p + 88
  let _ ← CPI.writePdaSigner3 seed tag key bump
  k p signers

/-- Modular spec for the 104-byte PDA-3 signer-seeds + `accs4` stack buffer written by
  `CPI.tokenTransferCheckedSigned`. -/
private theorem writePda3Sbuf_spec
    (s : SvmState) (src mint dst auth : AccountView) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8)
    (hSpLo : 104 ≤ s.stackSp.toNat) :
    let sbuf := s.stackSp - 104
    let seedBuf := sbuf + 32
    let seedsArr := sbuf + 40
    let signersArr := sbuf + 88
    ∃ stSbuf : SvmState,
      (∀ {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (sEnd : SvmState),
        k sbuf signersArr stSbuf = .ok r sEnd →
        pda3Buffer src mint dst auth tagU32 keySeedPtr bump k s = .ok r sEnd) ∧
      stSbuf.stackSp = sbuf ∧ stSbuf.cpiHandler = s.cpiHandler ∧
      stSbuf.callerProgramId = s.callerProgramId ∧ stSbuf.txDataAllocated = s.txDataAllocated ∧
      stSbuf.readU64 (sbuf + 0) = src ∧ stSbuf.readU64 (sbuf + 8) = mint ∧
      stSbuf.readU64 (sbuf + 16) = dst ∧ stSbuf.readU64 (sbuf + 24) = auth ∧
      stSbuf.readU32 seedBuf = tagU32 ∧ stSbuf.readU8 (seedBuf + 4) = bump ∧
      stSbuf.readU64 (seedsArr + 0) = seedBuf ∧ stSbuf.readU64 (seedsArr + 8) = 4 ∧
      stSbuf.readU64 (seedsArr + 16) = keySeedPtr ∧ stSbuf.readU64 (seedsArr + 24) = 32 ∧
      stSbuf.readU64 (seedsArr + 32) = seedBuf + 4 ∧ stSbuf.readU64 (seedsArr + 40) = 1 ∧
      stSbuf.readU64 (signersArr + 0) = seedsArr ∧ stSbuf.readU64 (signersArr + 8) = 3 ∧
      SymExec.MemBelowSpOr s stSbuf (fun _ => False) := by
  intro sbuf seedBuf seedsArr signersArr
  obtain ⟨t, run⟩ : ∃ t, pda3Buffer src mint dst auth tagU32 keySeedPtr bump
      (fun _ _ => pure ()) s = .ok () t := ⟨_, rfl⟩
  have metadata : t.stackSp = sbuf ∧ t.cpiHandler = s.cpiHandler ∧
      t.callerProgramId = s.callerProgramId ∧ t.txDataAllocated = s.txDataAllocated := by
    unfold pda3Buffer CPI.writePdaSigner3 at run
    cases run
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨sp, cpi, cid, alloc⟩ := metadata
  have extend {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (u : SvmState)
      (hk : k sbuf signersArr t = .ok r u) :
      pda3Buffer src mint dst auth tagU32 keySeedPtr bump k s = .ok r u := by
    unfold pda3Buffer CPI.writePdaSigner3 at run ⊢
    cases run
    exact hk
  unfold pda3Buffer CPI.writePdaSigner3 at run
  have hSpLt := s.stackSp.toNat_lt
  svm_symexec run
  have baseEq : sbuf = p := hp.symm
  have allocMem : s₁.mem = s.mem := by
    rw [hs₁]
    rfl
  simp only [seedBuf, seedsArr, signersArr, u64_add_assoc, UInt64.reduceAdd, u64_add_0] at *
  refine ⟨t, extend, sp, cpi, cid, alloc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try rw [baseEq]
    try simp only [seedBuf, seedsArr, signersArr, u64_add_assoc, UInt64.reduceAdd, u64_add_0]
    svm_frame_close

/-- Sub-lemma 2a: data (10 B at `buf + 328`) + 4 `SolAccountMeta`s (64 B at `buf + 40`). -/
private theorem bindTransferMetas {α : Type} (metas : Ptr) (src mint dst auth : AccountView)
    (k : SolanaM α) :
    (writeMetasList metas [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)] >>= fun _ => k) =
      (do
        CPI.writeMeta metas src 1 0
        CPI.writeMeta (metas + 16) mint 0 0
        CPI.writeMeta (metas + 32) dst 1 0
        CPI.writeMeta (metas + 48) auth 0 1
        k) := by
  simp only [writeMetasList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]

private theorem writeTransferCheckedDataMetas_spec
    (st : SvmState) (src mint dst auth : AccountView) (amount : UInt64) (dec : UInt8)
    (hSpLo : 344 ≤ st.stackSp.toNat) :
    let buf := st.stackSp - 344
    let metas := buf + 40; let data := buf + 328
    ∃ sm3 : SvmState,
      (∀ {α : Type} (k : Ptr → SolanaM α) (r : α) (sEnd : SvmState), k buf sm3 = .ok r sEnd →
        (do let b ← stackAlloc 344; let m := b + 40; let d := b + 328
            storeU8 d 0 12; storeU64 d 1 amount; storeU8 d 9 dec
            CPI.writeMeta m src 1 0; CPI.writeMeta (m + 16) mint 0 0
            CPI.writeMeta (m + 32) dst 1 0; CPI.writeMeta (m + 48) auth 0 1; k b) st = .ok r sEnd) ∧
      sm3.cpiHandler = st.cpiHandler ∧ sm3.callerProgramId = st.callerProgramId ∧ sm3.txDataAllocated =
        st.txDataAllocated ∧
      sm3.mem data = 12 ∧ sm3.readU64 (data + 1) = amount ∧ sm3.mem (data + 9) = dec ∧
      decodeCpiMetas sm3.mem metas 4 = expectedCpiMetasList [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)] ∧
      (∀ x : UInt64, ¬ inSpanNat metas 64 x → ¬ inSpanNat data 10 x → sm3.mem x = st.mem x) := by
  intro buf metas data
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have hBufN : buf.toNat = st.stackSp.toNat - 344 := u64_sub_toNat_noWrap (by omega)
  have hSpLt := st.stackSp.toNat_lt
  have hMN   : metas.toNat = buf.toNat + 40 := offsetNat buf 40 40 rfl (by omega)
  have hDN   : data.toNat = buf.toNat + 328 := offsetNat buf 328 328 rfl (by omega)
  have hD1N  : (data + 1).toNat = buf.toNat + 329 := offsetsNat buf 328 1 328 1 rfl rfl (by omega)
  have hD9N  : (data + 9).toNat = buf.toNat + 337 := offsetsNat buf 328 9 328 9 rfl rfl (by omega)
  let sD0 : SvmState := { st with stackSp := buf }
  let sD1 := sD0.writeU8 (data + 0) 12
  let sD2 := sD1.writeU64 (data + 1) amount
  let sD3 := sD2.writeU8 (data + 9) dec
  have width : (8 : UInt64).toNat = 8 := rfl
  have hDataF (x : UInt64) (hx : ¬ inSpanNat data 10 x) : sD3.mem x = st.mem x := by
    have h9 : x ≠ data + 9 := fun h => hx (h ▸ ⟨by omega, by omega⟩)
    have h1 : ¬ inSpan (data + 1) 8 x := fun ⟨lo, hi⟩ => hx ⟨by omega, by omega⟩
    have h0 : x ≠ data := fun h => hx (h ▸ ⟨by omega, by omega⟩)
    exact (mem_writeU8_ne sD2 _ _ _ h9).trans
      ((mem_writeU64_outside_span sD1 _ _ _ (by omega) h1).trans
        (mem_writeU8_ne sD0 _ _ _ (by simpa only [u64_add_0] using h0)))
  let entries : List (AccountView × UInt8 × UInt8) := [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]
  obtain ⟨sm3, hWrite⟩ : ∃ u, writeMetasList metas entries sD3 = .ok () u := ⟨_, rfl⟩
  have fit : metas.toNat + 16 * entries.length < 2 ^ 64 := by
    change metas.toNat + 64 < 2 ^ 64
    omega
  obtain ⟨_, cpi, caller, alloc, _, decoded, frame⟩ := writeMetasList_ok_spec entries metas sD3 sm3 fit hWrite
  have hDataP : ∀ x, inSpanNat data 10 x → sm3.mem x = sD3.mem x := fun x hx =>
    frame x (inSpanNat_disjoint_left (by omega : metas.toNat + 64 ≤ data.toNat) hx)
  refine ⟨sm3, ?_, cpi, caller, alloc, ?_, ?_, ?_, decoded, fun x hm hd => (frame x hm).trans (hDataF x hd)⟩
  · intro α k r sEnd hk
    refine bind_step ((stackAlloc_ok_iff 344 buf st sD0).mpr ⟨rfl, rfl⟩)
      (step_st8 (step_st64 (step_st8 ?_)))
    rw [← bindTransferMetas]
    exact bind_step (k := fun _ => k buf) hWrite hk
  · rw [hDataP data ⟨Nat.le_refl _, by omega⟩]
    exact (mem_writeU8_ne sD2 (data + 9) data dec (fun h => by have := congrArg UInt64.toNat h; omega)).trans
      ((mem_writeU64_outside_span sD1 (data + 1) data amount (by omega) (fun hin => by have := hin.1; omega)).trans
      (by dsimp only [sD1]; rw [u64_add_0]; exact mem_writeU8_same sD0 data 12))
  · have read1 := readU64_eq_of_memEqRange (s1 := sm3) (s2 := sD3) (a := data + 1)
      (by omega) (fun x ⟨lo, hi⟩ => hDataP x ⟨by omega, by omega⟩)
    have read2 := readU64_eq_of_memEqRange (s1 := sD3) (s2 := sD2) (a := data + 1)
      (by omega) (fun x hx => mem_writeU8_ne sD2 (data + 9) x dec (fun h => by
        subst h
        have := hx.2
        omega))
    exact read1.trans (read2.trans (SvmState.readU64_writeU64_same _ _ _))
  · rw [hDataP (data + 9) ⟨by omega, by omega⟩]; exact mem_writeU8_same sD2 (data + 9) dec

private theorem writeInfosBelowStack (accounts : List AccountView) (p : Ptr) (s0 s t : SvmState)
    (fit : p.toNat + 56 * accounts.length ≤ STACK_MEM_HI.toNat)
    (above : ∀ a ∈ accounts, STACK_MEM_HI.toNat ≤ a.toNat ∧ a.toNat + 88 < 2 ^ 64)
    (same : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = s0.mem x)
    (run : writeInfosList p accounts s = .ok () t) :
    t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
      t.txDataAllocated = s.txDataAllocated ∧
      decodeCpiInfos t.mem p accounts.length = expectedCpiInfosList s0 p accounts ∧
      memEqOutside t.mem s.mem (inSpanNat p (56 * accounts.length)) := by
  induction accounts generalizing p s t with
  | nil =>
    have h : SvmStep.ok () s = .ok () t := run
    cases h
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons a rest ih =>
    change (CPI.writeAccountInfo p a >>= fun _ => writeInfosList (p + 56) rest) s = _ at run
    obtain ⟨_, u, headRun, tailRun⟩ := (bind_ok_iff ..).mp run
    simp only [List.length_cons, Nat.mul_succ] at fit ⊢
    have limit := STACK_MEM_HI.toNat_lt
    have width : (56 : UInt64).toNat = 56 := rfl
    have next : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
    obtain ⟨_, hc, hp, ha, k, l, len, d, o, sg, wr, frame⟩ :=
      writeAccountInfo_ok_spec p a s u (by omega) headRun
    have base := above a (by simp)
    have hdr := accountHeaderAbove same base.1 base.2
    obtain ⟨tc, tp, ta, decoded, tailFrame⟩ := ih (p + 56) u t (by omega)
      (fun b hb => above b (List.mem_cons_of_mem _ hb))
      (fun x hx => (frame x (fun h => by have := h.2; omega)).trans (same x hx)) tailRun
    refine ⟨tc.trans hc, tp.trans hp, ta.trans ha, ?_, ?_⟩
    · rw [decodeCpiInfos, expectedCpiInfosList, decoded]
      have eq (off : UInt64) (hfit : off.toNat + 8 ≤ 56) :
          memReadU64 t.mem (p + off) = u.readU64 (p + off) := by
        have addr : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
        rw [memReadU64_eq_readU64]
        exact readU64_eq_of_memEqRange (by omega) fun x hx => tailFrame x fun ⟨lo, _⟩ => by
          have width : (8 : UInt64).toNat = 8 := rfl
          have hi := hx.2
          omega
      have byte (off : UInt64) (hfit : off.toNat < 56) : t.mem (p + off) = u.mem (p + off) := by
        have addr : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
        exact tailFrame _ (fun h => by have := h.1; omega)
      have firstWord := eq 0 (by decide)
      rw [u64_add_0] at firstWord
      simp only [expectedCpiInfo, firstWord, eq 8 (by decide), eq 16 (by decide), eq 24 (by decide),
        eq 32 (by decide), byte 48 (by decide), byte 49 (by decide), k, l, len, d, o, sg, wr,
        hdr.1, hdr.2.1, hdr.2.2]
    · intro x hx
      exact (tailFrame x fun h => hx ⟨by have := h.1; omega, by have := h.2; omega⟩).trans
        (frame x fun h => hx ⟨h.1, by have := h.2; omega⟩)

/-- Sub-lemma 2b: 4 `SolAccountInfo`s (224 B at `buf + 104`) + `SolInstruction` (40 B at `buf`). -/
private theorem writeTransferCheckedInfosIx_spec
    (sm3 : SvmState) (buf : Ptr) (tokProg src mint dst auth : AccountView)
    (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hSrcHi : STACK_MEM_HI.toNat ≤ src.toNat) (hSrcNW : src.toNat + 88 < 2 ^ 64)
    (hMintHi : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hDstHi : STACK_MEM_HI.toNat ≤ dst.toNat) (hDstNW : dst.toNat + 88 < 2 ^ 64)
    (hAuthHi : STACK_MEM_HI.toNat ≤ auth.toNat) (hAuthNW : auth.toNat + 88 < 2 ^ 64) :
    let metas := buf + 40
    let infos := buf + 104; let data := buf + 328
    ∃ sPre : SvmState,
      (∀ {α : Type} (k : Unit → SolanaM α) (r : α) (sEnd : SvmState), k () sPre = .ok r sEnd →
        (do CPI.writeAccountInfo infos src; CPI.writeAccountInfo (infos + 56) mint
            CPI.writeAccountInfo (infos + 112) dst; CPI.writeAccountInfo (infos + 168) auth
            CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10; k ()) sm3 = .ok r sEnd) ∧
      sPre.cpiHandler = sm3.cpiHandler ∧ sPre.callerProgramId = sm3.callerProgramId ∧ sPre.txDataAllocated =
        sm3.txDataAllocated ∧
      memReadU64 sPre.mem buf = AccountView.keyPtr tokProg ∧ memReadU64 sPre.mem (buf + 8) = metas ∧
      memReadU64 sPre.mem (buf + 16) = 4 ∧ memReadU64 sPre.mem (buf + 24) = data ∧ memReadU64 sPre.mem (buf + 32)
        = 10 ∧
      decodeCpiInfos sPre.mem infos 4 = expectedCpiInfosList sm3 infos [src, mint, dst, auth] ∧
      (∀ x : UInt64, ¬ inSpanNat buf 40 x → ¬ inSpanNat infos 224 x → sPre.mem x = sm3.mem x) := by
  intro metas infos data
  have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have width : (104 : UInt64).toNat = 104 := rfl
  have infosNat : infos.toNat = buf.toNat + 104 := u64_add_toNat_noWrap (by omega)
  let accounts := [src, mint, dst, auth]
  obtain ⟨mid, written⟩ : ∃ u, writeInfosList infos accounts sm3 = .ok () u := ⟨_, rfl⟩
  have accountBounds (a : AccountView) (ha : a ∈ accounts) :
      STACK_MEM_HI.toNat ≤ a.toNat ∧ a.toNat + 88 < 2 ^ 64 := by
    simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> constructor <;> assumption
  obtain ⟨hCpi, hCid, hAlloc, decoded, infoFrame⟩ :=
    writeInfosBelowStack accounts infos sm3 sm3 mid (by
      change infos.toNat + 224 ≤ _
      omega)
      accountBounds (fun _ _ => rfl) written
  obtain ⟨sPre, writeIx⟩ := writeInstruction_total buf (AccountView.keyPtr tokProg) metas 4 data 10 mid
  obtain ⟨_, iCpi, iCid, iAlloc, pk, mp, nm, dp, dl, ixFrame⟩ :=
    writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) writeIx
  have infosEq : decodeCpiInfos sPre.mem infos 4 = expectedCpiInfosList sm3 infos accounts :=
    (decodeCpiInfos_congr infos 4 (by omega) fun x hx => ixFrame x
      (inSpanNat_disjoint_left (by omega) hx)).trans decoded
  refine ⟨sPre, ?_, iCpi.trans hCpi, iCid.trans hCid, iAlloc.trans hAlloc, pk, mp, nm, dp, dl, infosEq,
    fun x hIx hInfo => (ixFrame x hIx).trans (infoFrame x hInfo)⟩
  · intro α k r sEnd hk
    have h := bind_step (k := fun _ => CPI.writeInstruction buf tokProg.keyPtr metas 4 data 10 >>= k)
      written (bind_step writeIx hk)
    simpa only [accounts, writeInfosList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd] using h

/-- Modular spec for the 344-byte `TransferChecked` CPI stack frame inside `CPI.cpiExecTransferChecked`. -/
private theorem writeTransferCheckedBuf_spec
    (st : SvmState) (tokProg src mint dst auth : AccountView) (amount : UInt64) (dec : UInt8)
    (hSpLo : 344 ≤ st.stackSp.toNat) (hSpHi : st.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSrcHi : STACK_MEM_HI.toNat ≤ src.toNat) (hSrcNW : src.toNat + 88 < 2 ^ 64)
    (hMintHi : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hDstHi : STACK_MEM_HI.toNat ≤ dst.toNat) (hDstNW : dst.toNat + 88 < 2 ^ 64)
    (hAuthHi : STACK_MEM_HI.toNat ≤ auth.toNat) (hAuthNW : auth.toNat + 88 < 2 ^ 64) :
    let buf := st.stackSp - 344
    let metas := buf + 40; let infos := buf + 104; let data := buf + 328
    ∃ sPre : SvmState,
      (∀ {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (sEnd : SvmState), k buf infos sPre = .ok r sEnd →
        (do let b ← stackAlloc 344; let m := b + 40; let inf := b + 104; let d := b + 328
            storeU8 d 0 12; storeU64 d 1 amount; storeU8 d 9 dec
            CPI.writeMeta m src 1 0; CPI.writeMeta (m + 16) mint 0 0
            CPI.writeMeta (m + 32) dst 1 0; CPI.writeMeta (m + 48) auth 0 1
            CPI.writeAccountInfo inf src; CPI.writeAccountInfo (inf + 56) mint
            CPI.writeAccountInfo (inf + 112) dst; CPI.writeAccountInfo (inf + 168) auth
            CPI.writeInstruction b (AccountView.keyPtr tokProg) m 4 d 10; k b inf) st = .ok r sEnd) ∧
      sPre.cpiHandler = st.cpiHandler ∧ sPre.callerProgramId = st.callerProgramId ∧ sPre.txDataAllocated =
        st.txDataAllocated ∧
      memReadU64 sPre.mem buf = AccountView.keyPtr tokProg ∧ memReadU64 sPre.mem (buf + 8) = metas ∧
      memReadU64 sPre.mem (buf + 16) = 4 ∧ memReadU64 sPre.mem (buf + 24) = data ∧ memReadU64 sPre.mem (buf + 32)
        = 10 ∧
      sPre.mem data = 12 ∧ memReadU64 sPre.mem (data + 1) = amount ∧ sPre.mem (data + 9) = dec ∧
      decodeCpiMetas sPre.mem metas 4 =
        [ { pubkeyPtr := AccountView.keyPtr src,  isWritable := true,  isSigner := false },
          { pubkeyPtr := AccountView.keyPtr mint, isWritable := false, isSigner := false },
          { pubkeyPtr := AccountView.keyPtr dst,  isWritable := true,  isSigner := false },
          { pubkeyPtr := AccountView.keyPtr auth, isWritable := false, isSigner := true  } ] ∧
      decodeCpiInfos sPre.mem infos 4 = expectedCpiInfosList st infos [src, mint, dst, auth] ∧
      (∀ x : UInt64, ¬ inSpanNat buf 344 x → sPre.mem x = st.mem x) := by
  intro buf metas infos data
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have hBufN : buf.toNat = st.stackSp.toNat - 344 := u64_sub_toNat_noWrap (by omega)
  have hSpLt := st.stackSp.toNat_lt
  have hMN   : metas.toNat = buf.toNat + 40 := offsetNat buf 40 40 rfl (by omega)
  have hIN   : infos.toNat = buf.toNat + 104 := offsetNat buf 104 104 rfl (by omega)
  have hDN   : data.toNat = buf.toNat + 328 := offsetNat buf 328 328 rfl (by omega)
  have hD1N  : (data + 1).toNat = buf.toNat + 329 := offsetsNat buf 328 1 328 1 rfl rfl (by omega)
  have hD9N  : (data + 9).toNat = buf.toNat + 337 := offsetsNat buf 328 9 328 9 rfl rfl (by omega)
  obtain ⟨sm3, hPart1, h1Cpi, h1Cid, h1Al, hD0, hD1, hD9, hMetas, h1F⟩ :=
    writeTransferCheckedDataMetas_spec st src mint dst auth amount dec hSpLo
  obtain ⟨sPre, hPart2, h2Cpi, h2Cid, h2Al, hPk, hMp, hNm, hDp, hDl, hInfos, h2F⟩ :=
    writeTransferCheckedInfosIx_spec sm3 buf tokProg src mint dst auth (by omega)
      hSrcHi hSrcNW hMintHi hMintNW hDstHi hDstNW hAuthHi hAuthNW
  change ∀ x : UInt64, ¬ inSpanNat metas 64 x → ¬ inSpanNat data 10 x → sm3.mem x = st.mem x at h1F
  change ∀ x : UInt64, ¬ inSpanNat buf 40 x → ¬ inSpanNat infos 224 x → sPre.mem x = sm3.mem x at h2F
  have hEqHi : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sm3.mem x = st.mem x := fun x hx =>
    h1F x (fun hin => by have := hin.2; omega) (fun hin => by have := hin.2; omega)
  have hSrcA := accountHeaderAbove hEqHi hSrcHi hSrcNW
  have hMintA := accountHeaderAbove hEqHi hMintHi hMintNW
  have hDstA := accountHeaderAbove hEqHi hDstHi hDstNW
  have hAuthA := accountHeaderAbove hEqHi hAuthHi hAuthNW
  have hMetasKeep : ∀ x, inSpanNat metas 64 x → sPre.mem x = sm3.mem x := fun x hx =>
    h2F x (inSpanNat_disjoint_left (by omega) hx) (inSpanNat_disjoint_right (by omega) hx)
  have hDataKeep : ∀ x, inSpanNat data 10 x → sPre.mem x = sm3.mem x := fun x hx =>
    h2F x (inSpanNat_disjoint_left (by omega) hx) (inSpanNat_disjoint_left (by omega) hx)
  refine ⟨sPre, fun k r sEnd hk => hPart1 (fun b => do
      let inf := b + 104
      CPI.writeAccountInfo inf src; CPI.writeAccountInfo (inf + 56) mint
      CPI.writeAccountInfo (inf + 112) dst; CPI.writeAccountInfo (inf + 168) auth
      CPI.writeInstruction b (AccountView.keyPtr tokProg) (b + 40) 4 (b + 328) 10; k b inf) r sEnd (hPart2 (fun _ =>
        k buf infos) r sEnd hk),
    h2Cpi.trans h1Cpi, h2Cid.trans h1Cid, h2Al.trans h1Al, hPk, hMp, hNm, hDp, hDl,
    (hDataKeep data ⟨Nat.le_refl _, by omega⟩).trans hD0,
    ?_,
    (hDataKeep (data + 9) ⟨by omega, by omega⟩).trans hD9, ?_, ?_,
    fun x hx => (h2F x (fun hin => hx (inSpanNat_sub_of_le (Nat.le_refl _) (by omega) hin))
        (fun hin => hx (inSpanNat_sub_of_le (by omega) (by omega) hin))).trans
      (h1F x (fun hin => hx (inSpanNat_sub_of_le (by omega) (by omega) hin))
        (fun hin => hx (inSpanNat_sub_of_le (by omega) (by omega) hin)))⟩
  · rw [memReadU64_eq_readU64, ← hD1]
    have width : (8 : UInt64).toNat = 8 := rfl
    exact readU64_eq_of_memEqRange (by omega) (fun x ⟨lo, hi⟩ => hDataKeep x ⟨by omega, by omega⟩)
  · rw [decodeCpiMetas_congr metas 4 (by omega) hMetasKeep, hMetas]
    rfl
  · rw [hInfos]
    simp only [expectedCpiInfosList, expectedCpiInfo, hSrcA.1, hSrcA.2.1, hSrcA.2.2,
      hMintA.1, hMintA.2.1, hMintA.2.2,
        hDstA.1, hDstA.2.1, hDstA.2.2, hAuthA.1, hAuthA.2.1, hAuthA.2.2]
    simp only [infos, u64_add_assoc, UInt64.reduceAdd]

/-- Prove `cpiSignedBySeeds` for a 3-seed PDA buffer written by `writePda3Sbuf_spec`. -/
private theorem pda3_signedBySeeds_ok
    (s stSbuf sPre : SvmState) (dex vaultPda : AccountView) (tagU32 : UInt32) (bump : UInt8) (sbuf : Ptr)
    (hCallerL : s.callerProgramId.length = 32) (hCidPre : sPre.callerProgramId = s.callerProgramId)
    (hSbufLo : 64 ≤ sbuf.toNat) (hSbufHi : sbuf.toNat + 104 ≤ STACK_MEM_HI.toNat)
    (hDexHi : STACK_MEM_HI.toNat ≤ dex.toNat) (hDexNW : dex.toNat + 88 < 2 ^ 64)
    (hVaultHi : STACK_MEM_HI.toNat ≤ vaultPda.toNat) (hVaultNW : vaultPda.toNat + 88 < 2 ^ 64)
    (hPreSbuf : ∀ x : UInt64, inSpanNat sbuf 104 x → sPre.mem x = stSbuf.mem x)
    (hPreAcc : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sPre.mem x = s.mem x)
    (hSbufTag : stSbuf.readU32 (sbuf + 32) = tagU32) (hSbufBump : stSbuf.mem (sbuf + 32 + 4) = bump)
    (hSbufSeed0 : stSbuf.readU64 (sbuf + 40 + 0) = sbuf + 32) (hSbufSeed1 : stSbuf.readU64 (sbuf + 40 + 8) = 4)
    (hSbufSeed2 : stSbuf.readU64 (sbuf + 40 + 16) = AccountView.keyPtr dex) (hSbufSeed3 : stSbuf.readU64 (sbuf + 40 +
      24) = 32)
    (hSbufSeed4 : stSbuf.readU64 (sbuf + 40 + 32) = sbuf + 32 + 4) (hSbufSeed5 : stSbuf.readU64 (sbuf + 40 + 40) = 1)
    (hSbufSig0 : stSbuf.readU64 (sbuf + 88 + 0) = sbuf + 40) (hSbufSig1 : stSbuf.readU64 (sbuf + 88 + 8) = 3)
    (hPda : pdaDerive (pda3SeedsBytes tagU32 (accKey s dex) bump) s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    cpiSignedBySeeds sPre.mem sPre.callerProgramId (AccountView.keyPtr vaultPda) (sbuf + 88) 1 = true := by
  have hStackHiN : STACK_MEM_HI.toNat = 0x300000000 := by decide
  let seedBuf := sbuf + 32
  let seedsArr := sbuf + 40
  let signersArr := sbuf + 88
  have hSeedN  : seedBuf.toNat = sbuf.toNat + 32 := offsetNat sbuf 32 32 rfl (by omega)
  have hSeed4N : (seedBuf + 4).toNat = sbuf.toNat + 36 := offsetsNat sbuf 32 4 32 4 rfl rfl (by omega)
  have hSeedsN : seedsArr.toNat = sbuf.toNat + 40 := offsetNat sbuf 40 40 rfl (by omega)
  have hSigN   : signersArr.toNat = sbuf.toNat + 88 := offsetNat sbuf 88 88 rfl (by omega)
  have hSig8N  : (signersArr + 8).toNat = sbuf.toNat + 96 := offsetsNat sbuf 88 8 88 8 rfl rfl (by omega)
  have hSa8N   : (seedsArr + 8).toNat = sbuf.toNat + 48 := offsetsNat sbuf 40 8 40 8 rfl rfl (by omega)
  have hSa16N  : (seedsArr + 16).toNat = sbuf.toNat + 56 := offsetsNat sbuf 40 16 40 16 rfl rfl (by omega)
  have hSa24N  : (seedsArr + 24).toNat = sbuf.toNat + 64 := offsetsNat sbuf 40 24 40 24 rfl rfl (by omega)
  have hSa32N  : (seedsArr + 32).toNat = sbuf.toNat + 72 := offsetsNat sbuf 40 32 40 32 rfl rfl (by omega)
  have hSa40N  : (seedsArr + 40).toNat = sbuf.toNat + 80 := offsetsNat sbuf 40 40 40 40 rfl rfl (by omega)
  have hRead : ∀ p : UInt64, sbuf.toNat ≤ p.toNat → p.toNat + 8 ≤ sbuf.toNat + 104 →
      memReadU64 sPre.mem p = stSbuf.readU64 p := fun p h1 h2 => by
    rw [memReadU64_eq_readU64]
    have width : (8 : UInt64).toNat = 8 := rfl
    exact readU64_eq_of_memEqRange (by omega) (fun x ⟨lo, hi⟩ => hPreSbuf x ⟨by omega, by omega⟩)
  have hNe0 (p : UInt64) (hp : 0 < p.toNat) : p ≠ 0 := by
    rintro rfl
    exact (Nat.lt_irrefl 0) hp
  have hSignersNe0 := hNe0 signersArr (by omega)
  have hSeedsNe0 := hNe0 seedsArr (by omega)
  have hSeedBufNe0 := hNe0 seedBuf (by omega)
  have hSeedBuf4Ne0 := hNe0 (seedBuf + 4) (by omega)
  have hDexKeyNe0 := hNe0 (AccountView.keyPtr dex) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  unfold cpiSignedBySeeds
  have hG1 : ((1 : UInt64) == 0 || (1 : UInt64) > MAX_CPI_SIGNERS || signersArr == 0) = false := by
    simp [beq_eq_false_iff_ne.mpr hSignersNe0, show ¬ ((1 : UInt64) > MAX_CPI_SIGNERS) by decide]
  rw [hG1, show (1 : UInt64).toNat = 1 from rfl]; unfold cpiSignedBySeedsLoop
  have hS0 : memReadU64 sPre.mem signersArr = seedsArr := by
    simpa [u64_add_0] using (hRead signersArr (by omega) (by omega)).trans (by rw [← u64_add_0 signersArr]; exact
      hSbufSig0)
  rw [hS0, (hRead (signersArr + 8) (by omega) (by omega)).trans hSbufSig1, hCidPre]
  have hG2 : ((3 : UInt64) > MAX_PDA_SEEDS || ((3 : UInt64) != 0 && seedsArr == 0) || s.callerProgramId.length != 32)
    = false := by
    simp [beq_eq_false_iff_ne.mpr hSeedsNe0, hCallerL, show ¬ ((3 : UInt64) > MAX_PDA_SEEDS) by decide]
  simp only [Bool.false_eq_true, ↓reduceIte, hG2, show (3 : UInt64).toNat = 3 from rfl]
  have hDecGroup : decodeSignerSeedGroup sPre.mem seedsArr 3 = some (pda3SeedsBytes tagU32 (accKey s dex) bump) := by
    unfold decodeSignerSeedGroup decodeSignerSeedGroup decodeSignerSeedGroup decodeSignerSeedGroup
    have hE1 : memReadU64 sPre.mem (seedsArr + 8) = 4 := (hRead (seedsArr + 8) (by omega) (by omega)).trans hSbufSeed1
    have hE2 : memReadU64 sPre.mem (seedsArr + 16) = AccountView.keyPtr dex := (hRead (seedsArr + 16) (by omega) (by
      omega)).trans hSbufSeed2
    have hE3 : memReadU64 sPre.mem (seedsArr + 24) = 32 := (hRead (seedsArr + 24) (by omega) (by omega)).trans
      hSbufSeed3
    have hE4 : memReadU64 sPre.mem (seedsArr + 32) = seedBuf + 4 := (hRead (seedsArr + 32) (by omega) (by
      omega)).trans hSbufSeed4
    have hE5 : memReadU64 sPre.mem (seedsArr + 40) = 1 := (hRead (seedsArr + 40) (by omega) (by omega)).trans hSbufSeed5
    have seedPtr : memReadU64 sPre.mem seedsArr = seedBuf :=
      (hRead seedsArr (by omega) (by omega)).trans (by simpa only [u64_add_0] using hSbufSeed0)
    rw [show seedsArr + 16 + 16 = seedsArr + 32 from u64_add_assoc _ _ _,
      show seedsArr + 16 + 8 = seedsArr + 24 from u64_add_assoc _ _ _,
      show seedsArr + 32 + 8 = seedsArr + 40 from u64_add_assoc _ _ _,
      seedPtr, hE1, hE2, hE3, hE4, hE5]
    have g1 : ((4 : UInt64) > MAX_PDA_SEED_LEN || ((4 : UInt64) != 0 && seedBuf == 0)) = false := by simp
      [beq_eq_false_iff_ne.mpr hSeedBufNe0, show ¬ ((4 : UInt64) > MAX_PDA_SEED_LEN) by decide]
    have g2 : ((32 : UInt64) > MAX_PDA_SEED_LEN || ((32 : UInt64) != 0 && AccountView.keyPtr dex == 0)) = false := by
      simp [beq_eq_false_iff_ne.mpr hDexKeyNe0, show ¬ ((32 : UInt64) > MAX_PDA_SEED_LEN) by decide]
    have g3 : ((1 : UInt64) > MAX_PDA_SEED_LEN || ((1 : UInt64) != 0 && seedBuf + 4 == 0)) = false := by simp
      [beq_eq_false_iff_ne.mpr hSeedBuf4Ne0, show ¬ ((1 : UInt64) > MAX_PDA_SEED_LEN) by decide]
    simp only [g1, g2, g3, Bool.false_eq_true, ↓reduceIte, show (4 : UInt64).toNat = 4 from rfl, show (32 :
      UInt64).toNat = 32 from rfl, show (1 : UInt64).toNat = 1 from rfl]
    have hb0 : memReadBytes sPre.mem seedBuf 4 = u32ToLeBytes tagU32 := by
      have preserve (x : UInt64) (hx : inSpanNat seedBuf 4 x) : sPre.mem x = stSbuf.mem x := by
        obtain ⟨lo, hi⟩ := hx
        exact hPreSbuf x ⟨by omega, by omega⟩
      rw [memReadBytes_eq_of_mem_eq sPre.mem stSbuf.mem seedBuf 4 (by omega) preserve]
      rw [memReadBytes_4_eq_u32ToLeBytes, memReadU32_eq_readU32, hSbufTag]
    have hb1 : memReadBytes sPre.mem (AccountView.keyPtr dex) 32 = pubkeyToBytes (accKey s dex) := by
      have hdk := keyPtr_toNat_of_lt (a := dex) (by omega)
      rw [memReadBytes_eq_of_mem_eq sPre.mem s.mem (AccountView.keyPtr dex) 32 (by omega)
        (fun x hx => hPreAcc x (by have := hx.1; omega))]
      exact memReadBytes_32_eq_pubkeyToBytes _ _
    have hb2 : memReadBytes sPre.mem (seedBuf + 4) 1 = [bump] := by
      unfold memReadBytes memReadBytes; rw [hPreSbuf (seedBuf + 4) ⟨by omega, by omega⟩, hSbufBump]
    rw [hb0, hb1, hb2]; simp [pda3SeedsBytes, List.append_assoc]
  rw [hDecGroup]
  have hvk := keyPtr_toNat_of_lt (a := vaultPda) (by omega)
  have hVk : memReadBytes sPre.mem (AccountView.keyPtr vaultPda) 32 = pubkeyToBytes (accKey s vaultPda) := by
    rw [memReadBytes_eq_of_mem_eq sPre.mem s.mem (AccountView.keyPtr vaultPda) 32 (by omega) (fun x hx => hPreAcc x
      (by have := hx.1; omega))]
    exact memReadBytes_32_eq_pubkeyToBytes _ _
  have hOff : LeanSVM.Ed25519.isOffCurveBytes (pubkeyToBytes (accKey s vaultPda)) = true :=
    (concreteIsOffCurvePda_iff_isOffCurveBytes (accKey s vaultPda)).mp hPdaOffCurve
  have hHash : Sha256.hash (pda3SeedsBytes tagU32 (accKey s dex) bump ++ (s.callerProgramId ++ pdaMarkerBytes)) =
      pubkeyToBytes (accKey s vaultPda) := by
    simpa [pdaDerive, List.append_assoc] using hPda
  rw [hVk, ← hPda]; simp [pdaDerive, hHash, hOff]

private def cpiExecTransferCheckedBody (tokProg : AccountView) (accs4Ptr : Ptr)
    (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  let source ← loadU64 accs4Ptr 0
  let mint ← loadU64 accs4Ptr 8
  let dest ← loadU64 accs4Ptr 16
  let auth ← loadU64 accs4Ptr 24
  let buf ← stackAlloc 344
  let metas := buf + 40; let infos := buf + 104; let data := buf + 328
  storeU8 data 0 12; storeU64 data 1 amount; storeU8 data 9 decimals
  CPI.writeMeta metas source 1 0; CPI.writeMeta (metas + 16) mint 0 0
  CPI.writeMeta (metas + 32) dest 1 0; CPI.writeMeta (metas + 48) auth 0 1
  CPI.writeAccountInfo infos source; CPI.writeAccountInfo (infos + 56) mint
  CPI.writeAccountInfo (infos + 112) dest; CPI.writeAccountInfo (infos + 168) auth
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let rc ← sysInvokeSignedC buf infos 4 signersPtr (if signersPtr == 0 then 0 else 1)
  SolanaM.require (rc == 0) rc

private theorem tokenTransferCheckedSigned_eq_body
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump
      : UInt8) :
    CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump =
    pda3Buffer src mint dst pda tagU32 keySeedPtr bump
      (fun sbuf signers => cpiExecTransferCheckedBody tokProg sbuf amt dec signers) := by
  simp only [CPI.tokenTransferCheckedSigned, pda3Buffer, CPI.writePdaSigner3, bind_assoc, pure_bind,
    u64_add_assoc, UInt64.reduceAdd]
  rfl

private theorem decodedDataLen (mem : UInt64 → UInt8) (p : Ptr) (n : Nat)
    {info : CpiAccountInfo} (member : info ∈ decodeCpiInfos mem p n) :
    memReadU64 mem (info.infoPtr + 16) = info.dataLen := by
  induction n generalizing p with
  | zero => cases member
  | succ n ih =>
    rw [decodeCpiInfos, List.mem_cons] at member
    exact member.elim (fun h => h ▸ rfl) (ih (p + 56))

private theorem cpiNoGrowth (mem next : UInt64 → UInt8) (inv : CpiInvocation) (infos : List CpiAccountInfo)
    (sizes : ∀ info ∈ infos, memReadU64 next (info.infoPtr + 16) = info.dataLen) :
    cpiTotalDataIncrease mem next inv infos = 0 := by
  induction infos with
  | nil => rfl
  | cons info rest ih =>
    simp [cpiTotalDataIncrease, sizes info List.mem_cons_self,
      ih (fun i hi => sizes i (List.mem_cons_of_mem _ hi)), UInt64.lt_irrefl]

/-- **Constructive SPL Token v1 PDA-Signed `TransferChecked` Liveness (`tokenTransferCheckedSigned_succeeds`)**:
    Directly executes compiled `LeanSVM.CPI.tokenTransferCheckedSigned` under `defaultCpiHandler`
    via `LeanSVM.Verify.defaultCpiHandler_splTransferChecked_succeeds` (ZERO assumed `SplTokenV1LivenessLaw`!). -/
theorem tokenTransferCheckedSigned_succeeds_agave
    {tokProg vaultPda mint destTok dex : AccountView}
    {amount : UInt64} {dec bump : UInt8} {tagU32 : UInt32} {s : SvmState}
    (hCpi        : s.cpiHandler = defaultCpiHandler)
    (hSpLo       : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTxAlloc    : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hCallerL : s.callerProgramId.length = 32)
    (hDexHi      : STACK_MEM_HI.toNat ≤ dex.toNat) (hDexNW : dex.toNat + 88 < 2 ^ 64)
    (hTokHi      : STACK_MEM_HI.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hVaultHi    : STACK_MEM_HI.toNat ≤ vaultPda.toNat) (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64)
    (hMintHi     : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64)
    (hDestHi     : STACK_MEM_HI.toNat ≤ destTok.toNat) (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64)
    (hVaultW     : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0)
    (hDestW      : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0)
    (hTokId      : accKey s tokProg = splTokenProgId)
    (hVaultOwn   : accOwner s vaultPda = splTokenProgId)
    (hMintOwn    : accOwner s mint = splTokenProgId)
    (hDestOwn    : accOwner s destTok = splTokenProgId)
    (hVaultSz    : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165)
    (hMintSz     : s.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hDestSz     : s.readU64 (destTok + ABI.accDataLenOffset) = 165)
    (hMintInit   : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hMintDec    : s.mem (AccountView.dataPtr mint + 44) = dec)
    (hVaultSt    : s.mem (AccountView.dataPtr vaultPda + 108) = 1)
    (hDestSt     : s.mem (AccountView.dataPtr destTok + 108) = 1)
    (hVaultMint  : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint)
    (hDestMint   : readPubkey s (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN    : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0)
    (hDestNN     : s.readU32 (AccountView.dataPtr destTok + 109) = 0)
    (hVaultAuth  : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hKeyNe      : accKey s vaultPda ≠ accKey s destTok)
    (hMintNeDest : accKey s mint ≠ accKey s destTok)
    (hDisjBal    : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hBal        : amount.toNat ≤ (splBalance s vaultPda).toNat)
    (hNoOv       : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64)
    (hPda        : pdaDerive (pda3SeedsBytes tagU32 (accKey s dex) bump) s.callerProgramId = pubkeyToBytes (accKey s
      vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s',
      CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec
        tagU32 (AccountView.keyPtr dex) bump s = .ok () s' ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x) := by
  have hStackHiN : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨stSbuf, hSbufRun, hSbufSp, hSbufCpi, hSbufCid, hSbufAlloc,
    hSbuf0, hSbuf8, hSbuf16, hSbuf24, hSbufTag, hSbufBump,
    hSbufSeed0, hSbufSeed1, hSbufSeed2, hSbufSeed3, hSbufSeed4, hSbufSeed5,
    hSbufSig0, hSbufSig1, hSbufFrame⟩ :=
    writePda3Sbuf_spec s vaultPda mint destTok vaultPda tagU32 (AccountView.keyPtr dex) bump (by omega)
  let sbuf := s.stackSp - 104
  let signersArr := sbuf + 88
  have hSbufNat : sbuf.toNat = s.stackSp.toNat - 104 :=
    u64_sub_toNat_noWrap (by change 104 ≤ s.stackSp.toNat; omega)
  have hSbufSpN : stSbuf.stackSp.toNat = sbuf.toNat := congrArg UInt64.toNat hSbufSp
  obtain ⟨sPre, hBufRun, hPreCpi, hPreCid, hPreAl, hIxPk, hIxMp, hIxNm, hIxDp, hIxDl,
    hDataOp, hDataAmt, hDataDec, hMetasDec, hInfosDec, hBufOut⟩ :=
    writeTransferCheckedBuf_spec stSbuf tokProg vaultPda mint destTok vaultPda amount dec
      (by omega) (by omega) hVaultHi (by omega) hMintHi (by omega) hDestHi (by omega) hVaultHi (by omega)
  let buf := stSbuf.stackSp - 344
  let metas := buf + 40; let infos := buf + 104; let data := buf + 328
  have hBufNat : buf.toNat = s.stackSp.toNat - 448 := by
    have h344 : (344 : UInt64).toNat = 344 := rfl
    change (stSbuf.stackSp - 344).toNat = _; rw [u64_sub_toNat_noWrap (by omega)]; omega
  have hSigN : signersArr.toNat = sbuf.toNat + 88 := by have : (88 : UInt64).toNat = 88 := rfl; rw
    [u64_add_toNat_noWrap (by omega), this]
  have hMetasN : metas.toNat = buf.toNat + 40 := offsetNat buf 40 40 rfl (by omega)
  have hInfosN : infos.toNat = buf.toNat + 104 := offsetNat buf 104 104 rfl (by omega)
  have hI56N   : (infos + 56).toNat = buf.toNat + 160 := offsetsNat buf 104 56 104 56 rfl rfl (by omega)
  have hI112N  : (infos + 112).toNat = buf.toNat + 216 := offsetsNat buf 104 112 104 112 rfl rfl (by omega)
  have hI168N  : (infos + 168).toNat = buf.toNat + 272 := offsetsNat buf 104 168 104 168 rfl rfl (by omega)
  have hStHi : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → stSbuf.mem x = s.mem x :=
    fun x hx => hSbufFrame x (fun h => h.elim (by omega) id)
  change ∀ x : UInt64, ¬ inSpanNat buf 344 x → sPre.mem x = stSbuf.mem x at hBufOut
  have hPreSbufEq (x : UInt64) (hx : inSpanNat sbuf 104 x) : sPre.mem x = stSbuf.mem x :=
    hBufOut x (fun hin => by have := hx.1; have := hin.2; omega)
  have hPreAccFrame : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sPre.mem x = s.mem x := fun x hx =>
    (hBufOut x (fun hin => by have := hin.2; omega)).trans (hStHi x hx)
  have hVaultAcc := accountHeaderAbove hStHi hVaultHi (by omega)
  have hMintAcc := accountHeaderAbove hStHi hMintHi (by omega)
  have hDestAcc := accountHeaderAbove hStHi hDestHi (by omega)
  have hSignedBySeeds := pda3_signedBySeeds_ok s stSbuf sPre dex vaultPda tagU32 bump sbuf
    hCallerL (hPreCid.trans hSbufCid) (by omega) (by omega) hDexHi hDexNW hVaultHi (by omega)
    hPreSbufEq hPreAccFrame hSbufTag hSbufBump hSbufSeed0 hSbufSeed1 hSbufSeed2 hSbufSeed3
    hSbufSeed4 hSbufSeed5 hSbufSig0 hSbufSig1 hPda hPdaOffCurve
  have hNe0 (p : UInt64) (hp : 0 < p.toNat) : p ≠ 0 := by
    rintro rfl
    exact (Nat.lt_irrefl 0) hp
  have hSignersNe0 := hNe0 signersArr (by omega)
  have hMetasNe0 := hNe0 metas (by omega)
  have hBufNe0 := hNe0 buf (by omega)
  have hInfosNe0 := hNe0 infos (by omega)
  have hVDataNat := dataPtr_toNat_of_lt (a := vaultPda) (by omega)
  have hMDataNat := dataPtr_toNat_of_lt (a := mint) (by omega)
  have hDDataNat := dataPtr_toNat_of_lt (a := destTok) (by omega)
  have hSrc64Nat : (AccountView.dataPtr vaultPda + 64).toNat = (AccountView.dataPtr vaultPda).toNat + 64 :=
    u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega)
  have hDst64Nat : (AccountView.dataPtr destTok + 64).toNat = (AccountView.dataPtr destTok).toNat + 64 :=
    u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega)
  have hPreKeyEq (a : AccountView) (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hi : a.toNat + 88 < 2 ^ 64) :
      readPubkey sPre (AccountView.keyPtr a) = accKey s a := by
    have hp := keyPtr_toNat_of_lt (a := a) (by omega)
    exact op7_readPubkey_of_eqHi hPreAccFrame (by omega) (by omega)
  have hPreOwnEq (a : AccountView) (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hi : a.toNat + 88 < 2 ^ 64) :
      readPubkey sPre (AccountView.ownerPtr a) = accOwner s a := by
    have hp := ownerPtr_toNat_of_lt (a := a) (by omega)
    exact op7_readPubkey_of_eqHi hPreAccFrame (by omega) (by omega)
  have hSrcBalPre : memReadU64 sPre.mem (AccountView.dataPtr vaultPda + 64) = splBalance s vaultPda := by
    rw [memReadU64_eq_readU64]; exact op7_readU64_of_eqHi hPreAccFrame (by omega) (by omega)
  have hDstBalPre : memReadU64 sPre.mem (AccountView.dataPtr destTok + 64) = splBalance s destTok := by
    rw [memReadU64_eq_readU64]; exact op7_readU64_of_eqHi hPreAccFrame (by omega) (by omega)
  let inv := decodeCpiInvocation sPre.mem buf infos 4 signersArr 1 sPre.callerProgramId sPre.txDataAllocated
  have hMetasList : decodeCpiMetas sPre.mem inv.metasPtr inv.metasLen.toNat =
      [ { pubkeyPtr := AccountView.keyPtr vaultPda, isWritable := true,  isSigner := false },
        { pubkeyPtr := AccountView.keyPtr mint,     isWritable := false, isSigner := false },
        { pubkeyPtr := AccountView.keyPtr destTok,  isWritable := true,  isSigner := false },
        { pubkeyPtr := AccountView.keyPtr vaultPda, isWritable := false, isSigner := true  } ] := by
    change decodeCpiMetas sPre.mem (memReadU64 sPre.mem (buf + 8)) (memReadU64 sPre.mem (buf + 16)).toNat = _
    rw [hIxMp, hIxNm, show (4 : UInt64).toNat = 4 from rfl]; exact hMetasDec
  let infoSrc : CpiAccountInfo :=
    { infoPtr := infos, keyPtr := AccountView.keyPtr vaultPda, lamportsPtr := vaultPda + ABI.accLamportsOffset,
      dataLen := 165, dataPtr := AccountView.dataPtr vaultPda, ownerPtr := AccountView.ownerPtr vaultPda,
      isSigner := s.mem (vaultPda + ABI.accIsSignerOffset) != 0, isWritable := true }
  let infoMint : CpiAccountInfo :=
    { infoPtr := infos + 56, keyPtr := AccountView.keyPtr mint, lamportsPtr := mint + ABI.accLamportsOffset,
      dataLen := 82, dataPtr := AccountView.dataPtr mint, ownerPtr := AccountView.ownerPtr mint,
      isSigner := s.mem (mint + ABI.accIsSignerOffset) != 0, isWritable := s.mem (mint + ABI.accIsWritableOffset) != 0 }
  let infoDst : CpiAccountInfo :=
    { infoPtr := infos + 112, keyPtr := AccountView.keyPtr destTok, lamportsPtr := destTok + ABI.accLamportsOffset,
      dataLen := 165, dataPtr := AccountView.dataPtr destTok, ownerPtr := AccountView.ownerPtr destTok,
      isSigner := s.mem (destTok + ABI.accIsSignerOffset) != 0, isWritable := true }
  let infoAuth : CpiAccountInfo :=
    { infoPtr := infos + 168, keyPtr := AccountView.keyPtr vaultPda, lamportsPtr := vaultPda + ABI.accLamportsOffset,
      dataLen := 165, dataPtr := AccountView.dataPtr vaultPda, ownerPtr := AccountView.ownerPtr vaultPda,
      isSigner := s.mem (vaultPda + ABI.accIsSignerOffset) != 0, isWritable := true }
  have hInfosList : inv.infos = [infoSrc, infoMint, infoDst, infoAuth] := by
    dsimp only [inv, decodeCpiInvocation]
    rw [show (4 : UInt64).toNat = 4 from rfl, hInfosDec]
    simp only [expectedCpiInfosList, expectedCpiInfo, u64_add_assoc, UInt64.reduceAdd,
        hVaultAcc.1, hVaultAcc.2.1, hVaultAcc.2.2, hMintAcc.1, hMintAcc.2.1, hMintAcc.2.2,
        hDestAcc.1, hDestAcc.2.1, hDestAcc.2.2, hVaultSz, hMintSz, hDestSz, bne_iff_ne.mpr hVaultW, bne_iff_ne.mpr
          hDestW]
    simp only [infoSrc, infoMint, infoDst, infoAuth, infos, buf, u64_add_assoc, UInt64.reduceAdd]
  have hNeVm : memEq32 sPre.mem (AccountView.keyPtr vaultPda) (AccountView.keyPtr destTok) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    apply hKeyNe
    rw [← hPreKeyEq vaultPda hVaultHi (by omega), ← hPreKeyEq destTok hDestHi (by omega)]
    exact (memEq32_iff_readPubkey ..).mp h
  have hNeMd : memEq32 sPre.mem (AccountView.keyPtr mint) (AccountView.keyPtr destTok) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    apply hMintNeDest
    rw [← hPreKeyEq mint hMintHi (by omega), ← hPreKeyEq destTok hDestHi (by omega)]
    exact (memEq32_iff_readPubkey ..).mp h
  have hPrivValid : cpiPrivilegesValid sPre.mem inv = true := by
    unfold cpiPrivilegesValid
    have hS : (inv.seedsLen > MAX_CPI_SIGNERS || (inv.seedsLen != 0 && inv.seedsPtr == 0)) = false := by
      dsimp only [inv, decodeCpiInvocation]
      simp [beq_eq_false_iff_ne.mpr hSignersNe0, show ¬ ((1 : UInt64) > MAX_CPI_SIGNERS) by decide]
    have hM : (inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0)) = false := by
      change (memReadU64 sPre.mem (buf + 16) > 255 || (memReadU64 sPre.mem (buf + 16) != 0 && memReadU64 sPre.mem
        (buf + 8) == 0)) = false
      rw [hIxNm, hIxMp]; change ((4 : UInt64) > 255 || ((4 : UInt64) != 0 && metas == 0)) = false
      simp [beq_eq_false_iff_ne.mpr hMetasNe0, show ¬ ((4 : UInt64) > 255) by decide]
    have hM0 : (inv.metasLen == 0) = false := by
      change (memReadU64 sPre.mem (buf + 16) == 0) = false
      rw [hIxNm]
      decide
    simp only [hS, hM, hM0, Bool.false_eq_true, ↓reduceIte, hMetasList, hInfosList, List.all_cons, List.all_nil,
      List.find?_cons, Bool.and_true, infoSrc, memEq32_self, hNeVm, Bool.not_true, Bool.false_or, Bool.not_false,
        Bool.true_or, Bool.true_and]
    have hSb : cpiSignedBySeeds sPre.mem inv.callerProgramId (AccountView.keyPtr vaultPda) inv.seedsPtr inv.seedsLen
      = true := hSignedBySeeds
    cases memEq32 sPre.mem (AccountView.keyPtr vaultPda) (AccountView.keyPtr mint) <;> simp [infoMint, infoDst,
      memEq32_self, hNeMd, hSb]
  have hM4 : (inv.metasLen == 0 || inv.metasPtr == 0) = false := by
    change (memReadU64 sPre.mem (buf + 16) == 0 || memReadU64 sPre.mem (buf + 8) == 0) = false
    rw [hIxNm, hIxMp]; change ((4 : UInt64) == 0 || metas == 0) = false; simp [beq_eq_false_iff_ne.mpr hMetasNe0]
  have hW0 : cpiCalleeIsWritable sPre.mem inv 0 infoSrc = true := by unfold cpiCalleeIsWritable; simp [infoSrc, hM4,
    hMetasList, memEq32_self]
  have hW2 : cpiCalleeIsWritable sPre.mem inv 2 infoDst = true := by unfold cpiCalleeIsWritable; simp [infoDst, hM4,
    hMetasList, memEq32_self]
  have hS3 : cpiCalleeIsSigner sPre.mem inv 3 infoAuth = true := by
    unfold cpiCalleeIsSigner
    have hSb : cpiSignedBySeeds sPre.mem inv.callerProgramId infoAuth.keyPtr inv.seedsPtr inv.seedsLen = true :=
      hSignedBySeeds
    simp [infoAuth, hM4, hMetasList, memEq32_self, hSb]
  have hSrcOwn : memEq32 sPre.mem infoSrc.ownerPtr inv.progKeyPtr = true := by
    dsimp only [infoSrc, inv, decodeCpiInvocation]
    rw [hIxPk, memEq32_iff_readPubkey, hPreOwnEq vaultPda hVaultHi (by omega), hPreKeyEq tokProg hTokHi hTokNW]
    exact hVaultOwn.trans hTokId.symm
  have hMintOwn' : memEq32 sPre.mem infoMint.ownerPtr inv.progKeyPtr = true := by
    dsimp only [infoMint, inv, decodeCpiInvocation]
    rw [hIxPk, memEq32_iff_readPubkey, hPreOwnEq mint hMintHi (by omega), hPreKeyEq tokProg hTokHi hTokNW]
    exact hMintOwn.trans hTokId.symm
  have hDstOwn : memEq32 sPre.mem infoDst.ownerPtr inv.progKeyPtr = true := by
    dsimp only [infoDst, inv, decodeCpiInvocation]
    rw [hIxPk, memEq32_iff_readPubkey, hPreOwnEq destTok hDestHi (by omega), hPreKeyEq tokProg hTokHi hTokNW]
    exact hDestOwn.trans hTokId.symm
  have preserve (a : AccountView) (off : UInt64) (lo : STACK_MEM_HI.toNat ≤ a.toNat)
      (hi : a.toNat + off.toNat + 32 ≤ 2 ^ 64) :
      STACK_MEM_HI.toNat ≤ (a + off).toNat ∧ (a + off).toNat + 32 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    exact ⟨by omega, by omega⟩
  have preserveData (a : AccountView) (width : Nat)
      (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hi : a.toNat + 88 + width < 2 ^ 64)
      (off : UInt64) (fit : off.toNat + 32 ≤ width) :
      STACK_MEM_HI.toNat ≤ (a.dataPtr + off).toNat ∧ (a.dataPtr + off).toNat + 32 ≤ 2 ^ 64 := by
    have h := dataPtr_toNat_of_lt (a := a) (by omega)
    exact preserve a.dataPtr off (by omega) (by omega)
  have mRead := preserveData mint 82 hMintHi hMintNW
  have vRead := preserveData vaultPda 165 hVaultHi hVaultNW
  have dRead := preserveData destTok 165 hDestHi hDestNW
  have hCpiOk := defaultCpiHandler_splTransferChecked_succeeds sPre.mem inv infoSrc infoMint infoDst infoAuth []
    (by
      rw [isSplTokenV1Inv_iff_readPubkey]
      change readPubkey sPre (memReadU64 sPre.mem buf) = _
      rwa [hIxPk, hPreKeyEq tokProg hTokHi hTokNW])
    (by
      change memReadU64 sPre.mem (buf + 32) ≥ 10
      rw [hIxDl]
      decide)
    (by
      change sPre.mem (memReadU64 sPre.mem (buf + 24)) = 12
      rwa [hIxDp])
    hInfosList hW0 hW2 hS3 hSrcOwn hMintOwn' hDstOwn rfl rfl rfl
    ((hPreAccFrame _ (mRead 45 (by decide)).1).trans hMintInit)
    (by
      dsimp only [inv, decodeCpiInvocation]
      rw [hIxDp, hDataDec]
      exact (hPreAccFrame _ (mRead 44 (by decide)).1).trans hMintDec)
    ((hPreAccFrame _ (vRead 108 (by decide)).1).trans hVaultSt)
    ((hPreAccFrame _ (dRead 108 (by decide)).1).trans hDestSt)
    (by
      dsimp only [infoSrc, infoMint]
      rw [memEq32_iff_readPubkey, op7_readPubkey_of_eqHi hPreAccFrame (by omega) (by omega), hVaultMint,
        hPreKeyEq mint hMintHi (by omega)])
    (by
      dsimp only [infoSrc, infoDst]
      rw [memEq32_iff_readPubkey, op7_readPubkey_of_eqHi hPreAccFrame (by omega) (by omega),
        op7_readPubkey_of_eqHi hPreAccFrame (by omega) (by omega), hVaultMint, hDestMint])
    (by
      dsimp only [infoSrc]
      rw [memReadU32_eq_readU32, op7_readU32_of_eqHi hPreAccFrame (vRead 109 (by decide)).1
        (Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 32) _) (vRead 109 (by decide)).2)]
      exact hVaultNN)
    (by
      dsimp only [infoDst]
      rw [memReadU32_eq_readU32, op7_readU32_of_eqHi hPreAccFrame (dRead 109 (by decide)).1
        (Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 32) _) (dRead 109 (by decide)).2)]
      exact hDestNN)
    (by
      dsimp only [infoSrc, infoAuth]
      have h := vRead 32 (by decide)
      rw [memEq32_iff_readPubkey, op7_readPubkey_of_eqHi hPreAccFrame h.1 h.2, hVaultAuth,
        hPreKeyEq vaultPda hVaultHi (by omega)])
    hNeVm hDisjBal (by dsimp only [infoSrc]; omega) (by dsimp only [infoDst]; omega)
    (by dsimp only [infoSrc, inv, decodeCpiInvocation]; rwa [hIxDp, hDataAmt, hSrcBalPre])
    (by dsimp only [infoDst, inv, decodeCpiInvocation]; rwa [hIxDp, hDataAmt, hDstBalPre])
  dsimp only [infoSrc, infoDst] at hCpiOk
  rw [show inv.dataPtr = data from hIxDp, hDataAmt, hSrcBalPre, hDstBalPre] at hCpiOk
  let proposedMem := memWriteU64 (memWriteU64 sPre.mem (AccountView.dataPtr vaultPda + 64) (splBalance s vaultPda -
    amount))
    (AccountView.dataPtr destTok + 64) (splBalance s destTok + amount)
  have hPropOut : ∀ x, ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x → ¬ inSpan (AccountView.dataPtr destTok
    + 64) 8 x → proposedMem x = sPre.mem x :=
    fun x hnv hnd => by dsimp only [proposedMem]; rw [memWriteU64_outside _ _ x _ (by omega) hnd, memWriteU64_outside
      _ _ x _ (by omega) hnv]
  have hGrowth0 : cpiTotalDataIncrease sPre.mem proposedMem inv inv.infos = 0 := by
    have hIL : ∀ p : Ptr, p.toNat + 24 ≤ STACK_MEM_HI.toNat → memReadU64 proposedMem (p + 16) = memReadU64
      sPre.mem (p + 16) := fun p hp => by
      have hp16 : (p + 16).toNat = p.toNat + 16 := by have : (16 : UInt64).toNat = 16 := rfl; rw
        [u64_add_toNat_noWrap (by omega), this]
      have hEq := readU64_eq_of_memEqRange (s1 := { sPre with mem := proposedMem }) (s2 := sPre) (a := p + 16) (by
        omega)
        (fun x hx => hPropOut x (inSpan_disjoint_right (by have : (8 : UInt64).toNat = 8 := rfl; omega) hx)
          (inSpan_disjoint_right (by have : (8 : UInt64).toNat = 8 := rfl; omega) hx))
      rw [memReadU64_eq_readU64, ← hEq]; rfl
    apply cpiNoGrowth
    intro info member
    have oldSize := decodedDataLen sPre.mem infos 4 member
    rw [← oldSize]
    rw [hInfosList] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;>
      apply hIL <;> dsimp only [infoSrc, infoMint, infoDst, infoAuth] <;> omega
  let windows := inv.infos.filterMap (cpiWriteWindowOf sPre.mem proposedMem inv)
  let nr := match sPre.cpiReturnDataHandler sPre.mem inv with
    | none => ([], [])
    | some (pid, rdata) => if rdata.isEmpty then ([], []) else (rdata, pid)
  let sPost : SvmState := { sPre with
    mem := fun a => if windows.any (·.contains a) then proposedMem a else sPre.mem a
    txDataAllocated := sPre.txDataAllocated + 0
    returnData := nr.1
    returnDataProgramId := nr.2
    cpiTrace := sPre.cpiTrace ++ [inv] }
  have hSysOk : sysInvokeSignedC buf infos 4 signersArr 1 sPre = .ok 0 sPost := by
    unfold sysInvokeSignedC
    have hBad : (buf == 0 || ((4 : UInt64) != 0 && infos == 0) || (4 : UInt64) > 255) = false := by
      simp [beq_eq_false_iff_ne.mpr hBufNe0, beq_eq_false_iff_ne.mpr hInfosNe0]
    simp only [hBad, Bool.false_eq_true, ↓reduceIte]
    change (if !cpiPrivilegesValid sPre.mem inv then _ else _) = _; rw [hPrivValid]
    have hCpiPre : sPre.cpiHandler = defaultCpiHandler := hPreCpi.trans (hSbufCpi.trans hCpi)
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hH : sPre.cpiHandler sPre.mem inv = (0, proposedMem) := by
      rw [hCpiPre]; exact hCpiOk.1
    dsimp only [inv] at hH
    simp only [hH, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hGrowth0]
    have hAllocOk : (sPre.txDataAllocated + 0 < sPre.txDataAllocated || sPre.txDataAllocated + 0 > MAX_TX_DATA_ALLOC)
      = false := by
      rw [u64_add_0, hPreAl, hSbufAlloc]; simp [UInt64.lt_irrefl, UInt64.not_lt.mpr hTxAlloc]
    simp only [hAllocOk, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hPostMemEq : ∀ a : UInt64, sPost.mem a = proposedMem a := fun a => by
    dsimp only [sPost, windows]; rw [filterMap_any_contains_eq_cpiAddrWritable]
    change (if cpiAddrWritable sPre.mem proposedMem inv a = true then proposedMem a else sPre.mem a) = proposedMem a
    by_cases hV : inSpan (AccountView.dataPtr vaultPda + 64) 8 a
    · have hWr := cpiAddrWritable_of_owned_data sPre.mem proposedMem inv infoSrc a (by rw [hInfosList]; simp)
        (cpiMetaAllowsWrite_of_calleeWritable sPre.mem inv 0 infoSrc hW0) hSrcOwn (by dsimp only [infoSrc]; decide)
        (by dsimp only [infoSrc]; apply UInt64.lt_iff_toNat_lt.mpr; rw [u64_sub_toNat_noWrap (by have := hV.1; omega)]
            have := hV.2
            have : (8 : UInt64).toNat = 8 := rfl; have : (165 : UInt64).toNat = 165 := rfl; omega)
      rw [hWr]; rfl
    · by_cases hD : inSpan (AccountView.dataPtr destTok + 64) 8 a
      · have hWr := cpiAddrWritable_of_owned_data sPre.mem proposedMem inv infoDst a (by rw [hInfosList]; simp)
          (cpiMetaAllowsWrite_of_calleeWritable sPre.mem inv 2 infoDst hW2) hDstOwn (by dsimp only [infoDst]; decide)
          (by dsimp only [infoDst]; apply UInt64.lt_iff_toNat_lt.mpr; rw [u64_sub_toNat_noWrap (by have := hD.1; omega)]
              have := hD.2
              have : (8 : UInt64).toNat = 8 := rfl; have : (165 : UInt64).toNat = 165 := rfl; omega)
        rw [hWr]; rfl
      · rw [hPropOut a hV hD]; split <;> rfl
  have hExecCpi : cpiExecTransferCheckedBody tokProg sbuf amount dec signersArr stSbuf = .ok () sPost := by
    have hSgLen : (if signersArr == 0 then (0 : UInt64) else 1) = 1 := by simp [beq_eq_false_iff_ne.mpr hSignersNe0]
    unfold cpiExecTransferCheckedBody
    refine step_ok ((loadU64_ok_iff ..).mpr ⟨hSbuf0.symm, rfl⟩) ?_
    refine step_ok ((loadU64_ok_iff ..).mpr ⟨hSbuf8.symm, rfl⟩) ?_
    refine step_ok ((loadU64_ok_iff ..).mpr ⟨hSbuf16.symm, rfl⟩) ?_
    refine step_ok ((loadU64_ok_iff ..).mpr ⟨hSbuf24.symm, rfl⟩) ?_
    apply hBufRun (fun b inf => do
      let rc ← sysInvokeSignedC b inf 4 signersArr (if signersArr == 0 then 0 else 1)
      SolanaM.require (rc == 0) rc) () sPost
    rw [hSgLen]
    exact step_ok hSysOk ((require_ok_iff ..).mpr ⟨rfl, rfl⟩)
  refine ⟨sPost, ?_, ?_, ?_, fun x hx hnv hnd => by
    rw [hPostMemEq x, hPropOut x hnv hnd, hPreAccFrame x hx]⟩
  · rw [tokenTransferCheckedSigned_eq_body]
    exact hSbufRun (fun sb sg => cpiExecTransferCheckedBody tokProg sb amount dec sg) () sPost hExecCpi
  · unfold splBalance SPL_TOKEN_AMOUNT_OFF
    rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := { sPre with mem := proposedMem })
      (by omega) (fun x _ => hPostMemEq x), ← memReadU64_eq_readU64]
    exact hCpiOk.2.1
  · unfold splBalance SPL_TOKEN_AMOUNT_OFF
    rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := { sPre with mem := proposedMem })
      (by omega) (fun x _ => hPostMemEq x), ← memReadU64_eq_readU64]
    exact hCpiOk.2.2


section Op7Steps

theorem op7_ld64 {β : Type} {p o : UInt64} {f : UInt64 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU64 (p + o)) s = .ok b s') : (loadU64 p o >>= f) s = .ok b s' :=
  bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) hf

theorem op7_ld8 {β : Type} {p o : UInt64} {f : UInt8 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU8 (p + o)) s = .ok b s') : (loadU8 p o >>= f) s = .ok b s' :=
  bind_step ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) hf

theorem op7_st64 {β : Type} {p o v : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f () (s.writeU64 (p + o) v) = .ok b s') : (storeU64 p o v >>= f) s = .ok b s' :=
  bind_step ((storeU64_ok_iff ..).mpr rfl) hf

theorem op7_req {β : Type} {c : Bool} {e : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hc : c = true) (hf : f () s = .ok b s') : (SolanaM.require c e >>= f) s = .ok b s' :=
  bind_step (guard hc) hf

/-- An all-flat portfolio passes the Op 7 freshness loop without touching state. -/
theorem op7_flatLoop (p ctx slot : UInt64) (rl : Bool) (s : SvmState)
    (flat : ∀ j : UInt64, j.toNat < 8 →
      (Leg.read s (Core.Kernels.legPtrAt p j)).active = 0 ∨
      (Leg.read s (Core.Kernels.legPtrAt p j)).side = SIDE_FLAT) :
    ∀ (k : Nat) (idx : UInt64), idx.toNat + k = 8 →
      Core.Kernels.checkAllLegsFreshLoop p ctx slot idx rl s = .ok () s := by
  intro k
  induction k with
  | zero =>
    intro idx hk
    have hGe : idx ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by change 8 ≤ idx.toNat; omega)
    unfold Core.Kernels.checkAllLegsFreshLoop
    simp only [hGe, ↓reduceDIte]
    rfl
  | succ k ih =>
    intro idx hk
    have hLt : idx.toNat < 8 := by omega
    have hNotGe : ¬ idx ≥ MAX_LEGS := fun h => by
      have := UInt64.le_iff_toNat_le.mp h
      change 8 ≤ idx.toNat at this
      omega
    have hAdd : (idx + 1).toNat = idx.toNat + 1 :=
      u64_add_toNat_noWrap (by change idx.toNat + 1 < 2 ^ 64; omega)
    have next := ih (idx + 1) (by omega)
    unfold Core.Kernels.checkAllLegsFreshLoop
    simp only [hNotGe, ↓reduceDIte]
    refine bind_step ((Leg.get_active_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rcases flat idx hLt with h | h
    · rw [h]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) next
    · by_cases hA : ((Leg.read s (Core.Kernels.legPtrAt p idx)).active != 0) = true
      · rw [ite_eq_left hA]
        refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
        rw [h]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) next
      · rw [ite_eq_right hA]
        exact bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) next

theorem op7_clock (s : SvmState) (hSpLo : 48 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hAlign : s.stackSp.toNat % 8 = 0) :
    ∃ s', Core.Kernels.getClockSlot s = .ok s.slot s' ∧
      s'.stackSp = s.stackSp - 40 ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  have hAcc : s.stackSp.toNat < ACC_MEM_LO.toNat := by
    have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    omega
  obtain ⟨s', hr⟩ : ∃ s', getClockSlotWithErr Err.invalidAccountData s = .ok s.slot s' :=
    ⟨_, (getClockSlotWithErr_ok_iff _ _ _ _ (by omega) hAcc hAlign).mpr ⟨rfl, rfl⟩⟩
  obtain ⟨_, _, hSp, hH, hC, hOut⟩ := getClockSlotWithErr_ok_spec (by omega) hAcc hAlign hr
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by omega)
  refine ⟨s', ?_, hSp, hH, hC, ?_, fun x hx => hOut x (fun hin => ?_)⟩
  · simpa only [Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64, u64_add_0] using hr
  · obtain ⟨_, hs'⟩ := (getClockSlotWithErr_ok_iff _ _ _ _ (by omega) hAcc hAlign).mp hr
    rw [hs']; rfl
  · unfold inSpan at hin
    rw [hSub, h40] at hin
    omega

theorem op7_legPtr_toNat (p j : UInt64) (hp : p.toNat + 976 ≤ 2 ^ 64) (hj : j.toNat < 8) :
    (Core.Kernels.legPtrAt p j).toNat = p.toNat + 144 + j.toNat * 104 := by
  change (p + PflOff.headerSize + j * PflOff.legStride).toNat = _
  have hHS : PflOff.headerSize.toNat = 144 := rfl
  have hLS : PflOff.legStride.toNat = 104 := rfl
  have hMul : (j * PflOff.legStride).toNat = j.toNat * 104 := by
    rw [UInt64.toNat_mul, hLS, Nat.mod_eq_of_lt (by omega)]
  rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), hHS, hMul]; omega),
    u64_add_toNat_noWrap (by omega), hHS, hMul]

theorem op7_checkOwnedMagic {acc : AccountView} {progId : Ptr} {exactLen : UInt64} {magic : UInt32}
    {err : UInt64} {s : SvmState}
    (hO : accOwner s acc = readPubkey s progId)
    (hL : s.readU64 (acc + ABI.accDataLenOffset) = exactLen)
    (hM : s.readU32 (AccountView.dataPtr acc + 0) = magic) :
    checkOwnedMagic acc progId exactLen magic err s = .ok () s := by
  unfold checkOwnedMagic
  exact bind_step (fwd_checkOwned acc progId exactLen s hO hL).run
    (fwd_checkMagic acc magic err s (by simpa only [u64_add_0] using! hM)).run

theorem op7_checkDexVault {dData : Ptr} {mint vaultPda tokProg : AccountView} {s : SvmState}
    (hT : s.mem tokProg = ABI.nonDupMarker) (hM : s.mem mint = ABI.nonDupMarker)
    (hV : s.mem vaultPda = ABI.nonDupMarker) (hTok : accKey s tokProg = splTokenProgId)
    (hMint : accKey s mint = readPubkey s (dData + DexOff.quoteMint))
    (hVault : accKey s vaultPda = readPubkey s (dData + DexOff.vaultPda)) :
    Core.Kernels.checkDexVaultAndMint dData mint vaultPda tokProg s = .ok () s := by
  unfold Core.Kernels.checkDexVaultAndMint
  exact bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hT, rfl⟩)
    (bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hM, rfl⟩)
    (bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hV, rfl⟩)
    (bind_step ((Percolator.Verify.TypedVaultSpecs.kernel_checkToken_iff _ _ _).mpr ⟨hTok, rfl⟩)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hMint, rfl⟩) ((requireKeyEq_ok_iff ..).mpr ⟨hVault, rfl⟩)))))

private def freshContext (progId : Ptr) : SolanaM Ptr := do
  let p ← stackAlloc Core.Kernels.FreshCtx.size
  Core.Kernels.FreshCtx.set_progId p progId
  Core.Kernels.FreshCtx.set_mktArr p 0
  Core.Kernels.FreshCtx.set_nArr p 0
  Core.Kernels.FreshCtx.set_trailStart p 0
  Core.Kernels.FreshCtx.set_trailCnt p 0
  pure p

private theorem freshContext_frame {progId p : Ptr} {s t : SvmState}
    (lo : 40 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : freshContext progId s = .ok p t) : MemStackOr s t (fun _ => False) := by
  unfold freshContext Core.Kernels.FreshCtx.set_progId Core.Kernels.FreshCtx.set_mktArr
    Core.Kernels.FreshCtx.set_nArr Core.Kernels.FreshCtx.set_trailStart Core.Kernels.FreshCtx.set_trailCnt at run
  change 40 ≤ s.stackSp.toNat at lo
  simp only [Core.Kernels.FreshCtx.size, Core.Kernels.FreshCtx.progIdOff,
    Core.Kernels.FreshCtx.mktArrOff, Core.Kernels.FreshCtx.nArrOff, Core.Kernels.FreshCtx.trailStartOff,
    Core.Kernels.FreshCtx.trailCntOff] at run
  svm_symexec run
  have memory : s₁.mem = s.mem := by
    rw [hs₁]
    rfl
  svm_frame_close

private theorem freshContext_continue {α : Type} {progId p : Ptr} {s t u : SvmState}
    {k : Ptr → SolanaM α} {r : α} (prep : freshContext progId s = .ok p t)
    (next : k p t = .ok r u) : (do
      let p ← stackAlloc Core.Kernels.FreshCtx.size
      Core.Kernels.FreshCtx.set_progId p progId
      Core.Kernels.FreshCtx.set_mktArr p 0
      Core.Kernels.FreshCtx.set_nArr p 0
      Core.Kernels.FreshCtx.set_trailStart p 0
      Core.Kernels.FreshCtx.set_trailCnt p 0
      k p) s = .ok r u := by
  simpa only [freshContext, bind_assoc, pure_bind] using bind_step prep next

set_option maxHeartbeats 1600000 in
/-- State-level Core Op 7 liveness on flat portfolios. -/
theorem op7_core_withdraw_flat
    {input : Ptr} {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    {trailStart : Ptr} {s : SvmState}
    (hParse      : parseStrict7Trail input PErr.aliasedAccounts s =
                     .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, trailStart, 0, ix, progId) s)
    (hCpi        : s.cpiHandler = defaultCpiHandler)
    (hSpLo       : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTxAlloc    : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hCallerL : s.callerProgramId.length = 32)
    (hDexHi      : STACK_MEM_HI.toNat ≤ dex.toNat) (hDexNW : dex.toNat + 88 + DexOff.size.toNat ≤ 2 ^ 64)
    (hPflHi      : STACK_MEM_HI.toNat ≤ pfl.toNat) (hPflNW : pfl.toNat + 88 + PflOff.size.toNat ≤ 2 ^ 64)
    (hTokHi      : STACK_MEM_HI.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hVaultHi    : STACK_MEM_HI.toNat ≤ vaultPda.toNat) (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64)
    (hMintHi     : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64)
    (hDestHi     : STACK_MEM_HI.toNat ≤ destTok.toNat) (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64)
    (hDisjDP     : spansDisjoint dex (88 + DexOff.size) pfl (88 + PflOff.size))
    (hDisjDV     : spansDisjoint dex (88 + DexOff.size) vaultPda (88 + 165))
    (hDisjDM     : spansDisjoint dex (88 + DexOff.size) mint (88 + 82))
    (hDisjDD     : spansDisjoint dex (88 + DexOff.size) destTok (88 + 165))
    (hDisjDT     : spansDisjoint dex (88 + DexOff.size) tokProg 88)
    (hDisjPV     : spansDisjoint pfl (88 + PflOff.size) vaultPda (88 + 165))
    (hDisjPM     : spansDisjoint pfl (88 + PflOff.size) mint (88 + 82))
    (hDisjPD     : spansDisjoint pfl (88 + PflOff.size) destTok (88 + 165))
    (hDisjPT     : spansDisjoint pfl (88 + PflOff.size) tokProg 88)
    (hDisjVD     : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hIxLen      : ix.len ≥ 9) (hAmtLoad : s.readU64 (ix.ptr + 1) = amount) (hAmtPos : amount > 0)
    (hOwnerSig   : s.mem (owner + ABI.accIsSignerOffset) ≠ 0)
    (hDexWr      : s.mem (dex + ABI.accIsWritableOffset) ≠ 0) (hPflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0)
    (hVaultWr    : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0) (hDestWr : s.mem (destTok +
      ABI.accIsWritableOffset) ≠ 0)
    (hDexOwn     : accOwner s dex = readPubkey s progId) (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) =
      DexOff.size)
    (hDexMagic   : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX)
    (hPflOwn     : accOwner s pfl = readPubkey s progId) (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) =
      PflOff.size)
    (hPflMagic   : s.readU32 (AccountView.dataPtr pfl + PflOff.magic) = MAGIC_PORTFOLIO)
    (hPflDex     : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hPflOwner   : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner))
    (hTokND      : s.mem tokProg = ABI.nonDupMarker) (hMintND : s.mem mint = ABI.nonDupMarker) (hVaultND : s.mem
      vaultPda = ABI.nonDupMarker)
    (hTokId      : accKey s tokProg = splTokenProgId)
    (hDexMint    : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint))
    (hDexVault   : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (hDestNeV    : accKey s destTok ≠ accKey s vaultPda) (hMintNeD : accKey s mint ≠ accKey s destTok)
    (hSpAlign    : s.stackSp.toNat % 8 = 0)
    (hFlat       : ∀ j : UInt64, j.toNat < 8 →
                     s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.active) = 0 ∨
                     s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.side) = SIDE_FLAT)
    (hCapGe      : amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat)
    (hNoOvTot    : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
                     (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64)
    (hImOk       : (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤
                     ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
                     (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat)
    (hTotCapGe   : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat)
    (hVaultBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat)
    (hVaultOwn   : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint = splTokenProgId) (hDestOwn :
      accOwner s destTok = splTokenProgId)
    (hVaultSz    : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165) (hMintSz : s.readU64 (mint +
      ABI.accDataLenOffset) = 82)
    (hDestSz     : s.readU64 (destTok + ABI.accDataLenOffset) = 165)
    (hMintInit   : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hMintDec    : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals))
    (hVaultSt    : s.mem (AccountView.dataPtr vaultPda + 108) = 1) (hDestSt : s.mem (AccountView.dataPtr destTok +
      108) = 1)
    (hVaultMint  : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint) (hDestMint : readPubkey s
      (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN    : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0) (hDestNN : s.readU32 (AccountView.dataPtr
      destTok + 109) = 0)
    (hVaultAuth  : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hSplBal     : amount.toNat ≤ (splBalance s vaultPda).toNat) (hSplNoOv : (splBalance s destTok).toNat +
      amount.toNat < 2 ^ 64)
    (hPda        : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex)
                     (s.mem (AccountView.dataPtr dex + DexOff.vaultBump))) s.callerProgramId = pubkeyToBytes (accKey
                       s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s',
      Core.VaultOps.handleWithdrawCollateral input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) = s.readU64 (AccountView.dataPtr pfl + PflOff.capital) -
        amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) = s.readU64 (AccountView.dataPtr dex +
        DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = s.readU64 (AccountView.dataPtr dex +
        DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
        ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x) := by
  have hStackHiN : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hDexSzN : DexOff.size.toNat = 136 := rfl
  have hPflSzN : PflOff.size.toNat = 976 := rfl
  have hDDataN := dataPtr_toNat_of_lt (a := dex) (by omega)
  have hFDataN := dataPtr_toNat_of_lt (a := pfl) (by omega)
  have hVDataN := dataPtr_toNat_of_lt (a := vaultPda) (by omega)
  have hMDataN := dataPtr_toNat_of_lt (a := mint) (by omega)
  have hTDataN := dataPtr_toNat_of_lt (a := destTok) (by omega)
  obtain ⟨sClk, hClkOk, hClkSp, hClkCpi, hClkCid, hClkAl, hClkHi⟩ := op7_clock s (by omega) hSpHi hSpAlign
  have clockSize : (40 : UInt64).toNat = 40 := rfl
  have hClkSpN : sClk.stackSp.toNat = s.stackSp.toNat - 40 := by
    rw [hClkSp, u64_sub_toNat_noWrap (by omega)]
    rfl
  let freshCtx : Ptr := sClk.stackSp - 40
  have hFcNat : freshCtx.toNat = s.stackSp.toNat - 80 := by
    change (sClk.stackSp - 40).toNat = _
    rw [u64_sub_toNat_noWrap (by omega), hClkSpN]
    rfl
  obtain ⟨sFresh, prep⟩ : ∃ t, freshContext progId sClk = .ok freshCtx t := ⟨_, rfl⟩
  have freshFrame := freshContext_frame (by omega) (by omega) prep
  have hFreshEqS (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sFresh.mem x = s.mem x :=
    (freshFrame x (fun h => h.elim (by omega) id)).trans (hClkHi x hx)
  have hFlatFc (j : UInt64) (hj : j.toNat < 8) :
      (Leg.read sFresh (Core.Kernels.legPtrAt pfl.dataPtr j)).active = 0 ∨
      (Leg.read sFresh (Core.Kernels.legPtrAt pfl.dataPtr j)).side = SIDE_FLAT := by
    have legAddr := op7_legPtr_toNat pfl.dataPtr j (by omega) hj
    have addr (off : UInt64) (fit : off.toNat < 104) :
        STACK_MEM_HI.toNat ≤ (Core.Kernels.legPtrAt pfl.dataPtr j + off).toNat := by
      rw [u64_add_toNat_noWrap (by omega), legAddr]
      omega
    rcases hFlat j hj with h | h
    · exact Or.inl ((hFreshEqS _ (addr LegOff.active (by decide))).trans h)
    · exact Or.inr ((hFreshEqS _ (addr LegOff.side (by decide))).trans h)
  have hFreshOk := op7_flatLoop _ freshCtx s.slot true sFresh hFlatFc 8 0 rfl
  have hFreshMeta : sFresh.stackSp = freshCtx ∧ sFresh.cpiHandler = sClk.cpiHandler ∧
      sFresh.callerProgramId = sClk.callerProgramId ∧ sFresh.txDataAllocated = sClk.txDataAllocated := by
    unfold freshContext at prep
    cases prep
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hFreshSp, hFreshCpi, hFreshCid, hFreshAl⟩ := hFreshMeta
  have hFreshNat : sFresh.stackSp.toNat = freshCtx.toNat := congrArg UInt64.toNat hFreshSp
  have hFreshSpLo : 512 ≤ sFresh.stackSp.toNat := by omega
  let freeCap := s.readU64 (AccountView.dataPtr pfl + PflOff.capital)
  let remFree := freeCap - amount
  let lockedMm := s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)
  let totIm := s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)
  let totCapDex := s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)
  let vBalDex := s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)
  have hRdF : ∀ b off : UInt64, STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + off.toNat + 8 ≤ 2 ^ 64 →
    sFresh.readU64 (b + off) = s.readU64 (b + off) :=
    fun b off hb hnw => by
      have sum : (b + off).toNat = b.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      exact op7_readU64_of_eqHi hFreshEqS (by omega) (by omega)
  have hRemNat : remFree.toNat = freeCap.toNat - amount.toNat := u64_sub_toNat_noWrap hCapGe
  have hTotBound : remFree.toNat + lockedMm.toNat < 2 ^ 64 := by
    rw [hRemNat]
    exact hNoOvTot
  have hTotGeIm : remFree + lockedMm ≥ totIm := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [u64_add_toNat_noWrap hTotBound, hRemNat]
    exact hImOk
  let sW1 := sFresh.writeU64 (AccountView.dataPtr pfl + PflOff.capital) remFree
  let sW2 := sW1.writeU64 (AccountView.dataPtr dex + DexOff.totalCapital) (totCapDex - amount)
  let sW3 := sW2.writeU64 (AccountView.dataPtr dex + DexOff.vaultBalance) (vBalDex - amount)
  have hPflCapN : (AccountView.dataPtr pfl + PflOff.capital).toNat = pfl.toNat + 176 := by
    have off : PflOff.capital.toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), hFDataN, off]
  have hDexTCN : (AccountView.dataPtr dex + DexOff.totalCapital).toNat = dex.toNat + 184 := by
    have off : DexOff.totalCapital.toNat = 96 := rfl
    rw [u64_add_toNat_noWrap (by omega), hDDataN, off]
  have hDexVBN : (AccountView.dataPtr dex + DexOff.vaultBalance).toNat = dex.toNat + 176 := by
    have off : DexOff.vaultBalance.toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), hDDataN, off]
  have hW3Out : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x → ¬ inSpan (AccountView.dataPtr dex +
        DexOff.vaultBalance) 8 x →
      sW3.mem x = s.mem x := fun x hx hnp hnt hnv => by
    dsimp only [sW3, sW2, sW1]; rw [mem_writeU64_outside_span _ _ _ _ (by omega) hnv, mem_writeU64_outside_span _ _ _
      _ (by omega) hnt, mem_writeU64_outside_span _ _ _ _ (by omega) hnp]; exact hFreshEqS x hx
  have hDsz : (88 + DexOff.size).toNat = 224 := (by decide)
  have hPsz : (88 + PflOff.size).toNat = 1064 := (by decide)
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have hDexNotPflCap : ∀ x, inSpan dex (88 + DexOff.size) x → ¬ inSpan (AccountView.dataPtr pfl +
    PflOff.capital) 8 x := fun x hx hin => by
    have := hx.1
    have := hx.2; have := hin.1; have := hin.2; rcases hDisjDP with h | h <;> omega
  have hSubTC : Dex.sub_totalCapital (AccountView.dataPtr dex) amount Err.arithmeticOverflow sW1 = .ok (totCapDex -
    amount) sW2 := by
    have hEq : sW1.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) = totCapDex := readU64_eq_of_memEqRange
      (by omega) fun x hx => by
      dsimp only [sW1]; rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hDexNotPflCap x ⟨by have := hx.1; omega,
        by have := hx.2; omega⟩)]; exact hFreshEqS x (by have := hx.1; omega)
    have enough : amount.toNat ≤ (sW1.readU64 (dex.dataPtr + DexOff.totalCapital)).toNat :=
      hEq.symm ▸ hTotCapGe
    simpa only [hEq] using!
      (fwd_subU64AtErr dex.dataPtr DexOff.totalCapital amount Err.arithmeticOverflow sW1 enough (by omega)).run
  have hSubVB : Dex.sub_vaultBalance (AccountView.dataPtr dex) amount Err.arithmeticOverflow sW2 = .ok (vBalDex -
    amount) sW3 := by
    have hEq : sW2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = vBalDex := readU64_eq_of_memEqRange (by
      omega) fun x hx => by
      have lo := hx.1
      have hi := hx.2
      dsimp only [sW2, sW1]
      rw [mem_writeU64_outside_span _ _ _ _ (by omega) (inSpan_disjoint_right (by omega) hx),
        mem_writeU64_outside_span _ _ _ _ (by omega) (hDexNotPflCap x ⟨by omega, by omega⟩)]
      exact hFreshEqS x (by omega)
    have enough : amount.toNat ≤ (sW2.readU64 (dex.dataPtr + DexOff.vaultBalance)).toNat :=
      hEq.symm ▸ hVaultBalGe
    simpa only [hEq] using!
      (fwd_subU64AtErr dex.dataPtr DexOff.vaultBalance amount Err.arithmeticOverflow sW2 enough (by omega)).run
  have hW3EqAcc : ∀ (a : AccountView) (sz : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      ∀ x, inSpan a sz x → sW3.mem x = s.mem x := fun a sz ha hd hp x hx =>
    hW3Out x (by have := hx.1; omega)
      (fun ⟨lo, hi⟩ => by have := hx.1; have := hx.2; rcases hp with h | h <;> omega)
      (fun ⟨lo, hi⟩ => by have := hx.1; have := hx.2; rcases hd with h | h <;> omega)
      (fun ⟨lo, hi⟩ => by have := hx.1; have := hx.2; rcases hd with h | h <;> omega)
  have vaultSpan : SpanValid vaultPda (88 + 165) := ⟨hVaultHi, by change vaultPda.toNat + 253 < _; omega⟩
  have mintSpan : SpanValid mint (88 + 82) := ⟨hMintHi, by change mint.toNat + 170 < _; omega⟩
  have destSpan : SpanValid destTok (88 + 165) := ⟨hDestHi, by change destTok.toNat + 253 < _; omega⟩
  have tokSpan : SpanValid tokProg 88 := ⟨hTokHi, hTokNW⟩
  have vaultSame : AccMemUnchanged sW3 s vaultPda (88 + 165) := hW3EqAcc _ _ hVaultHi hDisjDV hDisjPV
  have mintSame : AccMemUnchanged sW3 s mint (88 + 82) := hW3EqAcc _ _ hMintHi hDisjDM hDisjPM
  have destSame : AccMemUnchanged sW3 s destTok (88 + 165) := hW3EqAcc _ _ hDestHi hDisjDD hDisjPD
  have tokSame : AccMemUnchanged sW3 s tokProg 88 := hW3EqAcc _ _ hTokHi hDisjDT hDisjPT
  have hW3DexKey : accKey sW3 dex = accKey s dex := by
    have hK := keyPtr_toNat_of_lt (a := dex) (by omega)
    have width : (32 : UInt64).toNat = 32 := rfl
    exact readPubkey_eq_of_memEqRange (by omega) fun x ⟨lo, hi⟩ => hW3Out x (by omega)
      (hDexNotPflCap x ⟨by omega, by omega⟩)
      (inSpan_disjoint_right (by omega) ⟨lo, hi⟩)
      (inSpan_disjoint_right (by omega) ⟨lo, hi⟩)
  have hW3TokKey : accKey sW3 tokProg = accKey s tokProg := tokSame.readPubkey tokSpan (by decide)
  have hW3VaultKey : accKey sW3 vaultPda = accKey s vaultPda := vaultSame.readPubkey vaultSpan (by decide)
  have hW3MintKey : accKey sW3 mint = accKey s mint := mintSame.readPubkey mintSpan (by decide)
  have hW3DestKey : accKey sW3 destTok = accKey s destTok := destSame.readPubkey destSpan (by decide)
  have hW3VaultBal : splBalance sW3 vaultPda = splBalance s vaultPda := by
    simpa only [splBalance, AccountView.dataPtr, ABI.accDataOffset, SPL_TOKEN_AMOUNT_OFF,
      u64_add_assoc, UInt64.reduceAdd]
      using vaultSame.readU64 (off := 152) vaultSpan (by decide)
  have hW3DestBal : splBalance sW3 destTok = splBalance s destTok := by
    simpa only [splBalance, AccountView.dataPtr, ABI.accDataOffset, SPL_TOKEN_AMOUNT_OFF,
      u64_add_assoc, UInt64.reduceAdd]
      using destSame.readU64 (off := 152) destSpan (by decide)
  have hW3Cid : sW3.callerProgramId = s.callerProgramId := hFreshCid.trans hClkCid
  obtain ⟨sCpi, hCpiRun, hCpiVBal, hCpiDBal, hCpiFrame⟩ :=
    tokenTransferCheckedSigned_succeeds_agave (s := sW3) (dec := s.mem (dex.dataPtr + DexOff.decimals))
      (bump := s.mem (dex.dataPtr + DexOff.vaultBump)) (tagU32 := TAG_DEX_VAULT)
      (hFreshCpi.trans (hClkCpi.trans hCpi)) hFreshSpLo (by
        change sFresh.stackSp.toNat ≤ _
        omega)
      (by rwa [show sW3.txDataAllocated = s.txDataAllocated from hFreshAl.trans hClkAl])
      (by rwa [hW3Cid])
      hDexHi (by omega) hTokHi hTokNW hVaultHi hVaultNW hMintHi hMintNW hDestHi hDestNW
      (by
        change sW3.readU8 (vaultPda + ABI.accIsWritableOffset) ≠ 0
        rwa [vaultSame.readU8 vaultSpan (by decide)])
      (by
        change sW3.readU8 (destTok + ABI.accIsWritableOffset) ≠ 0
        rwa [destSame.readU8 destSpan (by decide)])
      (hW3TokKey.trans hTokId)
      ((vaultSame.readPubkey vaultSpan (by decide)).trans hVaultOwn)
      ((mintSame.readPubkey mintSpan (by decide)).trans hMintOwn)
      ((destSame.readPubkey destSpan (by decide)).trans hDestOwn)
      ((vaultSame.readU64 vaultSpan (by decide)).trans hVaultSz)
      ((mintSame.readU64 mintSpan (by decide)).trans hMintSz)
      ((destSame.readU64 destSpan (by decide)).trans hDestSz)
      (by
        have eq := mintSame.readU8 (off := 133) mintSpan (by decide)
        unfold SvmState.readU8 at eq
        simp only [AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd] at hMintInit ⊢
        rw [eq]
        exact hMintInit)
      (by
        have eq := mintSame.readU8 (off := 132) mintSpan (by decide)
        unfold SvmState.readU8 at eq
        simp only [AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd] at hMintDec ⊢
        rw [eq]
        exact hMintDec)
      (by
        have eq := vaultSame.readU8 (off := 196) vaultSpan (by decide)
        unfold SvmState.readU8 at eq
        simp only [AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd] at hVaultSt ⊢
        rw [eq]
        exact hVaultSt)
      (by
        have eq := destSame.readU8 (off := 196) destSpan (by decide)
        unfold SvmState.readU8 at eq
        simp only [AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd] at hDestSt ⊢
        rw [eq]
        exact hDestSt)
      ((vaultSame.readPubkey vaultSpan (by decide)).trans (hVaultMint.trans hW3MintKey.symm))
      ((destSame.readPubkey destSpan (by decide)).trans (hDestMint.trans hW3MintKey.symm))
      (by
        have eq := vaultSame.readU32 (off := 197) vaultSpan (by decide)
        simp only [AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd] at hVaultNN ⊢
        rw [eq]
        exact hVaultNN)
      (by
        have eq := destSame.readU32 (off := 197) destSpan (by decide)
        simp only [AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd] at hDestNN ⊢
        rw [eq]
        exact hDestNN)
      (by
        have eq := vaultSame.readPubkey (off := 120) vaultSpan (by decide)
        simp only [AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd] at hVaultAuth ⊢
        rw [eq]
        exact (hVaultAuth.trans hW3VaultKey.symm))
      (by rw [hW3VaultKey, hW3DestKey]; exact Ne.symm hDestNeV)
      (by rwa [hW3MintKey, hW3DestKey])
      hDisjVD (by rwa [hW3VaultBal]) (by rwa [hW3DestBal])
      (by
        rw [hW3DexKey, hW3VaultKey, hW3Cid]
        exact hPda)
      (by
        rw [hW3VaultKey]
        exact hPdaOffCurve)
  have srcBalanceAddress : (vaultPda.dataPtr + 64).toNat = vaultPda.toNat + 152 := by
    have off : (64 : UInt64).toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega), hVDataN, off]
  have dstBalanceAddress : (destTok.dataPtr + 64).toNat = destTok.toNat + 152 := by
    have off : (64 : UInt64).toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega), hTDataN, off]
  have cpiRead (acc : AccountView) (size addr : UInt64)
      (v : spansDisjoint acc size vaultPda (88 + 165))
      (d : spansDisjoint acc size destTok (88 + 165)) (ha : STACK_MEM_HI.toNat ≤ addr.toNat)
      (lo : acc.toNat ≤ addr.toNat) (hi : addr.toNat + 8 ≤ acc.toNat + size.toNat)
      (nw : addr.toNat + 8 ≤ 2 ^ 64) : sCpi.readU64 addr = sW3.readU64 addr := by
    refine readU64_eq_of_memEqRange nw fun x ⟨xl, xh⟩ => ?_
    have inAccount : inSpan acc size x := ⟨by omega, by omega⟩
    apply hCpiFrame x (by omega)
    · intro ⟨vl, vh⟩
      exact not_inSpan_of_spansDisjoint (spansDisjoint_symm v) inAccount ⟨by omega, by
        change x.toNat < vaultPda.toNat + 253
        omega⟩
    · intro ⟨dl, dh⟩
      exact not_inSpan_of_spansDisjoint (spansDisjoint_symm d) inAccount ⟨by omega, by
        change x.toNat < destTok.toNat + 253
        omega⟩

  have dexByte (off : UInt64) (fit : off.toNat < 88) :
      sW3.mem (dex.dataPtr + off) = s.mem (dex.dataPtr + off) := by
    have addr : (dex.dataPtr + off).toNat = dex.toNat + 88 + off.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hDDataN]
    exact hW3Out _ (by omega) (hDexNotPflCap _ ⟨by omega, by omega⟩)
      (fun ⟨lo, _⟩ => by omega) (fun ⟨lo, _⟩ => by omega)
  have hDecEq := dexByte DexOff.decimals (by decide)
  have hBumpEq := dexByte DexOff.vaultBump (by decide)
  have capital : sW3.readU64 (pfl.dataPtr + PflOff.capital) = remFree := by
    refine (readU64_eq_of_memEqRange (s2 := sW1) (by omega) fun x ⟨lo, hi⟩ => ?_).trans
      (SvmState.readU64_writeU64_same ..)
    have outside (addr : UInt64) (lo' : dex.toNat ≤ addr.toNat) (hi' : addr.toNat + 8 ≤ dex.toNat + 224) :
        ¬ inSpan addr 8 x := fun ⟨start, stop⟩ => by
      rcases hDisjDP with h | h <;> omega
    exact (mem_writeU64_outside_span _ _ _ _ (by omega) (outside _ (by omega) (by omega))).trans
      (mem_writeU64_outside_span _ _ _ _ (by omega) (outside _ (by omega) (by omega)))
  have total : sW3.readU64 (dex.dataPtr + DexOff.totalCapital) = totCapDex - amount :=
    (readU64_eq_of_memEqRange (s2 := sW2) (by omega) fun x hx =>
      mem_writeU64_outside_span _ _ _ _ (by omega) (inSpan_disjoint_left (by omega) hx)).trans
      (SvmState.readU64_writeU64_same ..)
  refine ⟨sCpi, ?_,
    (cpiRead pfl _ _ hDisjPV hDisjPD (by omega) (by omega) (by omega) (by omega)).trans capital,
    (cpiRead dex _ _ hDisjDV hDisjDD (by omega) (by omega) (by omega) (by omega)).trans total,
    (cpiRead dex _ _ hDisjDV hDisjDD (by omega) (by omega) (by omega) (by omega)).trans
      (SvmState.readU64_writeU64_same ..),
    hCpiVBal.trans (congrArg (· - amount) hW3VaultBal),
    hCpiDBal.trans (congrArg (· + amount) hW3DestBal),
    fun x hx hnp hnt hnv hnvb hndb => (hCpiFrame x hx hnvb hndb).trans (hW3Out x hx hnp hnt hnv)⟩
  unfold Core.VaultOps.handleWithdrawCollateral
  refine bind_step hParse (op7_req (by simp [hIxLen]) ?_)
  refine bind_step ((requireSigner_ok_iff ..).mpr ⟨hOwnerSig, rfl⟩) ?_
  refine bind_step ((requireWritable_ok_iff ..).mpr ⟨hDexWr, rfl⟩) (bind_step ((requireWritable_ok_iff ..).mpr
    ⟨hPflWr, rfl⟩) ?_)
  refine bind_step (op7_checkOwnedMagic hDexOwn hDexLen (by simpa [DexOff.magic, u64_add_0] using hDexMagic)) ?_
  refine bind_step (op7_checkOwnedMagic hPflOwn hPflLen (by simpa [PflOff.magic, u64_add_0] using hPflMagic)) ?_
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflDex, rfl⟩) (bind_step ((requireKeyEq_ok_iff ..).mpr
    ⟨hPflOwner, rfl⟩) ?_)
  refine bind_step (op7_checkDexVault hTokND hMintND hVaultND hTokId hDexMint hDexVault) ?_
  refine bind_step ((requireKeyNe_ok_iff ..).mpr ⟨hDestNeV, rfl⟩) (op7_ld64 ?_)
  rw [hAmtLoad]
  refine op7_req (by simp [hAmtPos]) (bind_step hClkOk ?_)
  simp only [show ¬ (0 : UInt64) > 0 by decide, ↓reduceIte]
  refine freshContext_continue prep ?_
  refine bind_step hFreshOk (op7_ld64 ?_)
  have hRdP (off : UInt64) (h : off.toNat + 8 ≤ 976) :
      sFresh.readU64 (AccountView.dataPtr pfl + off) = s.readU64 (AccountView.dataPtr pfl + off) :=
    hRdF _ off (by omega) (by omega)
  refine bind_step ((checkedSub64_ok_iff ..).mpr ⟨?_, rfl, ?_, rfl⟩) ?_
  · change amount.toNat ≤ (sFresh.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat
    rw [hRdP _ (by decide)]; exact hCapGe
  · change (sFresh.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount).toNat =
      (sFresh.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat
    rw [hRdP _ (by decide)]; exact hRemNat
  have hCapF : sFresh.readU64 (AccountView.dataPtr pfl + PortfolioHeader.capitalOff) = freeCap :=
    hRdP _ (by decide)
  have hLmF : sFresh.readU64 (AccountView.dataPtr pfl + PortfolioHeader.totalLockedMmOff) = lockedMm :=
    hRdP _ (by decide)
  have hImF : sFresh.readU64 (AccountView.dataPtr pfl + PortfolioHeader.totalImOff) = totIm :=
    hRdP _ (by decide)
  rw [hCapF]
  unfold PortfolioHeader.get_totalLockedMm
  refine op7_ld64 ?_
  rw [hLmF]
  refine bind_step ((checkedAdd64_ok_iff ..).mpr ⟨?_, rfl, u64_add_toNat_noWrap ?_, rfl⟩) ?_
  · rw [hRemNat]; exact hNoOvTot
  · rw [hRemNat]; exact hNoOvTot
  unfold PortfolioHeader.get_totalIm
  refine op7_ld64 ?_
  rw [hImF]
  refine op7_req (by simpa using hTotGeIm) ?_
  unfold PortfolioHeader.set_capital
  refine op7_st64 ?_
  refine bind_step hSubTC (bind_step hSubVB ?_)
  unfold Dex.get_decimals Dex.get_vaultBump
  refine op7_ld8 ?_
  rw [show sW3.readU8 (AccountView.dataPtr dex + Dex.decimalsOff) = s.mem (AccountView.dataPtr dex + DexOff.decimals)
    from hDecEq]
  refine op7_ld8 ?_
  rw [show sW3.readU8 (AccountView.dataPtr dex + Dex.vaultBumpOff) = s.mem (AccountView.dataPtr dex +
    DexOff.vaultBump) from hBumpEq]
  exact hCpiRun

end Op7Steps

section Op13

open LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels.Specs

theorem bind_tot {α β : Type} {f : SolanaM α} {k : α → SolanaM β} {s t : SvmState} (a : α)
    (hf : f s = .ok a t) (hk : ∃ b u, k a t = .ok b u) : ∃ b u, (f >>= k) s = .ok b u :=
  let ⟨b, u, h⟩ := hk
  ⟨b, u, bind_step hf h⟩

theorem bind_totP {α β : Type} {f : SolanaM α} {k : α → SolanaM β} {s t : SvmState} {P : SvmState → Prop}
    (a : α) (hf : f s = .ok a t) (hk : ∃ b u, k a t = .ok b u ∧ P u) :
    ∃ b u, (f >>= k) s = .ok b u ∧ P u :=
  let ⟨b, u, h, hp⟩ := hk
  ⟨b, u, bind_step hf h, hp⟩

theorem bind_totQ {α β : Type} {f : SolanaM α} {k : α → SolanaM β} {s t : SvmState}
    {Q : β → SvmState → Prop}
    (a : α) (hf : f s = .ok a t) (hk : ∃ b u, k a t = .ok b u ∧ Q b u) :
    ∃ b u, (f >>= k) s = .ok b u ∧ Q b u :=
  let ⟨b, u, h, hp⟩ := hk
  ⟨b, u, bind_step hf h, hp⟩

set_option hygiene false in
macro "qL " R:ident V:term : tactic =>
  `(tactic| refine bind_totQ $V (($R _ _ _ _).mpr ⟨by rw [c.rl], rfl⟩) ?_)
set_option hygiene false in
macro "qM " R:ident V:term : tactic =>
  `(tactic| refine bind_totQ $V (($R _ _ _ _).mpr ⟨by rw [c.rm], rfl⟩) ?_)

-- Each generated lemma keeps the public binder order and record-update postcondition.
local macro "ctx_setters " type:ident ptr:ident valid:ident value:ident lift:ident
    "[" fields:ident,* "]" " width " width:ident : command => do
  let mut commands := #[]
  for field in fields.getElems do
    let member := field.getId.toString
    let setter := Lean.mkIdent (type.getId ++ Lean.Name.mkSimple ("set_" ++ member))
    let reader := Lean.mkIdent (type.getId ++ Lean.Name.mkSimple ("read_after_set_" ++ member))
    let name := Lean.mkIdent (Lean.Name.mkSimple ("ctx_set_" ++ type.getId.toString ++ "_" ++ member))
    let (hd, hm, hh, hl) ← match type.getId with
      | `Leg => pure (← `(D), ← `(M), ← `(H), ← `({ L with $field:ident := v }))
      | `Market => pure (← `(D), ← `({ M with $field:ident := v }), ← `(H), ← `(L))
      | _ => pure (← `(D), ← `(M), ← `({ H with $field:ident := v }), ← `(L))
    let position ← match ptr.getId with
      | `lp => `(lp)
      | `m => `(m)
      | _ => `(p)
    let write := Lean.mkIdent (Lean.Name.mkSimple (if width.getId == `UInt8 then
      "storeU8_ok_iff" else "storeU64_ok_iff"))
    commands := commands.push (← `(command|
      theorem $name {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
          {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
          (c : Ctx s0 s d m p lp D M H L) (v : $width) :
          ∃ s', $setter $position v s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
            Ctx s0 s' d m p lp $hd $hm $hh $hl := by
        obtain ⟨t, run⟩ : ∃ t, $setter $position v s = .ok () t := ⟨_, rfl⟩
        obtain ⟨updated, writes⟩ := $reader _ _ _ _ (f.$valid:ident) run
        rw [c.$value:ident] at updated
        refine ⟨t, run, ?_, c.$lift:ident f (by decide) (by decide) updated writes⟩
        rw [($write ..).mp run]
        rfl))
  return ⟨Lean.mkNullNode commands⟩

ctx_setters Leg lp vl rl wL
  [cachedMm, cachedIm, lastRefreshSlot, lockedMm, entryK, rawBasis, posPnl] width UInt64
ctx_setters Leg lp vl rl wL [bankruptMark, postOracle, side] width UInt8
ctx_setters PortfolioHeader p vp rh wH [totalMm, totalIm, capital] width UInt64
ctx_setters Market m vm rm wM [rawBasisLong, rawBasisShort, adlLong, adlShort, oiLong, oiShort] width UInt64

theorem ctx_sub_PortfolioHeader_totalLockedMm {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64)
    (hv : v.toNat ≤ (H.totalLockedMm).toNat) :
    ∃ r s', PortfolioHeader.sub_totalLockedMm p v Err.arithmeticOverflow s = .ok r s' ∧
      s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D M { H with totalLockedMm := H.totalLockedMm - v } L := by
  have hr : (s.readU64 (p + PortfolioHeader.totalLockedMmOff)).toNat = (H.totalLockedMm).toNat := by
    rw [← c.rh]; rfl
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := p) (off :=
    PortfolioHeader.totalLockedMmOff) (delta := v) (s := s) (by rw [hr]; exact hv)
  obtain ⟨rd, rv, rn, ro, w⟩ := PortfolioHeader.read_after_sub_totalLockedMm _ _ _ _ _ _ f.vp hk
  rw [c.rh] at rd rv rn ro
  exact ⟨r, s', hk, by rw [((subU64At_ok_iff _ _ _ _ _ _ _).mp hk).2.2.2]; try rfl, c.wH f (by decide) (by decide)
    rd w⟩

theorem ctx_add_PortfolioHeader_capital {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64)
    (hv : (H.capital).toNat + v.toNat < 2 ^ 64) :
    ∃ r s', PortfolioHeader.add_capital p v Err.arithmeticOverflow s = .ok r s' ∧
      s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D M { H with capital := H.capital + v } L := by
  have hr : (s.readU64 (p + PortfolioHeader.capitalOff)).toNat = (H.capital).toNat := by
    rw [← c.rh]; rfl
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := p) (off :=
    PortfolioHeader.capitalOff) (delta := v) (s := s) (by rw [hr]; exact hv)
  obtain ⟨rd, rv, rn, ro, w⟩ := PortfolioHeader.read_after_add_capital _ _ _ _ _ f.vp hk
  rw [c.rh] at rd rv rn ro
  exact ⟨r, s', hk, by rw [((addU64AtErr_ok_iff _ _ _ _ _ _ _).mp hk).2.2.2]; try rfl, c.wH f (by decide) (by
    decide) rd w⟩

theorem ctx_add_PortfolioHeader_totalLockedMm {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64)
    (hv : (H.totalLockedMm).toNat + v.toNat < 2 ^ 64) :
    ∃ r s', PortfolioHeader.add_totalLockedMm p v Err.arithmeticOverflow s = .ok r s' ∧
      s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D M { H with totalLockedMm := H.totalLockedMm + v } L := by
  have hr : (s.readU64 (p + PortfolioHeader.totalLockedMmOff)).toNat = (H.totalLockedMm).toNat := by
    rw [← c.rh]; rfl
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := p) (off :=
    PortfolioHeader.totalLockedMmOff) (delta := v) (s := s) (by rw [hr]; exact hv)
  obtain ⟨rd, rv, rn, ro, w⟩ := PortfolioHeader.read_after_add_totalLockedMm _ _ _ _ _ f.vp hk
  rw [c.rh] at rd rv rn ro
  exact ⟨r, s', hk, by rw [((addU64AtErr_ok_iff _ _ _ _ _ _ _).mp hk).2.2.2]; try rfl, c.wH f (by decide) (by
    decide) rd w⟩

theorem ctx_sub_Market_activeLegs {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (v : UInt64)
    (hv : v.toNat ≤ (M.activeLegs).toNat) :
    ∃ r s', Market.sub_activeLegs m v Err.arithmeticOverflow s = .ok r s' ∧
      s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with activeLegs := M.activeLegs - v } H L := by
  have hr : (s.readU64 (m + Market.activeLegsOff)).toNat = (M.activeLegs).toNat := by
    rw [← c.rm]; rfl
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m) (off := Market.activeLegsOff)
    (delta := v) (s := s) (by rw [hr]; exact hv)
  obtain ⟨rd, rv, rn, ro, w⟩ := Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm hk
  rw [c.rm] at rd rv rn ro
  exact ⟨r, s', hk, by rw [((subU64At_ok_iff _ _ _ _ _ _ _).mp hk).2.2.2]; try rfl, c.wM f (by decide) (by decide)
    rd w⟩

theorem cmf_zero (a b c : UInt64) (s : SvmState) :
    Core.Kernels.computeMarginWithFloor 0 a b c s = .ok 0 s := by
  unfold Core.Kernels.computeMarginWithFloor
  simp only [beq_self_eq_true, ↓reduceIte]
  rfl

theorem effQ_zero_oi (rawB raw : UInt64) (s : SvmState) :
    Core.Kernels.effQtyCeil rawB 0 raw s = .ok 0 s := by
  unfold Core.Kernels.effQtyCeil
  by_cases h : (raw == 0) = true
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h]
    have hne : raw ≠ 0 := fun e => h (by simp [e])
    have hge : ¬ ((0 : UInt64) ≥ raw) := fun g =>
      hne (UInt64.toNat_inj.mp (Nat.le_antisymm (UInt64.le_iff_toNat_le.mp g) (Nat.zero_le _)))
    simp only [ge_iff_le, hge, ↓reduceIte]
    unfold LeanSVM.Math.mulDiv64Ceil
    refine bind_step (guard (bne_iff_ne.mpr hne)) ?_
    simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte]
    rfl

theorem legEff_zero {m lp : Ptr} {s : SvmState} {M : Market} {L : Leg}
    (hL : Leg.read s lp = L) (hM : Market.read s m = M)
    (h0 : L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0) :
    Core.Kernels.legEffectiveQty m lp s = .ok 0 s := by
  unfold Core.Kernels.legEffectiveQty
  refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨by rw [hL], rfl⟩) ?_
  refine bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨by rw [hL], rfl⟩) ?_
  by_cases hc : (L.side == SIDE_FLAT || L.rawBasis == 0) = true
  · rw [ite_eq_left hc]; rfl
  · rw [ite_eq_right hc]
    have hs : L.side ≠ SIDE_FLAT := fun h => hc (by simp [h])
    have hr : L.rawBasis ≠ 0 := fun h => hc (by simp [h])
    have hoi : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0 := by
      rcases h0 with h | h | h
      · exact absurd h hs
      · exact absurd h hr
      · exact h
    unfold Core.Kernels.sideEffQty
    by_cases hl : (L.side == SIDE_LONG) = true
    · have hl' := beq_iff_eq.mp hl
      simp only [hl', ↓reduceIte] at hoi
      simp only [hl, ↓reduceIte]
      refine bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      have e : s.readU64 (m + Market.oiLongOff) = 0 := by rw [← hoi, ← hM]; rfl
      rw [e]
      exact effQ_zero_oi _ _ _
    · have hl' : L.side ≠ SIDE_LONG := fun e => hl (by simp [e])
      simp only [hl', ↓reduceIte] at hoi
      simp only [hl, Bool.false_eq_true, ↓reduceIte]
      refine bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      refine bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      have e : s.readU64 (m + Market.oiShortOff) = 0 := by rw [← hoi, ← hM]; rfl
      rw [e]
      exact effQ_zero_oi _ _ _

set_option hygiene false in
macro "gL " R:ident V:term : tactic =>
  `(tactic| refine bind_totP $V (($R _ _ _ _).mpr ⟨by rw [c.rl], rfl⟩) ?_)
set_option hygiene false in
macro "gM " R:ident V:term : tactic =>
  `(tactic| refine bind_totP $V (($R _ _ _ _).mpr ⟨by rw [c.rm], rfl⟩) ?_)
set_option hygiene false in
macro "gH " R:ident V:term : tactic =>
  `(tactic| refine bind_totP $V (($R _ _ _ _).mpr ⟨by rw [c.rh], rfl⟩) ?_)

theorem sync_total {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L)
    (h0 : L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ s', Core.Kernels.syncLegMargins m p i curSlot s = .ok () s' ∧ s'.stackSp = s.stackSp := by
  have f := pf.leg hi
  suffices hs : ∃ (b : Unit) (u : SvmState), Core.Kernels.syncLegMargins m p i curSlot s = .ok b u ∧
      u.stackSp = s.stackSp by
    obtain ⟨_, u, h, sp⟩ := hs
    exact ⟨u, h, sp⟩
  unfold Core.Kernels.syncLegMargins
  dsimp only
  gL Leg.get_cachedMm_ok_iff L.cachedMm
  gL Leg.get_cachedIm_ok_iff L.cachedIm
  gL Leg.get_side_ok_iff L.side
  gL Leg.get_rawBasis_ok_iff L.rawBasis
  have readSide (long short : UInt64) :
      loadU64 m (if (L.side == SIDE_LONG) = true then long else short) s =
        .ok (if L.side = SIDE_LONG then s.readU64 (m + long) else s.readU64 (m + short)) s := by
    by_cases h : L.side = SIDE_LONG
    · simp only [h, ↓reduceIte, beq_self_eq_true]
      rfl
    · simp only [h, ↓reduceIte, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true]
      rfl
  refine bind_totP _ (readSide Market.oiLongOff Market.oiShortOff) ?_
  refine bind_totP _ (readSide Market.rawBasisLongOff Market.rawBasisShortOff) ?_
  rw [show s.readU64 (m + Market.oiLongOff) = M.oiLong from congrArg Market.oiLong c.rm,
    show s.readU64 (m + Market.oiShortOff) = M.oiShort from congrArg Market.oiShort c.rm,
    show s.readU64 (m + Market.rawBasisLongOff) = M.rawBasisLong from congrArg Market.rawBasisLong c.rm,
    show s.readU64 (m + Market.rawBasisShortOff) = M.rawBasisShort from congrArg Market.rawBasisShort c.rm]
  have hActZ : Core.Kernels.activeEffQty (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) L.rawBasis
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) s = .ok 0 s := by
    unfold Core.Kernels.activeEffQty
    by_cases hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
    · simp only [hact, ↓reduceIte]
      have hact' : L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat := by
        simpa [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] using hact
      have hOi0 : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0 := by
        rcases h0 with h | h | h
        · exact absurd h hact'.1
        · rw [h] at hact'; exact absurd hact'.2 (Nat.lt_irrefl 0)
        · exact h
      rw [hOi0]
      exact effQ_zero_oi _ _ _
    · simp only [hact, Bool.false_eq_true, ↓reduceIte]; rfl
  refine bind_totP 0 hActZ ?_
  gM Market.get_markPrice_ok_iff M.markPrice
  gM Market.get_minMm_ok_iff M.minMm
  gM Market.get_mmBps_ok_iff M.mmBps
  have hCmafZ : ∀ o r a b c, Core.Kernels.computeMarginWithAdlFloor 0 o r a b c s = .ok 0 s := fun _ _ _ _ _ => by
    unfold Core.Kernels.computeMarginWithAdlFloor; rfl
  refine bind_totP 0 (hCmafZ _ _ _ _ _) ?_
  gM Market.get_imBps_ok_iff M.imBps
  refine bind_totP 0 (hCmafZ _ _ _ _ _) ?_
  gH PortfolioHeader.get_totalMm_ok_iff H.totalMm
  gH PortfolioHeader.get_totalIm_ok_iff H.totalIm
  generalize hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (0 < M.minMm)) = true
    then M.minMm else 0) = nM
  have hnM : nM.toNat ≤ M.minMm.toNat := by
    subst hNM
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  refine bind_totP _ (checkedAdd64_succeeds _ _ s (by omega)) ?_
  refine bind_totP _ (checkedAdd64_succeeds _ _ s (by omega)) ?_
  obtain ⟨s1, h1, sps1, c⟩ := ctx_set_PortfolioHeader_totalMm f c _
  try dsimp only at c
  refine bind_totP () h1 ?_
  obtain ⟨s2, h2, sps2, c⟩ := ctx_set_PortfolioHeader_totalIm f c _
  try dsimp only at c
  refine bind_totP () h2 ?_
  obtain ⟨s3, h3, sps3, c⟩ := ctx_set_Leg_cachedMm f c nM
  try dsimp only at c
  refine bind_totP () h3 ?_
  obtain ⟨s4, h4, sps4, c⟩ := ctx_set_Leg_cachedIm f c nM
  try dsimp only at c
  refine bind_totP () h4 ?_
  obtain ⟨s5, h5, sps5, c⟩ := ctx_set_Leg_lastRefreshSlot f c curSlot
  try dsimp only at c
  refine bind_totP () h5 ?_
  obtain ⟨s6, h6, sps6, c⟩ := ctx_set_Leg_bankruptMark f c 0
  try dsimp only at c
  refine bind_totP () h6 ?_
  gM Market.get_lastOracleSlot_ok_iff M.lastOracleSlot
  obtain ⟨s7, h7, sps7, c⟩ := ctx_set_Leg_postOracle f c (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
  try dsimp only at c
  refine bind_totP () h7 ?_
  gL Leg.get_lockedMm_ok_iff L.lockedMm
  by_cases hA : L.lockedMm > nM
  · simp only [hA, ↓reduceIte]
    have hlt := UInt64.lt_iff_toNat_lt.mp hA
    have hsub := u64_sub_toNat (x := L.lockedMm) (y := nM) (by omega)
    obtain ⟨s8, h8, sps8, c⟩ := ctx_set_Leg_lockedMm f c nM
    refine bind_totP () h8 ?_
    obtain ⟨r1, s9, h9, sps9, c⟩ := ctx_sub_PortfolioHeader_totalLockedMm f c (L.lockedMm - nM)
      (by show (L.lockedMm - nM).toNat ≤ H.totalLockedMm.toNat; omega)
    refine bind_totP r1 h9 ?_
    obtain ⟨r2, s10, h10, sps10, c⟩ := ctx_add_PortfolioHeader_capital f c (L.lockedMm - nM)
      (by show H.capital.toNat + (L.lockedMm - nM).toNat < 2 ^ 64; omega)
    exact bind_totP r2 h10 ⟨(), s10, rfl, by rw [sps10, sps9, sps8, sps7, sps6, sps5, sps4, sps3, sps2, sps1]⟩
  · simp only [hA, ↓reduceIte]
    by_cases hB : nM > L.lockedMm
    · simp only [hB, ↓reduceIte]
      have hlt := UInt64.lt_iff_toNat_lt.mp hB
      have hsub := u64_sub_toNat (x := nM) (y := L.lockedMm) (by omega)
      gH PortfolioHeader.get_capital_ok_iff H.capital
      generalize hTU : (if nM - L.lockedMm < H.capital then nM - L.lockedMm else H.capital) = tu
      have htu : tu.toNat ≤ H.capital.toNat := by
        subst hTU
        split
        · rename_i hh
          exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hh)
        · exact Nat.le_refl _
      by_cases hT : tu > 0
      · simp only [hT, ↓reduceIte]
        obtain ⟨s8, h8, sps8, c⟩ := ctx_set_PortfolioHeader_capital f c (H.capital - tu)
        refine bind_totP () h8 ?_
        obtain ⟨r1, s9, h9, sps9, c⟩ := ctx_add_PortfolioHeader_totalLockedMm f c tu
          (by show H.totalLockedMm.toNat + tu.toNat < 2 ^ 64; omega)
        refine bind_totP r1 h9 ?_
        obtain ⟨s10, h10, sps10, c⟩ := ctx_set_Leg_lockedMm f c (L.lockedMm + tu)
        exact ⟨(), s10, h10, by rw [sps10, sps9, sps8, sps7, sps6, sps5, sps4, sps3, sps2, sps1]⟩
      · simp only [hT, ↓reduceIte]
        exact ⟨(), s7, rfl, by rw [sps7, sps6, sps5, sps4, sps3, sps2, sps1]⟩
    · simp only [hB, ↓reduceIte]
      exact ⟨(), s7, rfl, by rw [sps7, sps6, sps5, sps4, sps3, sps2, sps1]⟩

theorem _root_.Percolator.Core.Kernels.Specs.Ctx.cM {s0 s : SvmState} {d m p lp : Ptr} {D : Dex} {M M' : Market}
    {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (e : M = M') : Ctx s0 s d m p lp D M' H L := e ▸ c

theorem _root_.Percolator.Core.Kernels.Specs.Ctx.cc {s0 s : SvmState} {d m p lp : Ptr} {D D' : Dex} {M M' : Market}
    {H H' : PortfolioHeader} {L L' : Leg}
    (c : Ctx s0 s d m p lp D M H L) (eD : D = D') (eM : M = M') (eH : H = H') (eL : L = L') :
    Ctx s0 s d m p lp D' M' H' L' := by subst eD eM eH eL; exact c

theorem deriveAdl_zero (r' : UInt64) (hr : r' ≠ 0) (s : SvmState) :
    Core.Kernels.deriveAdlU64 0 r' s = .ok 0 s := by
  unfold Core.Kernels.deriveAdlU64
  have hge : ¬ ((0 : UInt64) ≥ r') := fun g =>
    hr (UInt64.toNat_inj.mp (Nat.le_antisymm (UInt64.le_iff_toNat_le.mp g) (Nat.zero_le _)))
  have hb : ¬ ((r' == 0 || decide ((0 : UInt64) ≥ r')) = true) := by
    simp [hr, hge]
  rw [ite_eq_right hb]
  unfold LeanSVM.Math.mulDiv64
  refine bind_step (guard (bne_iff_ne.mpr hr)) ?_
  simp only [Bool.or_true, beq_self_eq_true, ↓reduceIte]
  rfl

theorem deriveAdl_one (r' : UInt64) (hr : r' = 0) (s : SvmState) :
    Core.Kernels.deriveAdlU64 0 r' s = .ok ADL_ONE s := by
  unfold Core.Kernels.deriveAdlU64
  subst hr
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
  rfl

set_option hygiene false in
macro "ldM " V:term : tactic =>
  `(tactic| refine bind_totP $V ((loadU64_ok_iff ..).mpr ⟨by rw [← c.rm]; rfl, rfl⟩) ?_)

set_option hygiene false in
local macro "close_side " oi:ident raw:ident adl:ident oiOff:ident rawOff:ident adlOff:ident
    writeOi:ident writeRaw:ident writeAdl:ident : tactic =>
  `(tactic| (
    suffices hs : ∃ (b : Unit) (u : SvmState), Core.Kernels.closeSingleLegSide m $oiOff
        $rawOff $adlOff rawB isWD s = .ok b u ∧ u.stackSp = s.stackSp ∧
        Ctx s0 u d m p lp D { M with $raw:ident := M.$raw:ident - rawB, $adl:ident := if M.$raw:ident - rawB = 0 then
          ADL_ONE else 0 } H L by
        obtain ⟨_, u, h, sp, c⟩ := hs
        exact ⟨u, h, sp, c⟩
    unfold Core.Kernels.closeSingleLegSide
    ldM M.$oi:ident
    ldM M.$raw:ident
    cases isWD
    · simp only [Bool.not_false, ↓reduceIte]
      refine bind_totP () (guard (beq_iff_eq.mpr hoi)) ?_
      refine bind_totP _ (checkedSub64_succeeds _ _ _ s hr) ?_
      obtain ⟨s1, h1, sp1, c1⟩ := $writeRaw f c (M.$raw:ident - rawB)
      refine bind_totP () h1 ?_
      by_cases hz : M.$raw:ident - rawB = 0
      · refine bind_totP ADL_ONE (by rw [hoi]; exact deriveAdl_one _ hz _) ?_
        obtain ⟨s2, h2, sp2, c2⟩ := $writeAdl f c1 ADL_ONE
        exact ⟨(), s2, h2, by rw [sp2, sp1], c2.cM (by rw [ite_eq_left hz])⟩
      · refine bind_totP 0 (by rw [hoi]; exact deriveAdl_zero _ hz _) ?_
        obtain ⟨s2, h2, sp2, c2⟩ := $writeAdl f c1 0
        exact ⟨(), s2, h2, by rw [sp2, sp1], c2.cM (by rw [ite_eq_right hz])⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine bind_totP _ (checkedSub64_succeeds _ _ _ s hr) ?_
      have hc : (M.$oi:ident == 0 || M.$raw:ident == 0) = true := by simp [hoi]
      rw [ite_eq_left hc]
      refine bind_totP (0 : UInt64) rfl ?_
      refine bind_totP (M.$oi:ident - 0) (checkedSub64_succeeds _ _ _ s (by rw [hoi]; exact Nat.le_refl _)) ?_
      have e0 : M.$oi:ident - 0 = 0 := by rw [hoi]; rfl
      obtain ⟨s1, h1, sp1, c1⟩ := $writeOi f c (M.$oi:ident - 0)
      refine bind_totP () h1 ?_
      obtain ⟨s2, h2, sp2, c2⟩ := $writeRaw f c1 (M.$raw:ident - rawB)
      refine bind_totP () h2 ?_
      by_cases hz : M.$raw:ident - rawB = 0
      · refine bind_totP ADL_ONE (by rw [e0]; exact deriveAdl_one _ hz _) ?_
        obtain ⟨s3, h3, sp3, c3⟩ := $writeAdl f c2 ADL_ONE
        exact ⟨(), s3, h3, by rw [sp3, sp2, sp1], c3.cM (by rw [ite_eq_left hz, e0, ← hoi])⟩
      · refine bind_totP 0 (by rw [e0]; exact deriveAdl_zero _ hz _) ?_
        obtain ⟨s3, h3, sp3, c3⟩ := $writeAdl f c2 0
        exact ⟨(), s3, h3, by rw [sp3, sp2, sp1], c3.cM (by rw [ite_eq_right hz, e0, ← hoi])⟩
  ))

theorem close_long {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (rawB : UInt64) (isWD : Bool)
    (hoi : M.oiLong = 0) (hr : rawB.toNat ≤ M.rawBasisLong.toNat) :
    ∃ s', Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff
        rawB isWD s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with rawBasisLong := M.rawBasisLong - rawB, adlLong := if M.rawBasisLong - rawB = 0
        then ADL_ONE else 0 } H L := by
  close_side oiLong rawBasisLong adlLong Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff
    ctx_set_Market_oiLong ctx_set_Market_rawBasisLong ctx_set_Market_adlLong

theorem close_short {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (rawB : UInt64) (isWD : Bool)
    (hoi : M.oiShort = 0) (hr : rawB.toNat ≤ M.rawBasisShort.toNat) :
    ∃ s', Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff
        rawB isWD s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with rawBasisShort := M.rawBasisShort - rawB, adlShort := if M.rawBasisShort - rawB =
        0 then ADL_ONE else 0 } H L := by
  close_side oiShort rawBasisShort adlShort Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff
    ctx_set_Market_oiShort ctx_set_Market_rawBasisShort ctx_set_Market_adlShort


theorem effNat_zero {L : Leg} {M : Market}
    (h0 : L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0) : effNat L M = 0 := by
  unfold effNat
  by_cases h1 : L.side = SIDE_FLAT ∨ L.rawBasis = 0
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    have hoi : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0 := by
      rcases h0 with h | h | h
      · exact absurd (Or.inl h) h1
      · exact absurd (Or.inr h) h1
      · exact h
    by_cases hl : L.side = SIDE_LONG
    · simp only [hl, ↓reduceIte] at hoi ⊢
      by_cases hr : M.rawBasisLong = 0
      · simp [hr]
      · have hr' : M.rawBasisLong.toNat ≠ 0 := fun e => hr (UInt64.toNat_inj.mp e)
        simp [hr, hoi]
        omega
    · simp only [hl, ↓reduceIte] at hoi ⊢
      by_cases hr : M.rawBasisShort = 0
      · simp [hr]
      · have hr' : M.rawBasisShort.toNat ≠ 0 := fun e => hr (UInt64.toNat_inj.mp e)
        simp [hr, hoi]
        omega

theorem newMargin_le {L : Leg} {M : Market} (bps : UInt64) (he : effNat L M = 0) :
    newMarginNat L M bps ≤ M.minMm.toNat := by
  unfold newMarginNat
  dsimp only
  rw [he]
  simp only [marginAdlFloorNat, ↓reduceIte]
  split <;> omega

theorem newMargin_flat {L : Leg} {M : Market} (bps : UInt64) (he : effNat L M = 0)
    (hf : L.side = SIDE_FLAT) : newMarginNat L M bps = 0 := by
  unfold newMarginNat
  dsimp only
  rw [he]
  simp [marginAdlFloorNat, hf]

theorem sync_run {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L)
    (hSp : MathSpecs.StackRoom s 40)
    (h0 : L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      Core.Kernels.syncLegMargins m p i curSlot s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      nM.toNat ≤ M.minMm.toNat ∧ nI.toNat ≤ M.minMm.toNat ∧
      (L.side = SIDE_FLAT → nM = 0 ∧ nI = 0) ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
                 lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  obtain ⟨s', run, spr⟩ := sync_total pf hi curSlot c h0 hMm hIm hlock hcap
  obtain ⟨nM, nI, hnM, hnI, cs, hLF, -⟩ :=
    syncLegMargins_spec pf hi curSlot s s' c.rd c.rm c.rh c.rl hSp run
  have he := effNat_zero h0
  have hle1 := newMargin_le M.mmBps he
  have hle2 := newMargin_le M.imBps he
  refine ⟨s', nM, nI, run, spr, by omega, by omega, fun hf => ⟨?_, ?_⟩, c.trans cs, hLF⟩
  · exact UInt64.toNat_inj.mp (by rw [hnM, newMargin_flat M.mmBps he hf]; rfl)
  · exact UInt64.toNat_inj.mp (by rw [hnI, newMargin_flat M.imBps he hf]; rfl)

theorem settle_run {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L)
    (hSp : MathSpecs.StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hk : L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort)) (hp : L.posPnl = 0)
    (h0 : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      Core.Kernels.settleAndRefreshLeg d m p i curSlot true s = .ok 0 s' ∧ s'.stackSp = s.stackSp ∧
      nM.toNat ≤ M.minMm.toNat ∧ nI.toNat ≤ M.minMm.toNat ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
                 lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  suffices hq : ∃ (b : UInt64) (u : SvmState), Core.Kernels.settleAndRefreshLeg d m p i curSlot true s = .ok b u ∧
      b = 0 ∧ u.stackSp = s.stackSp ∧ ∃ (nM nI : UInt64), nM.toNat ≤ M.minMm.toNat ∧ nI.toNat ≤
        M.minMm.toNat ∧
      Ctx s0 u d m p (Core.Kernels.legPtrAt p i) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
                 lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm by
    obtain ⟨b, u, h, rfl, spu, nM, nI, a, b', c', d'⟩ := hq
    exact ⟨u, nM, nI, h, spu, a, b', c', d'⟩
  unfold Core.Kernels.settleAndRefreshLeg
  dsimp only
  qL Leg.get_side_ok_iff L.side
  qL Leg.get_rawBasis_ok_iff L.rawBasis
  qL Leg.get_posPnl_ok_iff L.posPnl
  have hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt]
    exact ⟨hs, hr⟩
  rw [ite_eq_left hc]
  generalize hKS : (if L.side = SIDE_LONG then M.kLong else M.kShort) = K at hk
  have hld : loadU64 m (if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) s = .ok K s := by
    rw [← hKS]
    by_cases hL : L.side = SIDE_LONG
    · have hb : (L.side == SIDE_LONG) = true := beq_iff_eq.mpr hL
      rw [ite_eq_left hb, ite_eq_left hL]
      exact (loadU64_ok_iff ..).mpr ⟨by rw [← c.rm]; rfl, rfl⟩
    · have hb : ¬ (L.side == SIDE_LONG) = true := fun e => hL (beq_iff_eq.mp e)
      rw [ite_eq_right hb, ite_eq_right hL]
      exact (loadU64_ok_iff ..).mpr ⟨by rw [← c.rm]; rfl, rfl⟩
  refine bind_totQ K hld ?_
  qL Leg.get_entryK_ok_iff L.entryK
  have n1 : ¬ (K > L.entryK) := by
    rw [hk]; exact fun h => absurd (UInt64.lt_iff_toNat_lt.mp h) (Nat.lt_irrefl _)
  have n2 : ¬ (L.entryK > K) := by
    rw [hk]; exact fun h => absurd (UInt64.lt_iff_toNat_lt.mp h) (Nat.lt_irrefl _)
  rw [ite_eq_right n1, ite_eq_right n2]
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_Leg_entryK f c K
  refine bind_totQ () h1 ?_
  rw [hp]
  have rw0 : Core.Kernels.realizeWinnerPnl d m p 0 s1 = .ok 0 s1 := by
    unfold Core.Kernels.realizeWinnerPnl
    simp only [beq_self_eq_true, ↓reduceIte]
    rfl
  refine bind_totQ 0 rw0 ?_
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Leg_posPnl f c1 0
  refine bind_totQ () h2 ?_
  have eL : ({ { L with entryK := K } with posPnl := (0 : UInt64) } : Leg) = L := by
    cases L; simp_all
  have c2' := c2.cc rfl rfl rfl eL
  have hSp2 : MathSpecs.StackRoom s2 40 := by
    unfold MathSpecs.StackRoom at hSp ⊢
    rw [sp2, sp1]; exact hSp
  obtain ⟨s', nM, nI, hrun, spr, a1, a2, -, cs, hLF⟩ := sync_run pf hi curSlot c2' hSp2 (Or.inr (Or.inr h0)) hMm
    hIm hlock hcap
  refine bind_totQ () hrun ?_
  exact ⟨0, s', rfl, rfl, by rw [spr, sp2, sp1], nM, nI, a1, a2, cs.cc rfl rfl rfl (by rw [hp]), hLF⟩

def closeM (M : Market) (side : UInt8) (rawB : UInt64) : Market :=
  if side = SIDE_LONG then
    { M with rawBasisLong := M.rawBasisLong - rawB, adlLong := if M.rawBasisLong - rawB = 0 then ADL_ONE else 0 }
  else
    { M with rawBasisShort := M.rawBasisShort - rawB, adlShort := if M.rawBasisShort - rawB = 0 then ADL_ONE else 0 }

theorem close_run {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (side : UInt8) (rawB : UInt64) (isWD : Bool)
    (hoi : (if side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hr : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    ∃ s', (if side == SIDE_LONG then
        Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB isWD
      else
        Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB isWD) s
        = .ok () s' ∧ s'.stackSp = s.stackSp ∧ Ctx s0 s' d m p lp D (closeM M side rawB) H L := by
  by_cases hl : side = SIDE_LONG
  · have hb : (side == SIDE_LONG) = true := beq_iff_eq.mpr hl
    rw [ite_eq_left hb]
    simp only [hl, ↓reduceIte] at hoi hr
    obtain ⟨s', h, sp, c'⟩ := close_long f c rawB isWD hoi hr
    exact ⟨s', h, sp, by unfold closeM; rw [ite_eq_left hl]; exact c'⟩
  · have hb : ¬ (side == SIDE_LONG) = true := fun e => hl (beq_iff_eq.mp e)
    rw [ite_eq_right hb]
    simp only [hl, ↓reduceIte] at hoi hr
    obtain ⟨s', h, sp, c'⟩ := close_short f c rawB isWD hoi hr
    exact ⟨s', h, sp, by unfold closeM; rw [ite_eq_right hl]; exact c'⟩

theorem closeM_activeLegs (M : Market) (side : UInt8) (rawB : UInt64) :
    (closeM M side rawB).activeLegs = M.activeLegs := by
  unfold closeM; split <;> rfl

theorem closeM_minMm (M : Market) (side : UInt8) (rawB : UInt64) :
    (closeM M side rawB).minMm = M.minMm := by
  unfold closeM; split <;> rfl

theorem lockRebal_zero_fst (old cap tlm : UInt64) : (lockRebal old 0 cap tlm).1 = 0 := by
  unfold lockRebal
  by_cases h : old > 0
  · simp [h]
  · have h0 : old = 0 := UInt64.toNat_inj.mp (by
      have h' : ¬ (0 : UInt64).toNat < old.toNat := fun x => h (UInt64.lt_iff_toNat_lt.mpr x)
      have : (0 : UInt64).toNat = 0 := rfl
      omega)
    subst h0
    simp

open Core.Kernels in
theorem op13_tail {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s s d m p (legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 40) (isWD : Bool)
    (act : L.active ≠ 0) (pnl : L.posPnl = 0)
    (hoi : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hr : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (hn : 0 < M.activeLegs.toNat)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ post, (do
        if L.side == SIDE_LONG then
          closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff L.rawBasis isWD
        else
          closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff L.rawBasis isWD
        Leg.set_side (legPtrAt p i) SIDE_FLAT
        Leg.set_rawBasis (legPtrAt p i) 0
        let _ ← Market.sub_activeLegs m 1
        syncLegMargins m p i curSlot
        freeLegIfEmpty p i : SolanaM Unit) s = .ok () post ∧
      Dex.read post d = D ∧
      Market.read post m = { closeM M L.side L.rawBasis with activeLegs := M.activeLegs - 1 } ∧
      PortfolioHeader.read post p =
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + 0
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + 0
                 capital := (lockRebal L.lockedMm 0 H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm 0 H.capital H.totalLockedMm).2.2 } ∧
      Leg.read post (legPtrAt p i) = zeroLeg ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read post (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
      MemStackOr s post (Op17Wall d m p (legPtrAt p i)) ∧
      LockFacts L.lockedMm 0 H.capital H.totalLockedMm := by
  have f := pf.leg hi
  obtain ⟨s1, h1, sp1, c1⟩ := close_run f c L.side L.rawBasis isWD hoi hr
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Leg_side f c1 SIDE_FLAT
  obtain ⟨s3, h3, sp3, c3⟩ := ctx_set_Leg_rawBasis f c2 0
  obtain ⟨r4, s4, h4, sp4, c4⟩ := ctx_sub_Market_activeLegs f c3 1
    (by rw [closeM_activeLegs]; show 1 ≤ M.activeLegs.toNat; omega)
  have hSp5 : MathSpecs.StackRoom s4 40 := by
    unfold MathSpecs.StackRoom at hSp ⊢
    rw [sp4, sp3, sp2, sp1]; exact hSp
  obtain ⟨s5, nM, nI, hrun, spr, a1, a2, hflat, cs, hLF⟩ := sync_run pf hi curSlot c4 hSp5 (Or.inl rfl)
    (by show _ + (closeM M L.side L.rawBasis).minMm.toNat < _; rw [closeM_minMm]; exact hMm)
    (by show _ + (closeM M L.side L.rawBasis).minMm.toNat < _; rw [closeM_minMm]; exact hIm)
    hlock hcap
  obtain ⟨hn0, hi0⟩ := hflat rfl
  subst hn0 hi0
  obtain ⟨s6, h6⟩ := op17_freeLeg_total p i s5
  obtain ⟨w7, z7, nz7, o7, hh7, dd7, mm7⟩ := freeLegIfEmpty_spec pf i hi _ s6 h6
  have rl := cs.rl
  have z := z7 (by rw [rl]; exact ⟨act, rfl, rfl, pnl, lockRebal_zero_fst _ _ _⟩)
  have wall5 := op17_wall_of_ctx f cs
  have full7 : MemStackOr s5 s6 (Op17Wall d m p (legPtrAt p i)) :=
    MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) w7
  refine ⟨s6, ?_, ?_, ?_, ?_, z, ?_, wall5.trans_same full7, hLF⟩
  · by_cases long : (L.side == SIDE_LONG) = true
    · rw [ite_eq_left long] at h1 ⊢
      exact bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 (bind_step hrun h6))))
    · rw [ite_eq_right long] at h1 ⊢
      exact bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 (bind_step hrun h6))))
  · rw [dd7, cs.rd]
  · rw [mm7, cs.rm, closeM_activeLegs]
  · rw [hh7, cs.rh]
  · intro j hj hne
    rw [o7 j hj hne]
    exact Ctx.other_leg pf hi hj (Ne.symm hne) cs

theorem settle_run' {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L)
    (hSp : MathSpecs.StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hk : L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort)) (hp : L.posPnl = 0)
    (h0 : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ (s' : SvmState) (nM nI : UInt64) (H1 : PortfolioHeader) (L1 : Leg),
      Core.Kernels.settleAndRefreshLeg d m p i curSlot true s = .ok 0 s' ∧ s'.stackSp = s.stackSp ∧
      nM.toNat ≤ M.minMm.toNat ∧ nI.toNat ≤ M.minMm.toNat ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M H1 L1 ∧
      H1 = { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                    totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                    capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
                    totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 } ∧
      L1 = { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
                    postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
                    lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  obtain ⟨s', nM, nI, a, b, c', d', e', f'⟩ := settle_run pf hi curSlot c hSp hs hr hk hp h0 hMm hIm hlock hcap
  exact ⟨s', nM, nI, _, _, a, b, c', d', e', rfl, rfl, f'⟩

theorem tot_back (base n : UInt64) (h : base.toNat + n.toNat < 2 ^ 64) :
    (if base + n ≥ n then base + n - n else 0) = base := by
  have hadd : (base + n).toNat = base.toNat + n.toNat := u64_add_toNat_noWrap h
  have hge : base + n ≥ n := UInt64.le_iff_toNat_le.mpr (by omega)
  rw [ite_eq_left hge]
  exact UInt64.toNat_inj.mp (by rw [u64_sub_toNat (by omega), hadd]; omega)

theorem hdr_final (H : PortfolioHeader) (Lm Li lk minMm nM nI : UInt64)
    (hMm : (if H.totalMm ≥ Lm then H.totalMm - Lm else 0).toNat + minMm.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ Li then H.totalIm - Li else 0).toNat + minMm.toNat < 2 ^ 64)
    (hnM : nM.toNat ≤ minMm.toNat) (hnI : nI.toNat ≤ minMm.toNat)
    (hlock : lk.toNat ≤ H.totalLockedMm.toNat) (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (hLF1 : LockFacts lk nM H.capital H.totalLockedMm)
    (hLF2 : LockFacts (lockRebal lk nM H.capital H.totalLockedMm).1 0
      (lockRebal lk nM H.capital H.totalLockedMm).2.1 (lockRebal lk nM H.capital H.totalLockedMm).2.2) :
    ({ { H with totalMm := (if H.totalMm ≥ Lm then H.totalMm - Lm else 0) + nM
                totalIm := (if H.totalIm ≥ Li then H.totalIm - Li else 0) + nI
                capital := (lockRebal lk nM H.capital H.totalLockedMm).2.1
                totalLockedMm := (lockRebal lk nM H.capital H.totalLockedMm).2.2 } with
      totalMm := (if (if H.totalMm ≥ Lm then H.totalMm - Lm else 0) + nM ≥ nM
        then (if H.totalMm ≥ Lm then H.totalMm - Lm else 0) + nM - nM else 0) + 0
      totalIm := (if (if H.totalIm ≥ Li then H.totalIm - Li else 0) + nI ≥ nI
        then (if H.totalIm ≥ Li then H.totalIm - Li else 0) + nI - nI else 0) + 0
      capital := (lockRebal (lockRebal lk nM H.capital H.totalLockedMm).1 0
        (lockRebal lk nM H.capital H.totalLockedMm).2.1 (lockRebal lk nM H.capital H.totalLockedMm).2.2).2.1
      totalLockedMm := (lockRebal (lockRebal lk nM H.capital H.totalLockedMm).1 0
        (lockRebal lk nM H.capital H.totalLockedMm).2.1 (lockRebal lk nM H.capital H.totalLockedMm).2.2).2.2 } :
      PortfolioHeader) =
    { H with totalMm := if H.totalMm ≥ Lm then H.totalMm - Lm else 0
             totalIm := if H.totalIm ≥ Li then H.totalIm - Li else 0
             capital := H.capital + lk
             totalLockedMm := H.totalLockedMm - lk } := by
  have e1 := tot_back (if H.totalMm ≥ Lm then H.totalMm - Lm else 0) nM (by omega)
  have e2 := tot_back (if H.totalIm ≥ Li then H.totalIm - Li else 0) nI (by omega)
  have z0 : ∀ x : UInt64, x + 0 = x := u64_add_0
  have hy1 := lockRebal_zero_fst (lockRebal lk nM H.capital H.totalLockedMm).1
    (lockRebal lk nM H.capital H.totalLockedMm).2.1 (lockRebal lk nM H.capital H.totalLockedMm).2.2
  obtain ⟨f1, f2⟩ := hLF1
  obtain ⟨g1, g2⟩ := hLF2
  rw [hy1] at g2
  have h0 : (0 : UInt64).toNat = 0 := rfl
  rw [h0] at g2
  have eCap : (lockRebal (lockRebal lk nM H.capital H.totalLockedMm).1 0
        (lockRebal lk nM H.capital H.totalLockedMm).2.1 (lockRebal lk nM H.capital H.totalLockedMm).2.2).2.1
      = H.capital + lk := by
    apply UInt64.toNat_inj.mp
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have eTlm : (lockRebal (lockRebal lk nM H.capital H.totalLockedMm).1 0
        (lockRebal lk nM H.capital H.totalLockedMm).2.1 (lockRebal lk nM H.capital H.totalLockedMm).2.2).2.2
      = H.totalLockedMm - lk := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat (by omega)]
    omega
  rw [e1, e2, z0, z0, eCap, eTlm]

def clearDeadIx : ByteArray := ⟨#[IxOp.clearDeadLeg]⟩

theorem op13_clearDeadLeg_constructive
    (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] clearDeadIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (live : (Market.readBytes m.data).status = STATUS_ACTIVE ∨
      (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settled : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.entryK = (if l.side = SIDE_LONG then (Market.readBytes m.data).kLong
        else (Market.readBytes m.data).kShort) ∧ l.posPnl = 0)
    (zeroOi : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      (if l.side = SIDE_LONG then (Market.readBytes m.data).oiLong
        else (Market.readBytes m.data).oiShort) = 0)
    (rawFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.rawBasis.toNat ≤ (if l.side = SIDE_LONG then (Market.readBytes m.data).rawBasisLong
        else (Market.readBytes m.data).rawBasisShort).toNat)
    (legsLeft : 0 < (Market.readBytes m.data).activeLegs.toNat)
    (mmFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (imFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (lockFits : (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64) :
    ∃ t,
      Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] clearDeadIx pid) =
        .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data =
          { closeM (Market.readBytes m.data) l.side l.rawBasis with
            activeLegs := (Market.readBytes m.data).activeLegs - 1 } ∧
        PortfolioHeader.readBytes f'.data =
          { h with totalMm := if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0
                   totalIm := if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0
                   capital := h.capital + l.lockedMm
                   totalLockedMm := h.totalLockedMm - l.lockedMm } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = Core.Kernels.Specs.zeroLeg ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  let metas := op17Metas dexKey mktKey pflKey
  let b : TxSlotBundle c metas [] clearDeadIx pid 3 :=
    mkStrictBundle bounds (by simp [metas, op17Metas]) (fun j =>
      txAccSpecs_all_nonDup_of_nodup c metas [] (by simpa only [metas, op17Metas, List.map_cons,
        List.map_nil] using distinct) j.val j.isLt)
  let di : Fin 3 := 0
  let mi : Fin 3 := 1
  let fi : Fin 3 := 2
  let dp := b.dataPtr di.val
  let mp := b.dataPtr mi.val
  let fp := b.dataPtr fi.val
  have ndD : b.nonDup di = true := rfl
  have ndM : b.nonDup mi = true := rfl
  have ndF : b.nonDup fi = true := rfl
  have getD : c.accts (b.key di) = some d := hd
  have getM : c.accts (b.key mi) = some m := hm
  have getF : c.accts (b.key fi) = some f := hf
  have wD : metaIsWritable metas (b.key di) = true := by
    simp [metas, op17Metas, di, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have wM : metaIsWritable metas (b.key mi) = true := by
    simp [metas, op17Metas, mi, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have wF : metaIsWritable metas (b.key fi) = true := by
    simp [metas, op17Metas, fi, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have ownD := owned_magic b (i := di) ndD getD owner.1 size.1 (by decide) magic.1 (err := PErr.invalidMagic)
  have ownM := owned_magic b (i := mi) ndM getM owner.2.1 size.2.1 (by decide) magic.2.1 (err := PErr.invalidMagic)
  have ownF := owned_magic b (i := fi) ndF getF owner.2.2 size.2.2 (by decide) magic.2.2 (err := PErr.invalidMagic)
  obtain ⟨_, _, _, _, _, _, dspan⟩ := b.lift_checkOwnedMagic ndD (by decide) ownD
  obtain ⟨_, _, _, _, _, _, mspan⟩ := b.lift_checkOwnedMagic ndM (by decide) ownM
  obtain ⟨_, _, _, _, _, _, fspan⟩ := b.lift_checkOwnedMagic ndF (by decide) ownF
  have ds : Dex.size.toNat ≤ (b.acct di).data.size :=
    by simp only [slot_acct b getD, size.1, Nat.le_refl]
  have ms : Market.size.toNat ≤ (b.acct mi).data.size :=
    by simp only [slot_acct b getM, size.2.1, Nat.le_refl]
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct fi).data.size :=
    by simp only [slot_acct b getF, size.2.2, Nat.le_refl]
  have preD := Dex.readBytes_eq_read_pre b ndD ds
  rw [slot_acct b getD] at preD
  have preM := Market.readBytes_eq_read_pre b ndM ms
  rw [slot_acct b getM] at preM
  obtain ⟨preF, preLeg, _⟩ := portfolioLayout.readBytes_pre b (i := fi) ndF fs
  rw [slot_acct b getF] at preF preLeg
  change PortfolioHeader.readBytes f.data = PortfolioHeader.read b.sPre (b.dataPtr fi.val) at preF
  obtain ⟨clk, clock, clockFrame, sp⟩ := clock_sample b
  have dex : Dex.read clk dp = Dex.readBytes d.data :=
    (Dex.read_eq_of_memStackOr dspan clockFrame (by simp)).trans preD.symm
  have market : Market.read clk mp = Market.readBytes m.data :=
    (Market.read_eq_of_memStackOr mspan clockFrame (by simp)).trans preM.symm
  have port : PortfolioHeader.read clk fp = PortfolioHeader.readBytes f.data :=
    (PortfolioHeader.read_eq_of_memStackOr (portfolioLayout.frame_of_spanValid fspan).hdr_spanValid
      clockFrame (by simp)).trans preF.symm
  have leg (j : UInt64) (hj : j.toNat < 8) :
      portfolioLayout.readSlot clk fp j = portfolioLayout.readSlotBytes f.data j.toNat := by
    rw [leg_read_of_frame fspan hj clockFrame]
    simpa only [UInt64.ofNat_toNat] using (preLeg j.toNat hj).symm
  have find : Core.Kernels.findLegLoop fp (Market.readBytes m.data).marketId 0 clk = .ok idx clk := by
    apply find_leg idxLt (Nat.zero_le _)
    · unfold Core.Kernels.Specs.LegMatch
      change (portfolioLayout.readSlot clk fp idx).active ≠ 0 ∧
        (portfolioLayout.readSlot clk fp idx).marketId = (Market.readBytes m.data).marketId
      rw [leg idx idxLt]
      exact ⟨target.1, target.2.1⟩
    · intro j _ hj matchFound
      have hlt : j.toNat < 8 := by omega
      rcases first j.toNat hj with h | h
      · exact matchFound.1 ((congrArg Leg.active (leg j hlt)).trans h)
      · exact h ((congrArg Leg.marketId (leg j hlt)).symm.trans matchFound.2)
  let slice := ixSlice b
  have unpack : Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, slice, b.progIdPtr) b.sPre :=
    bind_step (fwd_unpack3 b PErr.aliasedAccounts (Nat.le_refl _) (fun _ _ => rfl)).run rfl
  have hMarket : Market.require_dex mp (AccountView.keyPtr (b.slotPtr di.val))
      PErr.dexMismatch b.sPre = .ok () b.sPre := by
    apply (Market.require_dex_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (Market.read b.sPre (b.dataPtr mi.val)).dex =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr di.val))
    rw [← preM, linked.1, b.lift_read_keyPtr (i := di) ndD]
    rfl
  have hPortfolio : PortfolioHeader.require_dex fp (AccountView.keyPtr (b.slotPtr di.val))
      PErr.dexMismatch b.sPre = .ok () b.sPre := by
    apply (PortfolioHeader.require_dex_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (PortfolioHeader.read b.sPre (b.dataPtr fi.val)).dex =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr di.val))
    rw [← preF, linked.2, b.lift_read_keyPtr (i := di) ndD]
    rfl
  have mkey := b.lift_read_keyPtr (i := mi) ndM
  have mkeyClock : readPubkey clk (AccountView.keyPtr (b.slotPtr mi.val)) = mktKey := by
    have span := b.keyPtr_spanValid (i := mi) ndM
    have eq := clockFrame.readPubkey_outside span (off := 0) (by decide) (by simp)
    rw [u64_add_0] at eq
    exact eq.trans mkey
  have linkLeg : Leg.require_market (Core.Kernels.legPtrAt fp idx)
      (AccountView.keyPtr (b.slotPtr mi.val)) PErr.marketMismatch clk = .ok () clk := by
    apply (Leg.require_market_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (portfolioLayout.readSlot clk fp idx).market = _
    rw [leg idx idxLt, target.2.2.1, mkeyClock]
  have pf : PFrame dp mp fp :=
    ⟨dspan, mspan, fspan,
      b.lift_disj_data (i := di) (j := mi) (by decide) ndD ndM ds ms,
      b.lift_disj_data (i := di) (j := fi) (by decide) ndD ndF ds fs,
      b.lift_disj_data (i := mi) (j := fi) (by decide) ndM ndF ms fs⟩
  have f0 := pf.leg idxLt
  have c0 : Ctx clk clk dp mp fp (Core.Kernels.legPtrAt fp idx) (Dex.readBytes d.data)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
      (portfolioLayout.readSlotBytes f.data idx.toNat) :=
    ⟨dex, market, port, leg idx idxLt, MemStackOr.refl _ _⟩
  have room : MathSpecs.StackRoom clk 40 := by
    unfold MathSpecs.StackRoom
    rw [sp]
    decide
  generalize hL0 : portfolioLayout.readSlotBytes f.data idx.toNat = L0 at *
  generalize hM0 : Market.readBytes m.data = M0 at *
  generalize hH0 : PortfolioHeader.readBytes f.data = H0 at *
  generalize hD0 : Dex.readBytes d.data = D0 at *
  obtain ⟨sa, nM, nI, H1, L1, hsettle, spa, a1, a2, cs, hH1, hL1, hLF1⟩ := settle_run' pf idxLt c.slot c0 room
    target.2.2.2.1 target.2.2.2.2 settled.1 settled.2 zeroOi mmFits imFits lockFits capFits
  have hSpA : MathSpecs.StackRoom sa 40 := by
    unfold MathSpecs.StackRoom at room ⊢
    rw [spa]; exact room
  have c1 : Ctx sa sa dp mp fp (Core.Kernels.legPtrAt fp idx) D0
      M0 H1 L1 := ⟨cs.rd, cs.rm, cs.rh, cs.rl, MemStackOr.refl _ _⟩
  have lf1 := hLF1
  obtain ⟨lf1a, lf1b⟩ := hLF1
  have hbase1 := tot_back (if H0.totalMm ≥
      L0.cachedMm then
      H0.totalMm - L0.cachedMm
      else 0) nM (by have := mmFits; omega)
  have hbase2 := tot_back (if H0.totalIm ≥
      L0.cachedIm then
      H0.totalIm - L0.cachedIm
      else 0) nI (by have := imFits; omega)
  have t_act : L1.active ≠ 0 := by rw [hL1]; exact target.1
  have t_pnl : L1.posPnl = 0 := by rw [hL1]; exact settled.2
  have t_oi : (if L1.side = SIDE_LONG then M0.oiLong
      else M0.oiShort) = 0 := by rw [hL1]; exact zeroOi
  have t_raw : L1.rawBasis.toNat ≤ (if L1.side = SIDE_LONG then M0.rawBasisLong
      else M0.rawBasisShort).toNat := by rw [hL1]; exact rawFits
  have t_mm : (if H1.totalMm ≥ L1.cachedMm then H1.totalMm - L1.cachedMm else 0).toNat +
      M0.minMm.toNat < 2 ^ 64 := by
    rw [hH1, hL1]; dsimp only; rw [hbase1]; exact mmFits
  have t_im : (if H1.totalIm ≥ L1.cachedIm then H1.totalIm - L1.cachedIm else 0).toNat +
      M0.minMm.toNat < 2 ^ 64 := by
    rw [hH1, hL1]; dsimp only; rw [hbase2]; exact imFits
  have t_lock : L1.lockedMm.toNat ≤ H1.totalLockedMm.toNat := by
    rw [hH1, hL1]; dsimp only
    have := lockFits; omega
  have t_cap : H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64 := by
    rw [hH1]; dsimp only
    have := capFits; omega
  obtain ⟨tF, tailRun, tD, tM, tH, tL, tO, tW, hLF2⟩ := op13_tail pf idxLt c.slot c1 hSpA
    (M0.status == STATUS_WINDDOWN)
    t_act t_pnl t_oi t_raw legsLeft t_mm t_im t_lock t_cap
  have legIdx : Leg.read clk (Core.Kernels.legPtrAt fp idx) = L0 :=
    c0.rl
  have openCheck : (L0.side != SIDE_FLAT && decide (L0.rawBasis > 0)) = true :=
    (Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr target.2.2.2.1,
      decide_eq_true (UInt64.lt_iff_toNat_lt.mpr target.2.2.2.2)⟩
  have status : (M0.status == STATUS_ACTIVE || M0.status == STATUS_WINDDOWN) = true :=
    (Bool.or_eq_true _ _).mpr (live.imp beq_iff_eq.mpr beq_iff_eq.mpr)
  have hrun : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO b.sPre = .ok () tF := by
    unfold Core.TradeAndLiqOps.handleClearDeadLeg
    refine bind_step unpack ?_
    dsimp only
    refine bind_step (bind_step (writable b (i := di) ndD wD)
      (bind_step (writable b (i := mi) ndM wM) (bind_step (writable b (i := fi) ndF wF)
        (bind_step ownD (bind_step ownM ownF))))) ?_
    refine bind_step hMarket (bind_step hPortfolio ?_)
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status preM, rfl⟩) ?_
    refine bind_step (guard status) (bind_step clock ?_)
    refine bind_step ((Market.get_marketId_ok_iff ..).mpr ⟨congrArg Market.marketId market.symm, rfl⟩)
      (bind_step find (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt))) ?_))
    refine bind_step linkLeg ?_
    refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side legIdx.symm, rfl⟩)
      (bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis legIdx.symm, rfl⟩)
        (bind_step (guard openCheck) ?_))
    refine bind_step hsettle ?_
    rw [ite_eq_right (show ¬ ((0 : UInt64) > 0) from fun h =>
      absurd (UInt64.lt_iff_toNat_lt.mp h) (Nat.lt_irrefl _))]
    have eS : L1.side = L0.side := by rw [hL1]
    have eR : L1.rawBasis = L0.rawBasis := by rw [hL1]
    rw [eS, eR] at tailRun
    by_cases hb : (L0.side == SIDE_LONG) = true
    · rw [ite_eq_left hb] at tailRun ⊢
      exact tailRun
    · rw [ite_eq_right hb] at tailRun ⊢
      exact tailRun
  have dispatch : Core.dispatch ACC_MEM_LO b.sPre = .ok () tF := by
    change Core.dispatch ACC_MEM_LO (serializeTx c metas [] clearDeadIx pid) = _
    rw [route_serialized bounds (by decide)]
    exact hrun
  have eS : L1.side = L0.side := by rw [hL1]
  have eR : L1.rawBasis = L0.rawBasis := by rw [hL1]
  have hfarr := portfolioLayout.frame_of_spanValid fspan
  have settleWall := op17_wall_of_ctx f0 cs
  have wall := MemStackOr.trans_same settleWall tW
  have written : MemStackOr b.sPre tF (b.inDirtyDataSlots [0, 1, 2]) :=
    (clockFrame.weaken (fun _ h => h.elim)).trans_same (wall.weaken fun x hx => by
      rcases hx with h | h | h | h
      · have h2 : inSpan (b.dataPtr di.val) Dex.size x := h
        exact ⟨di, by decide, ndD, by unfold inSpan at h2; unfold inSpanNat; omega⟩
      · have h2 : inSpan (b.dataPtr mi.val) Market.size x := h
        exact ⟨mi, by decide, ndM, by unfold inSpan at h2; unfold inSpanNat; omega⟩
      · have h' : inSpan fp portfolioLayout.totalSize x :=
          inSpan_mono (Nat.le_refl _) (by
            have : PortfolioHeader.size.toNat ≤ portfolioLayout.totalSize.toNat := by decide
            omega) h
        have h2 : inSpan (b.dataPtr fi.val) portfolioLayout.totalSize x := h'
        exact ⟨fi, by decide, ndF, by unfold inSpan at h2; unfold inSpanNat; omega⟩
      · have h' := op17_leg_in_total hfarr idxLt h
        have h2 : inSpan (b.dataPtr fi.val) portfolioLayout.totalSize x := h'
        exact ⟨fi, by decide, ndF, by unfold inSpan at h2; unfold inSpanNat; omega⟩)
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ := Dex.readBytes_commitTx b rfl written ndD getD
    (by rw [size.1]; exact Nat.le_refl _) wD
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ := Market.readBytes_commitTx b rfl written ndM getM
    (by rw [size.2.1]; exact Nat.le_refl _) wM
  obtain ⟨f', hf', fOwn, fSz, _, fHdr, fSlots, _⟩ := portfolioLayout.readBytes_commitTx b rfl written
    ndF getF (by rw [size.2.2]; exact Nat.le_refl _) wF
  refine ⟨tF, dispatch, ?_⟩
  intro post l h
  refine ⟨⟨d', m', f', hd', hm', hf', dOwn.trans owner.1, mOwn.trans owner.2.1,
    fOwn.trans owner.2.2, dSz, mSz, fSz, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [dRead, tD]
  · rw [mRead, tM, eS, eR]
  · have fHdr' : PortfolioHeader.readBytes f'.data = PortfolioHeader.read tF fp := fHdr
    rw [fHdr', tH]
    rw [hL1] at hLF2
    rw [hH1] at hLF2
    rw [hH1, hL1]
    exact hdr_final H0 L0.cachedMm L0.cachedIm L0.lockedMm M0.minMm nM nI mmFits imFits a1 a2 lockFits
      capFits lf1 hLF2
  · rw [fSlots idx.toNat idxLt, UInt64.ofNat_toNat]
    change Leg.read tF (Core.Kernels.legPtrAt fp idx) = _
    exact tL
  · intro j hj hne
    have hjn : (UInt64.ofNat j).toNat = j := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hjne : UInt64.ofNat j ≠ idx := fun h => hne (by
      have := congrArg UInt64.toNat h
      rw [hjn] at this
      exact this)
    rw [fSlots j hj]
    change Leg.read tF (Core.Kernels.legPtrAt fp (UInt64.ofNat j)) = _
    rw [tO _ (by omega) hjne,
      Ctx.other_leg pf idxLt (by omega : (UInt64.ofNat j).toNat < 8) (Ne.symm hjne) cs]
    have := leg (UInt64.ofNat j) (by omega)
    rw [hjn] at this
    exact this
  · intro key h1 h2 h3
    apply commitTx_not_writable_eq
    simp [op17Metas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2),
      beq_false_of_ne (Ne.symm h3)]

end Op13

section Op2

open LeanSVM.Math

open Lean in
local elab "freshAccountDef" : term =>
  pure (mkConst (mkPrivateNameCore `Percolator.Core.SimpleOps
    `Percolator.Core.SimpleOps.checkFreshAccount))

abbrev zeroMarket' := Market.readBytes ByteArray.empty

/-- The data-writing tail of `handleCreateMarket` (verbatim copy; checked by `rfl` below). -/
def op2Tail (dex mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice)
    (initPrice maxStaleness imBps mmBps liqFeeBps tradeFeeBps maxMoveBps maxOi minMm
      fundingCfg : UInt64) (maxFrontBps : UInt16) : SolanaM Unit := do
  let dData := AccountView.dataPtr dex
  let mid ← Dex.get_nextMarketId dData
  Dex.set_nextMarketId dData (← checkedAdd64 mid 1)
  let mData := AccountView.dataPtr mkt
  zeroWordsRun mData (Market.size >>> 3)
  Market.set_magic mData MAGIC_MARKET
  Market.set_status mData STATUS_ACTIVE
  Market.set_maxFrontBps mData maxFrontBps
  Market.set_marketId mData mid
  Market.copy_dex mData (AccountView.keyPtr dex)
  Market.copy_oracleAuth mData (AccountView.keyPtr oracleAuth)
  Market.set_markPrice mData initPrice
  Market.set_lastOracleSlot mData (← Core.Kernels.getClockSlot)
  Market.set_maxStaleness mData maxStaleness
  Market.set_imBps mData imBps
  Market.set_mmBps mData mmBps
  Market.set_liqFeeBps mData liqFeeBps
  Market.set_tradeFeeBps mData tradeFeeBps
  Market.set_maxMoveBps mData maxMoveBps
  Market.set_maxOi mData maxOi
  Market.set_adlLong mData ADL_ONE
  Market.set_adlShort mData ADL_ONE
  Market.set_kLong mData K_ZERO
  Market.set_kShort mData K_ZERO
  Market.set_minMm mData minMm
  if ix.len >= 113 then
    Market.copy_rewardRecipient mData (ix.ptr + 81)
  Market.set_fundingCfg mData fundingCfg
  if ix.len >= 155 then
    Market.copy_insuranceAuth mData (ix.ptr + 123)
  if ix.len >= 187 then
    Market.copy_bufferAuth mData (ix.ptr + 155)


theorem zeroWordsRun_total : ∀ (n : Nat) (base off nWords : UInt64) (s : SvmState),
    nWords.toNat = n → ∃ s', CPI.zeroWords base off nWords s = .ok () s' := by
  intro n
  induction n with
  | zero =>
    intro base off nWords s hn
    have hz : nWords = 0 := UInt64.toNat_inj.mp (by rw [hn]; rfl)
    subst hz
    rw [CPI.zeroWords.eq_def]
    simp only [beq_self_eq_true, ↓reduceDIte]
    exact ⟨s, rfl⟩
  | succ k ih =>
    intro base off nWords s hn
    have hne : (nWords == 0) = false :=
      beq_eq_false_iff_ne.mpr (fun hz => by subst hz; simp at hn)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hSub : (nWords - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hn, h1]
      omega
    obtain ⟨s2, hRec⟩ := ih base (off + 8) (nWords - 1) (s.writeU64 (base + off) 0) hSub
    refine ⟨s2, ?_⟩
    rw [CPI.zeroWords.eq_def]
    simp only [hne, Bool.false_eq_true, ↓reduceDIte]
    exact bind_step (a := ()) ((storeU64_ok_iff base off 0 () s _).mpr rfl) hRec


theorem q8 (p o : UInt64) (v : UInt8) (s s' : SvmState) (h : storeU8 p o v s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  rw [(storeU8_ok_iff ..).mp h]; exact ⟨rfl, rfl⟩
theorem q16 (p o : UInt64) (v : UInt16) (s s' : SvmState) (h : storeU16 p o v s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  rw [(storeU16_ok_iff ..).mp h]; exact ⟨rfl, rfl⟩
theorem q32 (p o : UInt64) (v : UInt32) (s s' : SvmState) (h : storeU32 p o v s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  rw [(storeU32_ok_iff ..).mp h]; exact ⟨rfl, rfl⟩
theorem q64 (p o v : UInt64) (s s' : SvmState) (h : storeU64 p o v s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  rw [(storeU64_ok_iff ..).mp h]; exact ⟨rfl, rfl⟩
theorem t8 (p o : UInt64) (v : UInt8) (s : SvmState) : ∃ s', storeU8 p o v s = .ok () s' :=
  ⟨_, (storeU8_ok_iff ..).mpr rfl⟩
theorem t16 (p o : UInt64) (v : UInt16) (s : SvmState) : ∃ s', storeU16 p o v s = .ok () s' :=
  ⟨_, (storeU16_ok_iff ..).mpr rfl⟩
theorem t32 (p o : UInt64) (v : UInt32) (s : SvmState) : ∃ s', storeU32 p o v s = .ok () s' :=
  ⟨_, (storeU32_ok_iff ..).mpr rfl⟩
theorem t64 (p o v : UInt64) (s : SvmState) : ∃ s', storeU64 p o v s = .ok () s' :=
  ⟨_, (storeU64_ok_iff ..).mpr rfl⟩

/-- Fixed context of the Op 2 data tail. -/
structure G where
  dp : Ptr
  mp : Ptr
  k1 : Ptr
  k2 : Ptr
  s0 : SvmState
  D : Dex
  K1 : Pubkey
  K2 : Pubkey
  sp : UInt64
  sl : UInt64
  hvd : SpanValid dp Dex.size
  hvm : SpanValid mp Market.size
  hdm : spansDisjoint dp Dex.size mp Market.size
  hv1 : SpanValid k1 32
  hv2 : SpanValid k2 32
  hdD1 : spansDisjoint dp Dex.size k1 32
  hdD2 : spansDisjoint dp Dex.size k2 32
  hmD1 : spansDisjoint mp Market.size k1 32
  hmD2 : spansDisjoint mp Market.size k2 32

def G.W (g : G) : Ptr → Prop := fun x => inSpan g.dp Dex.size x ∨ inSpan g.mp Market.size x

def G.TI (g : G) (R : Market) (s : SvmState) : Prop :=
  Market.read s g.mp = R ∧ Dex.read s g.dp = g.D ∧ readPubkey s g.k1 = g.K1 ∧
  readPubkey s g.k2 = g.K2 ∧ MemStackOr g.s0 s g.W ∧ s.stackSp = g.sp ∧ s.slot = g.sl

theorem fieldWithin {s t : SvmState} {base size off width : UInt64}
    (hv : SpanValid base size) (fit : off.toNat + width.toNat ≤ size.toNat)
    (h : StructMemWrites base [⟨off, width⟩] s t) :
    MemStackOr s t (inSpan base size) :=
  MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
    cases List.mem_singleton.mp hg
    exact hv.inSpan_sub fit hx) h

svm_layout_ctx MarketWriteLayout (mkt : Market) (dex : Dex)

/-- Any market-span write step preserves the context invariant. -/
theorem G.step (g : G) {m : SolanaM Unit} {R : Market} (upd : Market → Market)
    {s s' : SvmState} {off w : UInt64}
    (fit : off.toNat + w.toNat ≤ Market.size.toNat)
    (hspec : ∀ s s', g.TI R s → m s = .ok () s' →
      Market.read s' g.mp = upd (Market.read s g.mp) ∧ StructMemWrites g.mp [⟨off, w⟩] s s')
    (hq : ∀ s s', m s = .ok () s' → s'.stackSp = s.stackSp ∧ s'.slot = s.slot)
    (h : m s = .ok () s') (I : g.TI R s) : g.TI (upd R) s' := by
  have I0 := I
  obtain ⟨rM, rD, rK1, rK2, fr, hsp, hsl⟩ := I
  obtain ⟨rM', wr⟩ := hspec s s' I0 h
  have step := fieldWithin g.hvm fit wr
  have q := hq s s' h
  refine ⟨?_, ?_, ?_, ?_, ?_, q.1.trans hsp, q.2.trans hsl⟩
  · rw [rM', rM]
  · have layout : MarketWriteLayout g.mp g.dp :=
      ⟨g.hvm, g.hvm.1, spansDisjoint_symm g.hdm, g.hvd, g.hvd.1⟩
    have keep := layout.preserves_dex_of_write_mkt step
    exact (show Dex.read s' g.dp = Dex.read s g.dp by svm_field_eq).trans rD
  · exact (readPubkey_eq_of_memStackOr_span g.hv1 (spansDisjoint_symm g.hmD1) step).trans rK1
  · exact (readPubkey_eq_of_memStackOr_span g.hv2 (spansDisjoint_symm g.hmD2) step).trans rK2
  · exact fr.trans_same (step.weaken (fun _ hx => Or.inr hx))

theorem G.moveClock (g : G) {R : Market} {s t : SvmState} (I : g.TI R s)
    (fclk : MemStackOr s t (fun _ => False)) (hsl : t.slot = s.slot) :
    ({ g with sp := t.stackSp } : G).TI R t := by
  obtain ⟨rM, rD, rK1, rK2, fr, _, hs⟩ := I
  have fclk' : ∀ {base sz : UInt64}, MemStackOr s t (inSpan base sz) :=
    fun {_ _} => fclk.weaken (fun _ h => h.elim)
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, hsl.trans hs⟩
  · exact (Market.read_eq_of_memStackOr g.hvm fclk (fun _ _ h => h)).trans rM
  · exact (Dex.read_eq_of_memStackOr g.hvd fclk (fun _ _ h => h)).trans rD
  · exact (readPubkey_eq_of_memStackOr_span g.hv1 (spansDisjoint_symm g.hmD1) fclk').trans rK1
  · exact (readPubkey_eq_of_memStackOr_span g.hv2 (spansDisjoint_symm g.hmD2) fclk').trans rK2
  · exact fr.trans_same (fclk.weaken (fun _ h => h.elim))

private theorem coreClock_of_ok {s t : SvmState} {r : UInt64}
    (h : LeanSVM.getClockSlot s = .ok r t) : Core.Kernels.getClockSlot s = .ok r t := by
  unfold LeanSVM.getClockSlot at h
  obtain ⟨p, u, alloc, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rc, v, clock, h⟩ := (bind_ok_iff ..).mp h
  svm_peel_fast h
  unfold Core.Kernels.getClockSlot
  exact bind_step alloc (bind_step clock (bind_step (guard (beq_iff_eq.mpr hg))
    (by simpa only [loadU64, u64_add_0] using h)))

theorem clock_at (s : SvmState) (hlo : 41 ≤ s.stackSp.toNat) (hhi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ha : s.stackSp.toNat % 8 = 0) :
    ∃ t, Core.Kernels.getClockSlot s = .ok s.slot t ∧ MemStackOr s t (fun _ => False) ∧
      t.stackSp = s.stackSp - 40 ∧ t.slot = s.slot := by
  obtain ⟨r, t, run, rfl, sp⟩ := fwd_getClockSlot s ⟨hlo, hhi⟩ ha
  exact ⟨t, coreClock_of_ok run.run, run.mem, sp, run.slotEq⟩

local macro "market_set " store:ident post:ident field:ident value:term " from " inv:term
    " into " g:term " at " s:term " with " hv:term " as " t:ident run:ident result:ident : tactic => do
  let setter := Lean.mkIdent (`Market ++ Lean.Name.mkSimple ("set_" ++ field.getId.toString))
  let reader := Lean.mkIdent (`Market ++ Lean.Name.mkSimple ("read_after_set_" ++ field.getId.toString))
  let off := Lean.mkIdent (`Market ++ Lean.Name.mkSimple (field.getId.toString ++ "Off"))
  `(tactic| (
    obtain ⟨$t, $run⟩ := $store ($g).mp $off $value $s
    have $result := G.step $g (m := $setter ($g).mp $value) (fun r => { r with $field:ident := $value })
      (by decide) (fun _ _ _ h => $reader _ _ _ _ $hv h) (fun _ _ h => $post _ _ _ _ _ h) $run $inv))

theorem op2_tail {dex mkt oracle : AccountView} {ix : LeanSVM.ByteSlice} {s : SvmState} {D : Dex}
    (initPrice maxStaleness imBps mmBps liqFeeBps tradeFeeBps maxMoveBps maxOi minMm
      fundingCfg : UInt64) (maxFrontBps : UInt16)
    (hvd : SpanValid (AccountView.dataPtr dex) Dex.size)
    (hvm : SpanValid (AccountView.dataPtr mkt) Market.size)
    (hdm : spansDisjoint (AccountView.dataPtr dex) Dex.size (AccountView.dataPtr mkt) Market.size)
    (hv1 : SpanValid (AccountView.keyPtr dex) 32) (hv2 : SpanValid (AccountView.keyPtr oracle) 32)
    (hdD1 : spansDisjoint (AccountView.dataPtr dex) Dex.size (AccountView.keyPtr dex) 32)
    (hdD2 : spansDisjoint (AccountView.dataPtr dex) Dex.size (AccountView.keyPtr oracle) 32)
    (hmD1 : spansDisjoint (AccountView.dataPtr mkt) Market.size (AccountView.keyPtr dex) 32)
    (hmD2 : spansDisjoint (AccountView.dataPtr mkt) Market.size (AccountView.keyPtr oracle) 32)
    (rD : Dex.read s (AccountView.dataPtr dex) = D)
    (room : D.nextMarketId.toNat + 1 < 2 ^ 64)
    (hlo : 41 ≤ s.stackSp.toNat) (hhi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hal : s.stackSp.toNat % 8 = 0)
    (hlen : ix.len < 113) :
    ∃ t, op2Tail dex mkt oracle ix initPrice maxStaleness imBps mmBps liqFeeBps tradeFeeBps
        maxMoveBps maxOi minMm fundingCfg maxFrontBps s = .ok () t ∧
      Dex.read t (AccountView.dataPtr dex) = { D with nextMarketId := D.nextMarketId + 1 } ∧
      Market.read t (AccountView.dataPtr mkt) = { zeroMarket' with
        magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := maxFrontBps
        marketId := D.nextMarketId, dex := readPubkey s (AccountView.keyPtr dex)
        oracleAuth := readPubkey s (AccountView.keyPtr oracle), markPrice := initPrice
        lastOracleSlot := s.slot, maxStaleness := maxStaleness, imBps := imBps, mmBps := mmBps
        liqFeeBps := liqFeeBps, tradeFeeBps := tradeFeeBps, maxMoveBps := maxMoveBps
        maxOi := maxOi, adlLong := ADL_ONE, adlShort := ADL_ONE, kLong := K_ZERO
        kShort := K_ZERO, minMm := minMm, fundingCfg := fundingCfg } ∧
      MemStackOr s t (fun x => inSpan (AccountView.dataPtr dex) Dex.size x ∨
        inSpan (AccountView.dataPtr mkt) Market.size x) := by

  have h1 : (1 : UInt64).toNat = 1 := rfl
  have fullFrame : ∀ {s t : SvmState} {base size : UInt64},
      StructMemWrites base [⟨0, size⟩] s t → MemStackOr s t (inSpan base size) :=
    fun {s t base size} h => MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      simpa only [inFieldSpan, u64_add_0] using hx) h
  have hmid : Dex.get_nextMarketId (AccountView.dataPtr dex) s = .ok D.nextMarketId s :=
    (Dex.get_nextMarketId_ok_iff ..).mpr ⟨by rw [rD], rfl⟩
  have hroom : D.nextMarketId.toNat + (1 : UInt64).toNat < 2 ^ 64 := by rw [h1]; exact room
  have hadd : checkedAdd64 D.nextMarketId 1 s = .ok (D.nextMarketId + 1) s :=
    (checkedAdd64_ok_iff ..).mpr ⟨hroom, rfl, u64_add_toNat_noWrap hroom, rfl⟩
  obtain ⟨s2, h2⟩ := t64 (AccountView.dataPtr dex) Dex.nextMarketIdOff (D.nextMarketId + 1) s
  obtain ⟨rD2, w2⟩ := Dex.read_after_set_nextMarketId _ _ _ _ hvd h2
  rw [rD] at rD2
  have fr2 := fieldWithin hvd (by decide) w2
  obtain ⟨s3, hz⟩ := zeroWordsRun_total (Market.size >>> 3).toNat (AccountView.dataPtr mkt) 0
    (Market.size >>> 3) s2 rfl
  obtain ⟨w3, sp3, _, _, h8, h16, h32, h64, hKey⟩ :=
    zeroInit_all_zero_fields (AccountView.dataPtr mkt) Market.size hvm (by decide) (s := s2) (s' := s3) hz
  obtain ⟨z, hz'⟩ : ∃ z, z = zeroMarket' := ⟨_, rfl⟩
  have z3 : Market.read s3 (AccountView.dataPtr mkt) = z := by
    rw [hz']
    unfold Market.read zeroMarket' Market.readBytes
    simp (discharger := decide) only [h8, h16, h32, h64, hKey]
    rfl
  have fr3 := fullFrame w3
  have q2 := q64 _ _ _ _ _ h2
  let g : G := ⟨AccountView.dataPtr dex, AccountView.dataPtr mkt, AccountView.keyPtr dex,
    AccountView.keyPtr oracle, s, { D with nextMarketId := D.nextMarketId + 1 },
    readPubkey s (AccountView.keyPtr dex), readPubkey s (AccountView.keyPtr oracle),
    s.stackSp, s.slot, hvd, hvm, hdm, hv1, hv2, hdD1, hdD2, hmD1, hmD2⟩
  have I3 : g.TI z s3 := by
    refine ⟨z3, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Dex.read_eq_of_memStackOr hvd fr3
        (fun x hx hy => not_inSpan_of_spansDisjoint hdm hy hx)).trans rD2
    · exact (readPubkey_eq_of_memStackOr_span hv1 (spansDisjoint_symm hmD1) fr3).trans
        (readPubkey_eq_of_memStackOr_span hv1 (spansDisjoint_symm hdD1) fr2)
    · exact (readPubkey_eq_of_memStackOr_span hv2 (spansDisjoint_symm hmD2) fr3).trans
        (readPubkey_eq_of_memStackOr_span hv2 (spansDisjoint_symm hdD2) fr2)
    · exact (fr2.weaken (fun _ hx => Or.inl hx)).trans_same (fr3.weaken (fun _ hx => Or.inr hx))
    · exact sp3.trans q2.1
    · exact ((SvmMetaPres.slot (zeroWordsRun_metaPres _ _) hz)).trans q2.2
  have hmp8 : ∀ off : UInt64, off.toNat + 32 ≤ Market.size.toNat →
      (AccountView.dataPtr mkt + off).toNat + 32 ≤ 2 ^ 64 :=
    fun off hf => (hvm.field_noWrap hf).2.1
  market_set t32 q32 magic MAGIC_MARKET from I3 into g at s3 with hvm as s4 h4 I4
  market_set t8 q8 status STATUS_ACTIVE from I4 into g at s4 with hvm as s5 h5 I5
  market_set t16 q16 maxFrontBps maxFrontBps from I5 into g at s5 with hvm as s6 h6 I6
  market_set t64 q64 marketId D.nextMarketId from I6 into g at s6 with hvm as s7 h7 I7
  have c8d : spansDisjoint (AccountView.dataPtr mkt + Market.dexOff) 32 (AccountView.keyPtr dex) 32 :=
    spansDisjoint_sub_left hvm (by decide) hmD1
  obtain ⟨s8, h8c⟩ : ∃ s8, Market.copy_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) s7 = .ok () s8 :=
    ⟨_, (pubkeyCopy_ok_iff _ _ s7 _ c8d (hmp8 Market.dexOff (by decide)) (Nat.le_of_lt hv1.2)).mpr rfl⟩
  have I8 := g.step (m := Market.copy_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex))
    (off := Market.dexOff) (w := 32)
    (fun r => { r with dex := readPubkey s (AccountView.keyPtr dex) }) (by decide)
    (fun _ _ I h => by
      obtain ⟨a, b⟩ := Market.read_after_copy_dex _ _ _ _ hvm c8d (Nat.le_of_lt hv1.2) h
      rw [I.2.2.1] at a
      exact ⟨a, b⟩)
    (fun _ _ h => by
      rw [(pubkeyCopy_ok_iff _ _ _ _ c8d (hmp8 Market.dexOff (by decide)) (Nat.le_of_lt hv1.2)).mp h]
      exact ⟨rfl, rfl⟩) h8c I7
  have c9d : spansDisjoint (AccountView.dataPtr mkt + Market.oracleAuthOff) 32
      (AccountView.keyPtr oracle) 32 := spansDisjoint_sub_left hvm (by decide) hmD2
  obtain ⟨s9, h9c⟩ : ∃ s9, Market.copy_oracleAuth (AccountView.dataPtr mkt) (AccountView.keyPtr oracle) s8 =
    .ok () s9 :=
    ⟨_, (pubkeyCopy_ok_iff _ _ s8 _ c9d (hmp8 Market.oracleAuthOff (by decide)) (Nat.le_of_lt hv2.2)).mpr rfl⟩
  have I9 := g.step (m := Market.copy_oracleAuth (AccountView.dataPtr mkt) (AccountView.keyPtr oracle))
    (off := Market.oracleAuthOff) (w := 32)
    (fun r => { r with oracleAuth := readPubkey s (AccountView.keyPtr oracle) }) (by decide)
    (fun _ _ I h => by
      obtain ⟨a, b⟩ := Market.read_after_copy_oracleAuth _ _ _ _ hvm c9d (Nat.le_of_lt hv2.2) h
      rw [I.2.2.2.1] at a
      exact ⟨a, b⟩)
    (fun _ _ h => by
      rw [(pubkeyCopy_ok_iff _ _ _ _ c9d (hmp8 Market.oracleAuthOff (by decide)) (Nat.le_of_lt hv2.2)).mp h]
      exact ⟨rfl, rfl⟩) h9c I8
  market_set t64 q64 markPrice initPrice from I9 into g at s9 with hvm as s10 h10 I10
  obtain ⟨t11, hclk, fclk, hsp11, hsl11⟩ := clock_at s10
    (by rw [I10.2.2.2.2.2.1]; exact hlo) (by rw [I10.2.2.2.2.2.1]; exact hhi)
    (by rw [I10.2.2.2.2.2.1]; exact hal)
  have hslot : s10.slot = s.slot := I10.2.2.2.2.2.2
  let g' : G := { g with sp := t11.stackSp }
  have I11 : g'.TI _ t11 := g.moveClock I10 fclk hsl11
  obtain ⟨s12, h12⟩ := t64 (AccountView.dataPtr mkt) Market.lastOracleSlotOff s10.slot t11
  have I12 := g'.step (m := Market.set_lastOracleSlot (AccountView.dataPtr mkt) s10.slot)
    (off := Market.lastOracleSlotOff) (w := 8)
    (fun r => { r with lastOracleSlot := s.slot }) (by decide)
    (fun _ _ _ h => by
      have := Market.read_after_set_lastOracleSlot _ _ _ _ hvm h
      rw [hslot] at this
      exact this)
    (fun _ _ h => q64 _ _ _ _ _ h) h12 I11
  market_set t64 q64 maxStaleness maxStaleness from I12 into g' at s12 with hvm as s13 h13 I13
  market_set t64 q64 imBps imBps from I13 into g' at s13 with hvm as s14 h14 I14
  market_set t64 q64 mmBps mmBps from I14 into g' at s14 with hvm as s15 h15 I15
  market_set t64 q64 liqFeeBps liqFeeBps from I15 into g' at s15 with hvm as s16 h16 I16
  market_set t64 q64 tradeFeeBps tradeFeeBps from I16 into g' at s16 with hvm as s17 h17 I17
  market_set t64 q64 maxMoveBps maxMoveBps from I17 into g' at s17 with hvm as s18 h18 I18
  market_set t64 q64 maxOi maxOi from I18 into g' at s18 with hvm as s19 h19 I19
  market_set t64 q64 adlLong ADL_ONE from I19 into g' at s19 with hvm as s20 h20 I20
  market_set t64 q64 adlShort ADL_ONE from I20 into g' at s20 with hvm as s21 h21 I21
  market_set t64 q64 kLong K_ZERO from I21 into g' at s21 with hvm as s22 h22 I22
  market_set t64 q64 kShort K_ZERO from I22 into g' at s22 with hvm as s23 h23 I23
  market_set t64 q64 minMm minMm from I23 into g' at s23 with hvm as s24 h24 I24
  market_set t64 q64 fundingCfg fundingCfg from I24 into g' at s24 with hvm as s25 h25 I25
  have n113 : ¬ (ix.len ≥ 113) := fun h => absurd (UInt64.lt_iff_toNat_lt.mp hlen)
    (Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp h))
  have n155 : ¬ (ix.len ≥ 155) := fun h => n113 (UInt64.le_trans (by decide) h)
  have n187 : ¬ (ix.len ≥ 187) := fun h => n113 (UInt64.le_trans (by decide) h)
  refine ⟨s25, ?_, ?_, ?_, ?_⟩
  · unfold op2Tail
    refine bind_step hmid (bind_step hadd (bind_step h2 (bind_step hz ?_)))
    refine bind_step h4 (bind_step h5 (bind_step h6 (bind_step h7 (bind_step h8c (bind_step h9c
      (bind_step h10 (bind_step hclk (bind_step h12 (bind_step h13 (bind_step h14 (bind_step h15
      (bind_step h16 (bind_step h17 (bind_step h18 (bind_step h19 (bind_step h20 (bind_step h21
      (bind_step h22 (bind_step h23 (bind_step h24 ?_))))))))))))))))))))
    rw [ite_eq_right n113]
    dsimp only
    refine bind_step h25 ?_
    simp only [n155, n187, ↓reduceIte]
    rfl
  · exact I25.2.1
  · rw [← hz']
    exact I25.1
  · exact I25.2.2.2.2.1

theorem headerSpan {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k)
    {i : Fin k} (nd : b.nonDup i = true) : SpanValid (b.slotPtr i.val) 88 := by
  obtain ⟨lo, hi, _⟩ := b.slot_info nd
  have h : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by change (b.slotPtr i.val).toNat + 88 < 2 ^ 64; omega⟩

theorem selfKeyDisj {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k)
    {i : Fin k} (nd : b.nonDup i = true) (sz : UInt64) :
    spansDisjoint (b.dataPtr i.val) sz (AccountView.keyPtr (b.slotPtr i.val)) 32 := by
  have hv := (headerSpan b nd).2
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hd := dataPtr_toNat_of_lt (a := b.slotPtr i.val) hv
  have hk := keyPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  right
  change (AccountView.keyPtr (b.slotPtr i.val)).toNat + (32 : UInt64).toNat ≤ (AccountView.dataPtr (b.slotPtr
    i.val)).toNat
  rw [hd, hk]
  have h32 : (32 : UInt64).toNat = 32 := rfl
  omega

theorem dataKeyDisj {c m sg ix p k} (b : TxSlotBundle c m sg ix p k)
    {i j : Fin k} (hne : j ≠ i) (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    {sz : Ptr} (fit : sz.toNat ≤ (b.acct i).data.size) :
    spansDisjoint (b.dataPtr i.val) sz (AccountView.keyPtr (b.slotPtr j.val)) 32 := by
  have hv := headerSpan b nj
  have larger := (b.disj_hdr hne nj ni).2
  have h := spansDisjoint_sub_left hv (o1 := ABI.accKeyOffset) (w1 := 32) (by decide) larger
  apply spansDisjoint_symm
  have hs := b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  change (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at hs
  have hr : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hm : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold spansDisjoint at h ⊢
  have hB : (UInt64.ofNat (b.acct i).data.size + ABI.maxPermittedDataIncrease).toNat =
      (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [hB] at h
  change (b.slotPtr j.val + ABI.accKeyOffset).toNat + (32 : UInt64).toNat ≤ _ ∨
    _ ≤ (b.slotPtr j.val + ABI.accKeyOffset).toNat
  exact h.elim Or.inl (fun hh => Or.inr (by omega))

theorem fresh_ok {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) (wr : metaIsWritable metas (b.key i) = true)
    {a : ChainAcct} {size : UInt64}
    (ha : c.accts (b.key i) = some a) (ho : a.owner = pid) (hs : a.data.size = size.toNat)
    (fit : 4 ≤ size.toNat) (hm : byteArrayReadU32 a.data 0 = 0) :
    (freshAccountDef) (b.slotPtr i.val) b.progIdPtr size b.sPre = .ok () b.sPre := by
  have own := owned_magic b (i := i) nd ha ho hs fit hm (err := Err.accountAlreadyInitialized)
  change (do
    AccountView.requireWritable (b.slotPtr i.val)
    checkOwned (b.slotPtr i.val) b.progIdPtr size
    checkUninitErr (b.slotPtr i.val)) b.sPre = .ok () b.sPre
  exact bind_step (writable b (i := i) nd wr) own

def cmMetas (dexKey mktKey mintKey oracleKey : Pubkey) : List TxAccMeta :=
  mkMetas [(dexKey, true), (mktKey, true), (mintKey, false), (oracleKey, false)]

/-- Validity of the CreateMarket parameters, mirroring the handler guards (trade fee 0,
no optional trailing instruction data). -/
def MarketParamsOk (initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness
    minMm : UInt64) : Prop :=
  0 < minMm ∧ (0 < initPrice ∧ initPrice ≤ MAX_PRICE) ∧
  (1 ≤ maxStaleness ∧ maxStaleness ≤ MAX_STALENESS) ∧
  (0 < mmBps ∧ mmBps < imBps ∧ imBps ≤ BPS_DEN) ∧
  (liqFeeBps ≤ mmBps ∧ maxMoveBps ≤ 1500) ∧
  (let k5 := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
   let liq := liqFeeBps + (liqFeeBps * k5 + 9999) / 10000
   k5.toNat + liq.toNat < 2 ^ 64 ∧ k5 + liq ≤ mmBps ∧
   mmBps.toNat + maxMoveBps.toNat < 2 ^ 64 ∧ mmBps + maxMoveBps ≤ imBps) ∧
  (0 < maxOi ∧ maxOi ≤ MAX_OI) ∧
  (maxOi.toNat * initPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat

theorem op2_initMarket_constructive
    (c : Chain) (pid dexKey mktKey mintKey oracleKey : Pubkey) (d m : ChainAcct)
    (distinct : [dexKey, mktKey, mintKey, oracleKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (downer : d.owner = pid) (mowner : m.owner = pid)
    (dsize : d.data.size = Dex.size.toNat) (msize : m.data.size = Market.size.toNat)
    (dmagic : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (fresh : byteArrayReadU32 m.data 0 = 0)
    (quote : (Dex.readBytes d.data).quoteMint = mintKey)
    (room : (Dex.readBytes d.data).nextMarketId.toNat + 1 < 2 ^ 64)
    (ix : ByteArray) (isz : 81 ≤ ix.size) (isz' : ix.size < 113)
    (op : byteArrayRead ix 0 = IxOp.createMarket)
    (initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm : UInt64)
    (r1 : byteArrayReadU64 ix 1 = initPrice) (r9 : byteArrayReadU64 ix 9 = imBps)
    (r17 : byteArrayReadU64 ix 17 = mmBps) (r25 : byteArrayReadU64 ix 25 = liqFeeBps)
    (r33 : byteArrayReadU64 ix 33 = 0) (r41 : byteArrayReadU64 ix 41 = maxMoveBps)
    (r49 : byteArrayReadU64 ix 49 = maxOi) (r65 : byteArrayReadU64 ix 65 = maxStaleness)
    (r73 : byteArrayReadU64 ix 73 = minMm)
    (params : MarketParamsOk initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm)
    (bounds : AgaveTxBounds c (cmMetas dexKey mktKey mintKey oracleKey) [] ix) :
    ∃ t,
      Core.dispatch ACC_MEM_LO
        (serializeTx c (cmMetas dexKey mktKey mintKey oracleKey) [] ix pid) = .ok () t ∧
      let post := commitTx c (cmMetas dexKey mktKey mintKey oracleKey) [] t
      (∃ d' m', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        d'.owner = pid ∧ d'.data.size = Dex.size.toNat ∧
        m'.owner = pid ∧ m'.data.size = Market.size.toNat ∧
        Dex.readBytes d'.data = { Dex.readBytes d.data with
          nextMarketId := (Dex.readBytes d.data).nextMarketId + 1 } ∧
        Market.readBytes m'.data = { zeroMarket' with
          magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0
          marketId := (Dex.readBytes d.data).nextMarketId
          dex := dexKey, oracleAuth := oracleKey, markPrice := initPrice
          lastOracleSlot := c.slot, maxStaleness := maxStaleness
          imBps := imBps, mmBps := mmBps, liqFeeBps := liqFeeBps, tradeFeeBps := 0
          maxMoveBps := maxMoveBps, maxOi := maxOi, adlLong := ADL_ONE, adlShort := ADL_ONE
          kLong := K_ZERO, kShort := K_ZERO, minMm := minMm, fundingCfg := 0 }) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → post.accts key = c.accts key := by
  let metas := cmMetas dexKey mktKey mintKey oracleKey
  let b : TxSlotBundle c metas [] ix pid 4 :=
    mkStrictBundle bounds (by simp [metas, cmMetas]) (fun j =>
      txAccSpecs_all_nonDup_of_nodup c metas [] (by simpa only [metas, cmMetas, mkMetas,
        List.map_cons, List.map_nil] using distinct) j.val j.isLt)
  let di : Fin 4 := 0
  let mi : Fin 4 := 1
  let ki : Fin 4 := 2
  let oi : Fin 4 := 3
  have ndD : b.nonDup di = true := rfl
  have ndM : b.nonDup mi = true := rfl
  have ndK : b.nonDup ki = true := rfl
  have ndO : b.nonDup oi = true := rfl
  have getD : c.accts (b.key di) = some d := hd
  have getM : c.accts (b.key mi) = some m := hm
  have wD : metaIsWritable metas (b.key di) = true := by
    simp [metas, cmMetas, mkMetas, di, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have wM : metaIsWritable metas (b.key mi) = true := by
    simp [metas, cmMetas, mkMetas, mi, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  let slice := ixSlice b
  have unpack : Lifecycle.CreateMarketAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, slice, b.progIdPtr) b.sPre :=
    bind_step (fwd_unpack4 b PErr.aliasedAccounts (Nat.le_refl _) (fun _ _ => rfl)).run rfl
  have isz64 : ix.size < 2 ^ 64 := by have := bounds.2.2; omega
  have ixlen : slice.len.toNat = ix.size := by
    change (UInt64.ofNat ix.size).toNat = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt isz64]
  have szLe : Dex.size.toNat ≤ (b.acct di).data.size := by
    simp only [slot_acct b getD, dsize, Nat.le_refl]
  have preD := Dex.readBytes_eq_read_pre b ndD szLe
  rw [slot_acct b getD] at preD
  have ownD := owned_magic b (i := di) ndD getD downer dsize (by decide) dmagic
    (err := PErr.invalidMagic)
  have freshM := fresh_ok b (i := mi) ndM wM getM mowner msize (by decide) fresh
  have quoteOk : Dex.require_quoteMint (AccountView.dataPtr (b.slotPtr 0))
      (AccountView.keyPtr (b.slotPtr 2)) PErr.mintMismatch b.sPre = .ok () b.sPre := by
    apply (Dex.require_quoteMint_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (Dex.read b.sPre (b.dataPtr di.val)).quoteMint =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr ki.val))
    rw [← preD, quote, b.lift_read_keyPtr (i := ki) ndK]
    rfl
  have ld (off : UInt64) (v : UInt64) (fit : off.toNat + 8 ≤ ix.size)
      (h : byteArrayReadU64 ix off.toNat = v) : loadU64 slice.ptr off b.sPre = .ok v b.sPre :=
    (loadU64_ok_iff ..).mpr ⟨((readIxWord b off fit).trans h).symm, rfl⟩
  have ms : Market.size.toNat ≤ (b.acct mi).data.size := by
    simp only [slot_acct b getM, msize, Nat.le_refl]
  have lenD := (b.slot_info (i := di) ndD).2.2.2.2.2.2.1
  rw [slot_acct b getD, dsize, UInt64.ofNat_toNat] at lenD
  have lenM := (b.slot_info (i := mi) ndM).2.2.2.2.2.2.1
  rw [slot_acct b getM, msize, UInt64.ofNat_toNat] at lenM
  have hvd := b.slot_dataSpanValid_of_eq (i := di) ndD lenD
  have hvm := b.slot_dataSpanValid_of_eq (i := mi) ndM lenM
  have hdm := b.lift_disj_data (i := di) (j := mi) (by decide) ndD ndM szLe ms
  unfold MarketParamsOk at params
  dsimp only at params
  obtain ⟨pMm, ⟨pP1, pP2⟩, ⟨pS1, pS2⟩, ⟨pM1, pM2, pM3⟩, ⟨pL1, pL2⟩, ⟨pA, pB, pC, pD⟩,
    ⟨pO1, pO2⟩, pN⟩ := params
  have bsp : b.sPre.stackSp = STACK_MEM_HI := rfl
  have hq8 : MathSpecs.StackRoom b.sPre 8 := by
    unfold MathSpecs.StackRoom
    rw [bsp]
    exact ⟨by decide, Nat.le_refl _⟩
  have hNoOv : (maxOi.toNat * initPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt pN (by decide)
  obtain ⟨q, s1, runQ, hqv, hSp1, _⟩ := Math.mulDiv64Ceil_succeeds maxOi initPrice POS_SCALE
    b.sPre (by decide) hNoOv (by rw [bsp]; decide)
  have hstk := WritesWithin.mulDiv64Ceil_stack_frame maxOi initPrice POS_SCALE q b.sPre s1
    (by rw [bsp]; decide) (by rw [bsp]; exact Nat.le_refl _) runQ
  have frame1 : MemStackOr b.sPre s1 (fun _ => False) :=
    Core.Kernels.Specs.memStackOr_false_of_stack hstk
  have slot1 : s1.slot = b.sPre.slot := SvmMetaPres.slot (SvmMetaPres.mdc _ _ _) runQ
  have rD1 : Dex.read s1 (b.dataPtr di.val) = Dex.readBytes d.data :=
    (Dex.read_eq_of_memStackOr hvd frame1 (fun _ _ h => h)).trans preD.symm
  have kd1 : readPubkey s1 (AccountView.keyPtr (b.slotPtr di.val)) = dexKey :=
    (readPubkey_eq_of_memStackOr_span (b.keyPtr_spanValid ndD)
      (spansDisjoint_symm (selfKeyDisj b ndD 0)) (frame1.weaken (fun _ h => h.elim))).trans
      (b.lift_read_keyPtr ndD)
  have ko1 : readPubkey s1 (AccountView.keyPtr (b.slotPtr oi.val)) = oracleKey :=
    (readPubkey_eq_of_memStackOr_span (b.keyPtr_spanValid ndO)
      (spansDisjoint_symm (selfKeyDisj b ndO 0)) (frame1.weaken (fun _ h => h.elim))).trans
      (b.lift_read_keyPtr ndO)
  have hlo1 : 41 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      s1.stackSp.toNat % 8 = 0 := by
    rcases hSp1 with h | h <;> rw [h, bsp] <;> decide
  have hlen : slice.len < 113 := UInt64.lt_iff_toNat_lt.mpr (by rw [ixlen]; exact isz')
  obtain ⟨t, tailRun, tD, tM, tF⟩ := op2_tail (dex := b.slotPtr 0) (mkt := b.slotPtr 1)
    (oracle := b.slotPtr 3) (ix := slice) (s := s1) (D := Dex.readBytes d.data)
    initPrice maxStaleness imBps mmBps liqFeeBps 0 maxMoveBps maxOi minMm 0 0
    hvd hvm hdm (b.keyPtr_spanValid (i := di) ndD) (b.keyPtr_spanValid (i := oi) ndO)
    (selfKeyDisj b (i := di) ndD Dex.size) (dataKeyDisj b (i := di) (j := oi) (by decide) ndD ndO szLe)
    (dataKeyDisj b (i := mi) (j := di) (by decide) ndM ndD ms)
    (dataKeyDisj b (i := mi) (j := oi) (by decide) ndM ndO ms)
    rD1 room hlo1.1 hlo1.2.1 hlo1.2.2 hlen
  have hrun : Core.SimpleOps.handleCreateMarket ACC_MEM_LO b.sPre = .ok () t := by
    unfold Core.SimpleOps.handleCreateMarket
    have ge81 : slice.len ≥ 81 := UInt64.le_iff_toNat_le.mpr (by rw [ixlen]; exact isz)
    have n121 : ¬ (slice.len ≥ 121) := fun h => absurd (UInt64.le_iff_toNat_le.mp h)
      (by rw [ixlen]; have : (121 : UInt64).toNat = 121 := rfl; omega)
    have n123 : ¬ (slice.len ≥ 123) := fun h => absurd (UInt64.le_iff_toNat_le.mp h)
      (by rw [ixlen]; have : (123 : UInt64).toNat = 123 := rfl; omega)
    refine bind_step unpack ?_
    refine bind_step (guard (decide_eq_true ge81)) ?_
    refine bind_step (writable b (i := di) ndD wD) ?_
    refine bind_step ownD ?_
    refine bind_step freshM ?_
    refine bind_step quoteOk ?_
    refine bind_step (ld 1 initPrice (by exact Nat.le_trans (by decide) isz) r1) ?_
    refine bind_step (ld 9 imBps (by exact Nat.le_trans (by decide) isz) r9) ?_
    refine bind_step (ld 17 mmBps (by exact Nat.le_trans (by decide) isz) r17) ?_
    refine bind_step (ld 25 liqFeeBps (by exact Nat.le_trans (by decide) isz) r25) ?_
    refine bind_step (ld 33 0 (by exact Nat.le_trans (by decide) isz) r33) ?_
    refine bind_step (ld 41 maxMoveBps (by exact Nat.le_trans (by decide) isz) r41) ?_
    refine bind_step (ld 49 maxOi (by exact Nat.le_trans (by decide) isz) r49) ?_
    refine bind_step (ld 65 maxStaleness (by exact Nat.le_trans (by decide) isz) r65) ?_
    refine bind_step (ld 73 minMm (by exact Nat.le_trans (by decide) isz) r73) ?_
    rw [ite_eq_right n121]
    refine bind_step (a := (0 : UInt64)) rfl ?_
    dsimp only
    rw [ite_eq_right n123]
    refine bind_step (a := (0 : UInt16)) rfl ?_
    refine bind_step (guard (decide_eq_true pMm)) ?_
    refine bind_step (guard (decide_eq_true (by decide))) ?_
    rw [ite_eq_right (by decide : ¬ ((0 : UInt64) > 0))]
    refine bind_step (guard (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨pP1, pP2⟩)) ?_
    refine bind_step (guard (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨pS1, pS2⟩)) ?_
    refine bind_step (guard (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨pM1, pM2⟩, pM3⟩)) ?_
    refine bind_step (guard (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨pL1, pL2⟩)) ?_
    refine bind_step ((checkedAdd64_ok_iff ..).mpr ⟨pA, rfl, u64_add_toNat_noWrap pA, rfl⟩) ?_
    refine bind_step ((checkedAdd64_ok_iff ..).mpr ⟨pC, rfl, u64_add_toNat_noWrap pC, rfl⟩) ?_
    refine bind_step (guard (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨pB, pD⟩)) ?_
    refine bind_step (guard (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨by decide, pO1⟩,
      pO2⟩)) ?_
    refine bind_step (a := ()) (by unfold Core.Kernels.checkFundingCfg; simp; rfl) ?_
    refine bind_step runQ ?_
    refine bind_step (guard (decide_eq_true (UInt64.le_iff_toNat_le.mpr (by rw [hqv]; exact pN)))) ?_
    exact tailRun
  have dispatch : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    change Core.dispatch ACC_MEM_LO (serializeTx c metas [] ix pid) = _
    rw [route_serialized bounds (by omega), op]
    exact hrun
  have written : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1]) :=
    (frame1.weaken (fun _ h => h.elim)).trans_same (tF.weaken fun x hx => by
      rcases hx with h | h
      · have h2 : inSpan (b.dataPtr di.val) Dex.size x := h
        exact ⟨di, by decide, ndD, by unfold inSpan at h2; unfold inSpanNat; omega⟩
      · have h2 : inSpan (b.dataPtr mi.val) Market.size x := h
        exact ⟨mi, by decide, ndM, by unfold inSpan at h2; unfold inSpanNat; omega⟩)
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ := Dex.readBytes_commitTx b rfl written ndD getD
    (by rw [dsize]; exact Nat.le_refl _) wD
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ := Market.readBytes_commitTx b rfl written ndM getM
    (by rw [msize]; exact Nat.le_refl _) wM
  have hslotC : b.sPre.slot = c.slot := rfl
  have kd1' : readPubkey s1 (AccountView.keyPtr (b.slotPtr 0)) = dexKey := kd1
  have ko1' : readPubkey s1 (AccountView.keyPtr (b.slotPtr 3)) = oracleKey := ko1
  refine ⟨t, dispatch, ?_⟩
  intro post
  refine ⟨⟨d', m', hd', hm', dOwn.trans downer, dSz.trans dsize, mOwn.trans mowner,
    mSz.trans msize, ?_, ?_⟩, ?_⟩
  · rw [dRead]; exact tD
  · rw [mRead]
    refine Eq.trans tM ?_
    rw [kd1', ko1', slot1, hslotC]
  · intro key h1 h2
    apply commitTx_not_writable_eq
    simp [cmMetas, mkMetas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)]

theorem bounds_one (c : Chain) (k : Pubkey) (w : Bool) (ix : ByteArray) (sz : Nat)
    (hsz : (c.acctOrEmpty k).data.size = sz) (hsmall : sz + ix.size < 2 ^ 40) :
    AgaveTxBounds c [⟨k, w⟩] [] ix := by
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  refine ⟨by simp, ?_, ?_⟩
  · intro m hm
    have : m = ⟨k, w⟩ := List.mem_singleton.mp hm
    subst this
    change (c.acctOrEmpty k).data.size + _ < _
    rw [hsz, hR]
    omega
  · have hlen : (UInt64.ofNat sz).toNat = sz := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hb := accStride_bounds (UInt64.ofNat sz) (by rw [hlen, hR]; omega)
    obtain ⟨spec, hspec, hdup, hdl⟩ : ∃ spec : SerializedAccSpec,
        txAccSpecs c [⟨k, w⟩] [] = [spec] ∧ spec.isDup = false ∧
        spec.dataLen = UInt64.ofNat (c.acctOrEmpty k).data.size := ⟨_, rfl, rfl, rfl⟩
    rw [hsz] at hdl
    have hst : spec.stride.toNat ≤ sz + 10343 := by
      have := (accStride_bounds (UInt64.ofNat sz) (by rw [hlen, hR]; omega)).2
      unfold SerializedAccSpec.stride
      rw [hdup, hdl]
      simpa [hlen, hR] using this
    have htot : totalAccsBytes (txAccSpecs c [⟨k, w⟩] []) ≤ sz + 10343 := by
      rw [hspec]
      change spec.stride.toNat + 0 ≤ _
      omega
    have hA : ACC_MEM_LO.toNat = 0x400000000 := rfl
    omega

section WindDownCommit
open LeanSVM.Verify.WireAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.FrameAuto

private theorem compiledTarget {c metas sg ix pid n} {prog : SvmProgram}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop} {t : SvmState}
    (b : TxSlotBundle c metas sg ix pid n) (written : List (Fin n))
    (cert : TxExecState (dirtyData b written) (prog ACC_MEM_LO) b.sPre () t)
    (writable : ∀ i ∈ written, WritableSlot b i) (cover : CommitCoverage b written)
    (signers : ∀ k ∈ sg, allowedSigners k ∧ ¬ isOffCurve k) :
    ProgramAgaveStep pid prog isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard c (commitTx c metas sg t) sg := by
  svm_tx_step b dirty written using [cert]

theorem op14_windDown_certified (c : Chain) (pid mktKey : Pubkey) (a : ChainAcct)
    (ha : c.accts mktKey = some a) (ho : a.owner = pid) (hs : a.data.size = Market.size.toNat)
    (hm : (Market.readBytes a.data).magic = MAGIC_MARKET) (active : (Market.readBytes a.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes a.data).lastOracleSlot.toNat +
      (Market.readBytes a.data).maxStaleness.toNat < c.slot.toNat)
    (hB : AgaveTxBounds c (windDownMetas mktKey) [] windDownIx) :
    let metas := windDownMetas mktKey
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c metas [] windDownIx pid) = .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
          (matcherIxGuard : ByteArray → Prop),
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard c (commitTx c metas [] t) []) ∧
      (∃ a', (commitTx c metas [] t).accts mktKey = some a' ∧ a'.owner = pid ∧
        a'.data.size = Market.size.toNat ∧ Market.readBytes a'.data = { Market.readBytes a.data with
          status := STATUS_WINDDOWN }) ∧
      ∀ key, key ≠ mktKey → (commitTx c metas [] t).accts key = c.accts key := by
  let metas := windDownMetas mktKey
  let b : TxSlotBundle c metas [] windDownIx pid 1 :=
    mkStrictBundle hB (by simp [metas, windDownMetas]) (fun i =>
      txAccSpecs_all_nonDup_of_nodup c metas [] (by simp [metas, windDownMetas]) i.val i.isLt)
  have nd (i : Fin 1) : b.nonDup i = true := rfl
  have writable : metaIsWritable metas (b.key (0 : Fin 1)) = true := by
    change metaIsWritable metas mktKey = true
    simp [metaIsWritable, metas, windDownMetas]
  have acct : c.accts (b.key (0 : Fin 1)) = some a := ha
  have size : (b.acct 0).data.size = Market.size.toNat := (congrArg (·.data.size) (slot_acct b acct)).trans hs
  have own := owned_magic b (nd 0) acct ho hs (by decide) hm (err := PErr.invalidMagic)
  have wr := Percolator.Verify.TypedWindDownAndLiveness.writable b (nd 0) writable
  have unpack : StartWindDownAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, ixSlice b, b.progIdPtr) b.sPre := by
    unfold StartWindDownAccs.unpack
    exact bind_step (fwd_unpack1 b _ (by decide) (fun i _ => nd i)).run
      (bind_step wr (bind_step own rfl))
  obtain ⟨r, clk, clock, rfl, _⟩ := fwd_getClockSlot b.sPre
    ⟨by
      change 41 ≤ STACK_MEM_HI.toNat
      decide, Nat.le_refl _⟩ (by
        change STACK_MEM_HI.toNat % 8 = 0
        decide)
  have coreRun := coreClock_of_ok clock.run
  obtain ⟨_, _, _, _, _, _, span⟩ := b.lift_checkOwnedMagic (nd 0) (by decide) own
  have pre := Market.readBytes_eq_read_pre b (nd 0) (Nat.le_of_eq size.symm)
  rw [slot_acct b acct] at pre
  have readClk := (Market.read_eq_of_memStackOr span clock.mem (by simp)).trans pre.symm
  have le : (Market.readBytes a.data).lastOracleSlot ≤ c.slot := UInt64.le_iff_toNat_le.mpr (by omega)
  let last := (Market.readBytes a.data).lastOracleSlot
  have age : (if c.slot ≥ last then c.slot - last else 0) > (Market.readBytes a.data).maxStaleness := by
    rw [ite_eq_left le]
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [UInt64.toNat_sub_of_le _ _ le]
    omega
  let t := clk.writeU8 (b.dataPtr 0 + Market.statusOff) STATUS_WINDDOWN
  have run : Core.SimpleOps.handleStartWindDown ACC_MEM_LO b.sPre = .ok () t := by
    unfold Core.SimpleOps.handleStartWindDown
    refine bind_step unpack ?_
    dsimp only
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status pre, rfl⟩)
      (bind_step (guard (beq_iff_eq.mpr active)) (bind_step coreRun ?_))
    refine bind_step ((Market.get_lastOracleSlot_ok_iff ..).mpr ⟨congrArg Market.lastOracleSlot readClk.symm, rfl⟩)
      (bind_step ((Market.get_maxStaleness_ok_iff ..).mpr ⟨congrArg Market.maxStaleness readClk.symm, rfl⟩)
        (bind_step (guard (decide_eq_true age)) rfl))
  have disp : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    change Core.dispatch ACC_MEM_LO (serializeTx c metas [] windDownIx pid) = _
    rw [route_serialized hB (by decide)]
    exact run
  have postMem : MemStackOr b.sPre t (dirtyData b [0]) :=
    clock.mem.stack_then <| (fwd_storeU8 (b.dataPtr 0) Market.statusOff STATUS_WINDDOWN clk).mem.weaken
      (fun _ h => in_dirtyData_small (i := 0) (by decide) (nd 0) (by decide) h)
  have cert : TxExecState (dirtyData b [0]) (Core.dispatch ACC_MEM_LO) b.sPre () t :=
    ⟨disp, postMem, clock.spGe, clock.slotEq, clock.clockUnixTs, clock.clockEpoch⟩
  have cover : CommitCoverage b [0] :=
    commitCoverage_of_present (by simp [metas, windDownMetas, ha])
  have writableSlots : ∀ i ∈ ([0] : List (Fin 1)), WritableSlot b i :=
    writable_cons ⟨nd 0, writable⟩ writable_nil
  have slots := commit_dirty_and_clean (b := b) rfl postMem writableSlots cover [] (by simp)
  have slot := slots.readback 0 (by decide)
  have old := slot_acct b acct
  have finalSize := (commitSlot_dataSize slot).trans size
  have finalOwner := slot.owner_eq.trans ((congrArg ChainAcct.owner old).trans ho)
  have frame (key : Pubkey) (ne : key ≠ mktKey) : (commitTx c metas [] t).accts key = c.accts key :=
    slots.clean key (by
      change key ∉ [mktKey]
      simpa only [List.mem_singleton] using ne)
  have read := commitSlot_readStruct slot (svm_codec Market) (Nat.le_of_eq size.symm)
  have status := (Market.read_after_set_status _ _ _ _ span
    (show Market.set_status (b.dataPtr 0) STATUS_WINDDOWN clk = .ok () t from rfl)).1
  refine ⟨t, disp, fun _ _ _ _ _ => compiledTarget b [0] cert writableSlots cover (by simp),
    ⟨_, slot.lookup, finalOwner, finalSize, ?_⟩, frame⟩
  rw [readClk] at status
  exact read.trans status
end WindDownCommit

/-- Reachability of the wind-down trigger from an initialized Dex and a preallocated,
zero-magic, program-owned market account: Op 2 (`CreateMarket`) succeeds, a slot advance to any
`ns` strictly past `c.slot + maxStaleness` keeps the accounts, and then the permissionless Op 14
(`StartWindDown`) succeeds on the resulting chain.  Every intermediate chain is an explicit
function of `c` (`commitTx` of the actual entrypoint post-state, then a slot update). -/
theorem dex_to_windDown_reachable
    (c : Chain) (pid dexKey mktKey mintKey oracleKey : Pubkey) (d m : ChainAcct)
    (distinct : [dexKey, mktKey, mintKey, oracleKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (downer : d.owner = pid) (mowner : m.owner = pid)
    (dsize : d.data.size = Dex.size.toNat) (msize : m.data.size = Market.size.toNat)
    (dmagic : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (fresh : byteArrayReadU32 m.data 0 = 0)
    (quote : (Dex.readBytes d.data).quoteMint = mintKey)
    (room : (Dex.readBytes d.data).nextMarketId.toNat + 1 < 2 ^ 64)
    (ix : ByteArray) (isz : 81 ≤ ix.size) (isz' : ix.size < 113)
    (op : byteArrayRead ix 0 = IxOp.createMarket)
    (initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm : UInt64)
    (r1 : byteArrayReadU64 ix 1 = initPrice) (r9 : byteArrayReadU64 ix 9 = imBps)
    (r17 : byteArrayReadU64 ix 17 = mmBps) (r25 : byteArrayReadU64 ix 25 = liqFeeBps)
    (r33 : byteArrayReadU64 ix 33 = 0) (r41 : byteArrayReadU64 ix 41 = maxMoveBps)
    (r49 : byteArrayReadU64 ix 49 = maxOi) (r65 : byteArrayReadU64 ix 65 = maxStaleness)
    (r73 : byteArrayReadU64 ix 73 = minMm)
    (params : MarketParamsOk initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm)
    (bounds : AgaveTxBounds c (cmMetas dexKey mktKey mintKey oracleKey) [] ix)
    (ns : UInt64) (hns : c.slot.toNat + maxStaleness.toNat < ns.toNat) :
    let t1 := (Core.entrypoint ACC_MEM_LO
      (serializeTx c (cmMetas dexKey mktKey mintKey oracleKey) [] ix pid)).2
    let c1 := commitTx c (cmMetas dexKey mktKey mintKey oracleKey) [] t1
    let c2 : Chain := { c1 with slot := ns }
    (Core.entrypoint ACC_MEM_LO
      (serializeTx c (cmMetas dexKey mktKey mintKey oracleKey) [] ix pid)).1 = 0 ∧
    (∃ m', c2.accts mktKey = some m' ∧ m'.owner = pid ∧ m'.data.size = Market.size.toNat ∧
      (Market.readBytes m'.data).magic = MAGIC_MARKET ∧
      (Market.readBytes m'.data).status = STATUS_ACTIVE ∧
      (Market.readBytes m'.data).dex = dexKey ∧
      (Market.readBytes m'.data).lastOracleSlot.toNat + (Market.readBytes m'.data).maxStaleness.toNat
        < c2.slot.toNat) ∧
    ∃ t2, Core.entrypoint ACC_MEM_LO (serializeTx c2 (windDownMetas mktKey) [] windDownIx pid) =
        (0, t2) ∧
      ∃ a', (commitTx c2 (windDownMetas mktKey) [] t2).accts mktKey = some a' ∧
        a'.owner = pid ∧ a'.data.size = Market.size.toNat ∧
        (Market.readBytes a'.data).status = STATUS_WINDDOWN ∧
        (Market.readBytes a'.data).dex = dexKey := by
  obtain ⟨t, hdisp, ⟨d', m', hd', hm', _, _, mown, msz, _, mRead⟩, _⟩ :=
    op2_initMarket_constructive c pid dexKey mktKey mintKey oracleKey d m distinct hd hm downer
      mowner dsize msize dmagic fresh quote room ix isz isz' op initPrice imBps mmBps liqFeeBps
      maxMoveBps maxOi maxStaleness minMm r1 r9 r17 r25 r33 r41 r49 r65 r73 params bounds
  intro t1 c1 c2
  have hent := TypedChainComposition.entrypoint_of_dispatch_ok hdisp
  have ht1 : t1 = t := by simp only [t1, hent]
  have hc2 : c2.accts mktKey = some m' := by
    change (commitTx c _ [] t1).accts mktKey = some m'
    rw [ht1]; exact hm'
  have hmag : (Market.readBytes m'.data).magic = MAGIC_MARKET := by rw [mRead]
  have hact : (Market.readBytes m'.data).status = STATUS_ACTIVE := by rw [mRead]
  have hdex : (Market.readBytes m'.data).dex = dexKey := by rw [mRead]
  have hlast : (Market.readBytes m'.data).lastOracleSlot.toNat +
      (Market.readBytes m'.data).maxStaleness.toNat < c2.slot.toNat := by
    rw [mRead]
    exact hns
  have hbd : AgaveTxBounds c2 (windDownMetas mktKey) [] windDownIx :=
    bounds_one c2 mktKey true windDownIx Market.size.toNat
      (by change (match c2.accts mktKey with | some a => a | none => _).data.size = _
          rw [hc2]; exact msz.trans (by rfl) |>.trans (by rfl))
      (by decide)
  obtain ⟨t2, hdisp2, _, ⟨a', ha', hao, has, hread⟩, _⟩ :=
    op14_windDown_certified c2 pid mktKey m' hc2 mown msz hmag hact hlast hbd
  refine ⟨by rw [hent], ⟨m', hc2, mown, msz, hmag, hact, hdex, hlast⟩, t2,
    TypedChainComposition.entrypoint_of_dispatch_ok hdisp2, a', ha', hao,
    has, ?_, ?_⟩
  · rw [hread]
  · rw [hread]; exact hdex

end Op2

end Percolator.Verify.TypedWindDownTrace
