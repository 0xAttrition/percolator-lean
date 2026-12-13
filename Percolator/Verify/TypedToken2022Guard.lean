/-
  Percolator.Verify.TypedToken2022Guard
  Canonical Solana runtime isolation guard for Token-2022 (`splToken2022ProgId`).
-/
import LeanSVM.Verify
import LeanSVM.Verify.Token2022Cpi
import LeanSVM.Verify.ConstructiveCpiFwd

namespace Percolator.Verify.TypedToken2022Guard

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.MathSpecs

/-- The invocation-level frame supplied by the mixed-token policy.
    Its write footprint uses the original data length, with no reallocation allowance. -/
structure Token2022InvocationFrame (mem mem' : UInt64 → UInt8) (inv : CpiInvocation) : Prop where
  metadata : Token2022Cpi.MetadataPreserved mem mem' inv
  dataOnly : ∀ x, (∀ i ∈ inv.infos, cpiMetaAllowsWrite mem inv i = true →
    memEq32 mem i.ownerPtr inv.progKeyPtr = true → ¬ inSpanNat i.dataPtr i.dataLen.toNat x) →
    mem' x = mem x

/-- Successful Token-2022 invocations preserve metadata and write only original account data. -/
def Token2022NoOwnerEscalation (_progId : Pubkey) (h : VerifyCpiHandler) : Prop :=
  ∀ mem mem' inv, isToken2022Inv mem inv →
    h mem inv = (0, mem') →
    Token2022InvocationFrame mem mem' inv

theorem defaultCpiHandler_token2022NoOwnerEscalation (progId : Pubkey) :
    Token2022NoOwnerEscalation progId defaultCpiHandler := by
  intro mem mem' inv ⟨h0, h1, h2, h3⟩ hOk
  unfold defaultCpiHandler at hOk
  simp only [h0, h1, h2, h3] at hOk
  cases hOk

/-- Derive the frame from successful policy-compliant execution, including synthetic aliases.
    Unlike the legacy global guard, this does not assume descriptor length words are consistent. -/
theorem noOwnerEscalation_of_token2022Policy
    {p : Pubkey} {h : VerifyCpiHandler} (hp : CpiPolicyAgaveToken2022 p h)
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (h22 : isToken2022Inv mem inv) (run : h mem inv = (0, mem')) :
    Token2022InvocationFrame mem mem' inv := by
  have canonical := cpiPolicyAgaveToken2022_agree hp mem mem' inv h22 run
  have hb := (isToken2022InvB_iff mem inv).mpr h22
  simp only [token2022CpiHandler, hb, ↓reduceIte] at canonical
  obtain ⟨ps, finished⟩ := Token2022Cpi.exec_finish canonical
  unfold Token2022Cpi.finish at finished
  split at finished
  next safe =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj finished
    refine ⟨Token2022Cpi.patches_metadata safe, ?_⟩
    intro x outside
    apply Token2022Cpi.applyPatches_frame
    intro patch member inside
    have hs := List.all_eq_true.mp safe patch member
    simp only [Token2022Cpi.safePatch, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hs
    obtain ⟨i, hi, ⟨hw, ho⟩, bounds⟩ := hs.1.2
    apply outside i hi hw ho
    unfold inSpanNat at inside ⊢
    omega
  next => cases finished

/-- Every mixed-token policy supplies the invocation frame. -/
theorem token2022NoOwnerEscalation_of_policy
    {p : Pubkey} {h : VerifyCpiHandler} (hp : CpiPolicyAgaveToken2022 p h) :
    Token2022NoOwnerEscalation p h := by
  intro mem mem' inv h22 run
  exact noOwnerEscalation_of_token2022Policy hp h22 run

/-- Owner preservation becomes non-escalation at any bounded, well-formed account owner slot. -/
theorem Token2022InvocationFrame.owner_ne
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (frame : Token2022InvocationFrame mem mem' inv)
    {i : CpiAccountInfo} (hi : i ∈ inv.infos) (bound : i.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    {p : Pubkey} (old : readPubkey { mem := mem } i.ownerPtr ≠ p) :
    readPubkey { mem := mem' } i.ownerPtr ≠ p := by
  rw [readPubkey_eq_of_memEqRange (s2 := { mem := mem }) bound (frame.metadata i hi).1]
  exact old

/-- Runtime guard facts for a proposed Token-2022 syscall writeback.
    These are checks on inputs and the callee's snapshot, with no execution assumption. -/
structure Token2022SyscallGuards (s : SvmState) (inv : CpiInvocation)
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (propMem : UInt64 → UInt8) : Prop where
  ix : ixPtr ≠ 0
  infos : infosLen = 0 ∨ infosPtr ≠ 0
  len : infosLen ≤ 255
  decode : inv = decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
  privileges : cpiPrivilegesValid s.mem inv = true
  pinned : cpiAccountInfosValid inv = true
  baseline : s.cpiBaselineMem.isSome = true →
    cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId s.cpiBaselineSlots = true
  writeback : cpiModeOf s inv = .committed → cpiCommittedWritebackOk s.mem propMem inv = true
  lengths : cpiDataLensValid s.mem propMem inv inv.infos = true
  noWrap : s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease s.mem propMem inv inv.infos
  budget : s.txDataAllocated + cpiTotalDataIncrease s.mem propMem inv inv.infos ≤ MAX_TX_DATA_ALLOC

/-- Construct the real Agave syscall once the deterministic callee has produced its snapshot. -/
theorem Token2022SyscallGuards.succeeds
    {s : SvmState} {inv : CpiInvocation} {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {propMem : UInt64 → UInt8}
    (guards : Token2022SyscallGuards s inv ixPtr infosPtr infosLen seedsPtr seedsLen propMem)
    (call : s.cpiHandler s.mem inv = (0, propMem)) :
    ∃ t, sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t := by
  exact ⟨_, ConstructiveCpiFwd.sysInvokeSignedC_succeeds ixPtr infosPtr infosLen seedsPtr seedsLen
    s inv propMem guards.ix guards.infos guards.len guards.decode guards.privileges guards.pinned
    guards.baseline call guards.writeback guards.lengths guards.noWrap guards.budget⟩

/-- Constructive initialization of the Token-2022 callee followed by actual syscall writeback. -/
theorem initializeAccount3_token2022_syscall_exists
    {s : SvmState} {inv : CpiInvocation} {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    (handler : s.cpiHandler = token2022CpiHandler) (pre : Init22Pre s.mem inv)
    (runtime : ∀ propMem, Init22Post s.mem inv propMem →
      Token2022SyscallGuards s inv ixPtr infosPtr infosLen seedsPtr seedsLen propMem) :
    ∃ t, sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t := by
  obtain ⟨propMem, call, post⟩ := token2022_initializeAccount3_succeeds pre
  exact (runtime propMem post).succeeds (handler.symm ▸ call)

/-- The same constructive route covers unsigned and PDA-signed transfers through decoded seeds. -/
theorem transferChecked_token2022_syscall_exists
    {s : SvmState} {inv : CpiInvocation} {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    (handler : s.cpiHandler = token2022CpiHandler) (pre : Transfer22Pre s.mem inv)
    (runtime : ∀ propMem, Transfer22Post s.mem inv propMem →
      Token2022SyscallGuards s inv ixPtr infosPtr infosLen seedsPtr seedsLen propMem) :
    ∃ t, sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t := by
  obtain ⟨propMem, call, post⟩ := token2022_transferChecked_succeeds pre
  exact (runtime propMem post).succeeds (handler.symm ▸ call)

/-- Token-2022 `InitializeAccount3` CPI frame: under `CpiPolicyAgave` + `Token2022NoOwnerEscalation`,
    `dataLen` never grows past 165 and all writes stay within `ownerPtr .. ownerPtr + 213`. -/
theorem tokenInitializeAccount3_tok22_frame
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    (hNe22 : progId ≠ splToken2022ProgId) (h22 : Token2022NoOwnerEscalation progId hCpi)
    {tokProg acc mint : AccountView} {ownerKeyPtr : Ptr} {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 224 ≤ s0.stackSp.toNat)
    (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splToken2022ProgId)
    (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hAccNW : acc.toNat + 253 < 2 ^ 64)
    (hAccLen : s0.readU64 (acc + ABI.accDataLenOffset) = 165)
    (_hAccOwn : accOwner s0 acc = splToken2022ProgId)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hAccNeMint : accKey s0 acc ≠ accKey s0 mint)
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint ownerKeyPtr s0 = .ok () s1) :
    s1.readU64 (acc + ABI.accDataLenOffset) ≤ 165 ∧
      MemStackOr s0 s1 (fun x => inSpan (AccountView.ownerPtr acc) 213 x) ∧
      s1.stackSp = s0.stackSp - 224 ∧ s1.cpiHandler = s0.cpiHandler ∧ s1.slot = s0.slot := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h213 : (213 : UInt64).toNat = 213 := rfl
  have h1Off : ABI.accIsSignerOffset.toNat = 1 := rfl
  have h2Off : ABI.accIsWritableOffset.toNat = 2 := rfl
  have h40Off : ABI.accOwnerOffset.toNat = 40 := rfl
  have h72Off : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold CPI.tokenInitializeAccount3 at hOk
  obtain ⟨b, sA, hAlloc, rest⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, sD0, hD0, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, sD1, hD1, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨hSpA, hbHi, hsA⟩ := stackAlloc_ok (n := 224) (by decide) (by omega) hAlloc
  obtain ⟨h40, h72, h184⟩ : _ ∧ _ ∧ _ :=
    ⟨ptr_add (b := b) 40 40 (by omega), ptr_add (b := b) 72 72 (by omega), ptr_add (b := b) 184 184 (by omega)⟩
  have h185 : (b + 184 + 1).toNat = b.toNat + 185 := by rw [ptr_add 1 1 (by omega), h184]
  have hsD0 := storeU8_ok_elim hD0
  rw [u64_add_0] at hsD0
  have hsD1 := (pubkeyCopy_ok_iff (b + 184 + 1) _ sD0 sD1 (Or.inl (by omega)) (by omega) (by omega)).mp hD1
  obtain ⟨sPre, pm, hPreSp, hPreH, -, -, hPreSl, -, preOut, hProg, _, hMetasP, _, _, _, _, hMetasD,
      hInfos, _, hCall, hSpPost, hHandPost, -, hSlotPost, postMem⟩ :=
    cpi_setup_and_invoke2_require_spec b (b + 40) (b + 72) tokProg.keyPtr (b + 184) 33 0 0 acc mint 1
      0 0 0 (fun r => r) sD1 s1 (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) ⟨hAccLo, by omega⟩ ⟨hMintLo, by omega⟩ (by simpa only [bind_assoc] using rest)
  let inv := decodeCpiInvocation sPre.mem b (b + 72) 2 0 0 sD1.callerProgramId sD1.txDataAllocated
    sD1.callerSlotPrivileges
  have outD0 {x} (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sPre.mem x = sD0.mem x := by
    have out (p : UInt64) (n : Nat) (hp : b.toNat ≤ p.toNat ∧ p.toNat + n ≤ b.toNat + 184)
        (h : inSpanNat p n x) : False := by
      unfold inSpanNat at h
      omega
    rw [preOut x (out b 40 ⟨by omega, by omega⟩) (out (b + 40) 32 ⟨by omega, by omega⟩)
        (out (b + 72) 112 ⟨by omega, by omega⟩),
      hsD1, mem_writePubkey_outside_span _ _ x _ (by omega) fun hin => by
        unfold inSpan at hin
        omega]
  have hdrEq : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sPre.mem x = s0.mem x := fun x hx => by
    rw [outD0 hx, hsD0, mem_writeU8_ne _ _ x _ (fun he => absurd (congrArg UInt64.toNat he) (by omega)), hsA]
  have hsD1Eq : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sD1.mem x = s0.mem x := fun x hx => by
    rw [hsD1, mem_writePubkey_outside_span _ _ x _ (by omega) fun hin => by
      unfold inSpan at hin
      omega, hsD0, mem_writeU8_ne _ _ x _ (fun he => absurd (congrArg UInt64.toNat he) (by omega)), hsA]
  have hInfoEq (iPtr : Ptr) (a : AccountView) (haL : ACC_MEM_LO.toNat ≤ a.toNat) (haNW : a.toNat + 88 ≤ 2 ^ 64) :
      expectedCpiInfo sD1 iPtr a = expectedCpiInfo s0 iPtr a := by
    have h80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := u64_add_toNat_noWrap (by omega)
    have h1 : (a + ABI.accIsSignerOffset).toNat = a.toNat + 1 := u64_add_toNat_noWrap (by omega)
    have h2 : (a + ABI.accIsWritableOffset).toNat = a.toNat + 2 := u64_add_toNat_noWrap (by omega)
    have hDL : sD1.readU64 (a + ABI.accDataLenOffset) = s0.readU64 (a + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => hsD1Eq x (by
        unfold inSpan at hx
        omega)
    have hSg : sD1.mem (a + ABI.accIsSignerOffset) = s0.mem (a + ABI.accIsSignerOffset) :=
      hsD1Eq _ (by omega)
    have hWr : sD1.mem (a + ABI.accIsWritableOffset) = s0.mem (a + ABI.accIsWritableOffset) :=
      hsD1Eq _ (by omega)
    simp only [expectedCpiInfo, hDL, hSg, hWr]
  rw [hInfoEq (b + 72) acc (by omega) (by omega), hInfoEq (b + 72 + 56) mint (by omega) (by omega)] at hInfos
  let info0 := expectedCpiInfo s0 (b + 72) acc
  let info1 := expectedCpiInfo s0 (b + 72 + 56) mint
  have hTokKeyPre : readPubkey sPre inv.progKeyPtr = splToken2022ProgId := by
    rw [hProg]
    have hK := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      hdrEq x (by
        unfold inSpan at hx
        omega)).trans hTokId
  have hNotSpl : ¬ isSplTokenV1Inv sPre.mem inv := fun h =>
    (by decide : splToken2022ProgId ≠ splTokenProgId)
      (hTokKeyPre.symm.trans ((isSplTokenV1Inv_iff_readPubkey sPre inv).mp h))
  have hNotSys : ¬ isSystemProgInv sPre.mem inv := fun h =>
    (by decide : splToken2022ProgId ≠ systemProgId)
      (hTokKeyPre.symm.trans ((isSystemProgInv_iff_readPubkey sPre inv).mp h))
  have hNotSelf : ¬ isProgInv progId sPre.mem inv := fun h =>
    hNe22 (((isProgInv_iff_readPubkey progId sPre inv).mp h).symm.trans hTokKeyPre)
  have hsD1H : sD1.cpiHandler = hCpi := by
    rw [hsD1, hsD0, hsA]
    exact hHand
  have hHandCall : hCpi sPre.mem inv = (0, pm) := hsD1H ▸ hCall
  obtain ⟨hPolFr, _, _⟩ := hPol.2 sPre.mem pm inv hNotSpl hNotSys hNotSelf hHandCall
  have hW4 : memReadU64 sPre.mem inv.progKeyPtr = CPI.TOKEN_2022_W0 ∧
      memReadU64 sPre.mem (inv.progKeyPtr + 8) = CPI.TOKEN_2022_W1 ∧
      memReadU64 sPre.mem (inv.progKeyPtr + 16) = CPI.TOKEN_2022_W2 ∧
      memReadU64 sPre.mem (inv.progKeyPtr + 24) = CPI.TOKEN_2022_W3 := by
    have hk := hTokKeyPre
    unfold readPubkey splToken2022ProgId at hk
    simp only [Pubkey.mk.injEq] at hk
    exact hk
  have frame := h22 sPre.mem pm inv hW4 hHandCall
  have hMeta := (frame.metadata info0 (hInfos ▸ List.mem_cons_self ..)).2.2
  have hInfo0Len : info0.dataLen = 165 := hAccLen
  have hInfo0Lam : info0.lamportsPtr + 8 = acc + ABI.accDataLenOffset := by
    change acc + ABI.accLamportsOffset + 8 = acc + ABI.accDataLenOffset
    rw [u64_add_assoc]
    rfl
  have hMintNotWrt : cpiMetaAllowsWrite sPre.mem inv info1 = false := by
    have hKNe : memEq32 sPre.mem info1.keyPtr (AccountView.keyPtr acc) = false := by
      cases hq : memEq32 sPre.mem info1.keyPtr (AccountView.keyPtr acc)
      · rfl
      · exfalso
        have hEq := (memEq32_iff_readPubkey sPre _ _).mp hq
        have hKA := keyPtr_toNat_of_lt (a := acc) (by omega)
        have hKM := keyPtr_toNat_of_lt (a := mint) (by omega)
        have r1 : readPubkey sPre (AccountView.keyPtr acc) = accKey s0 acc :=
          readPubkey_eq_of_memEqRange (by omega) fun x hx => hdrEq x (by
            unfold inSpan at hx
            omega)
        have r2 : readPubkey sPre (AccountView.keyPtr mint) = accKey s0 mint :=
          readPubkey_eq_of_memEqRange (by omega) fun x hx => hdrEq x (by
            unfold inSpan at hx
            omega)
        exact hAccNeMint (r1.symm.trans (hEq.symm.trans r2))
    have hKSame : memEq32 sPre.mem info1.keyPtr (AccountView.keyPtr mint) = true :=
      (memEq32_iff_readPubkey sPre _ _).mpr rfl
    unfold cpiMetaAllowsWrite
    rw [show inv.metasLen.toNat = 2 from congrArg UInt64.toNat hMetasP, hMetasD]
    simp only [List.any_cons, List.any_nil, hKNe, hKSame, expectedCpiMeta]
    split
    · rfl
    · rfl
  have u64Eq (a b : UInt64) (h : a.toNat = b.toNat) : a = b := by
    cases a
    cases b
    exact congrArg UInt64.ofBitVec (BitVec.eq_of_toNat_eq h)
  have h165N : (165 : UInt64).toNat = 165 := rfl
  have hNoMint : ∀ w ∈ inv.infos, cpiMetaAllowsWrite sPre.mem inv w = true → w = info0 := by
    intro w hw hW
    rw [hInfos] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rfl
    · rw [hMintNotWrt] at hW
      cases hW
  have hDP := dataPtr_toNat_of_lt (a := acc) (by omega)
  have hOP := ownerPtr_toNat_of_lt (a := acc) (by omega)
  have hLP : (acc + ABI.accLamportsOffset).toNat = acc.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hDL : (acc + ABI.accDataLenOffset).toNat = acc.toNat + 80 := u64_add_toNat_noWrap (by omega)
  have hMem : MemStackOr s0 s1 (fun x => inSpan (AccountView.ownerPtr acc) 213 x) := by
    intro x hNot
    have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hLt => hNot (Or.inl hLt)
    have hOutSpan : ¬ inSpan (AccountView.ownerPtr acc) 213 x := fun hs => hNot (Or.inr hs)
    have hPreX : sPre.mem x = s0.mem x := hdrEq x hxLo
    rw [postMem x]
    split
    · refine Eq.trans ?_ hPreX
      apply frame.dataOnly x
      intro w hw hW _ hin
      obtain rfl := hNoMint w hw hW
      apply hOutSpan
      rw [hInfo0Len] at hin
      unfold inSpanNat at hin
      unfold inSpan
      have hI0D : info0.dataPtr = AccountView.dataPtr acc := rfl
      rw [hI0D, hDP, h165N] at hin
      omega
    · exact hPreX
  have hLenPost : s1.readU64 (acc + ABI.accDataLenOffset) ≤ 165 := by
    have hSame : s1.readU64 (acc + ABI.accDataLenOffset) = s0.readU64 (acc + ABI.accDataLenOffset) := by
      apply readU64_eq_of_memEqRange (by omega)
      intro x hx
      rw [postMem x]
      split
      · exact (hMeta x (hInfo0Lam.symm ▸ hx)).trans (hdrEq x (by
          unfold inSpan at hx
          omega))
      · exact hdrEq x (by
          unfold inSpan at hx
          omega)
    rw [hSame, hAccLen]
    exact Nat.le_refl _
  have hsD1Sp : sD1.stackSp = s0.stackSp - 224 := by
    rw [hsD1, hsD0, hsA]
    exact hSpA
  have hsD1Sl : sD1.slot = s0.slot := by
    rw [hsD1, hsD0, hsA]
    rfl
  exact ⟨hLenPost, hMem, hSpPost.trans hsD1Sp, hHandPost.trans hsD1H |>.trans hHand.symm, hSlotPost.trans hsD1Sl⟩

/-- `defaultCpiHandler` only accepts `splTokenProgId` or `systemProgId`, so `InitializeAccount3` under
    `defaultCpiHandler` cannot succeed when `tokProg = splToken2022ProgId`. -/
theorem defaultCpiHandler_tokenInitializeAccount3_not_2022
    {tokProg acc mint : AccountView} {ownerKeyPtr : Ptr} {s0 s1 : SvmState}
    (hHand : s0.cpiHandler = defaultCpiHandler)
    (hSpLo : 224 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hAccNW : acc.toNat + 88 ≤ 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 ≤ 2 ^ 64)
    (hOwnLo : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat) (hOwnNW : ownerKeyPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint ownerKeyPtr s0 = .ok () s1) :
    accKey s0 tokProg ≠ splToken2022ProgId := by
  intro hTokId
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h1Off : ABI.accIsSignerOffset.toNat = 1 := rfl
  have h2Off : ABI.accIsWritableOffset.toNat = 2 := rfl
  unfold CPI.tokenInitializeAccount3 at hOk
  obtain ⟨b, sA, hAlloc, rest⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, sD0, hD0, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, sD1, hD1, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, hbHi, hsA⟩ := stackAlloc_ok (n := 224) (by decide) (by omega) hAlloc
  obtain ⟨h40, h72, h184⟩ : _ ∧ _ ∧ _ :=
    ⟨ptr_add (b := b) 40 40 (by omega), ptr_add (b := b) 72 72 (by omega), ptr_add (b := b) 184 184 (by omega)⟩
  have h185 : (b + 184 + 1).toNat = b.toNat + 185 := by rw [ptr_add 1 1 (by omega), h184]
  have hsD0 := storeU8_ok_elim hD0
  rw [u64_add_0] at hsD0
  have hsD1 := (pubkeyCopy_ok_iff (b + 184 + 1) _ sD0 sD1 (Or.inl (by omega)) (by omega) (by omega)).mp hD1
  obtain ⟨sPre, pm, -, -, -, -, -, -, preOut, hProg, -, -, -, -, -, -, _, _, _, hCall, -⟩ :=
    cpi_setup_and_invoke2_require_spec b (b + 40) (b + 72) tokProg.keyPtr (b + 184) 33 0 0 acc mint 1
      0 0 0 (fun r => r) sD1 s1 (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) ⟨hAccLo, hAccNW⟩ ⟨hMintLo, hMintNW⟩ (by simpa only [bind_assoc] using rest)
  let inv := decodeCpiInvocation sPre.mem b (b + 72) 2 0 0 sD1.callerProgramId sD1.txDataAllocated
    sD1.callerSlotPrivileges
  have hdrEq : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sPre.mem x = s0.mem x := fun x hx => by
    have out (p : UInt64) (n : Nat) (hp : b.toNat ≤ p.toNat ∧ p.toNat + n ≤ b.toNat + 184)
        (h : inSpanNat p n x) : False := by
      unfold inSpanNat at h
      omega
    rw [preOut x (out b 40 ⟨by omega, by omega⟩) (out (b + 40) 32 ⟨by omega, by omega⟩)
        (out (b + 72) 112 ⟨by omega, by omega⟩),
      hsD1, mem_writePubkey_outside_span _ _ x _ (by omega) fun hin => by
        unfold inSpan at hin
        omega,
      hsD0, mem_writeU8_ne _ _ x _ (fun he => absurd (congrArg UInt64.toNat he) (by omega)), hsA]
  have hTokKeyPre : readPubkey sPre inv.progKeyPtr = splToken2022ProgId := by
    rw [hProg]
    have hK := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      hdrEq x (by
        unfold inSpan at hx
        omega)).trans hTokId
  have hsD1H : sD1.cpiHandler = defaultCpiHandler := by
    rw [hsD1, hsD0, hsA]
    exact hHand
  rw [hsD1H] at hCall
  change defaultCpiHandler sPre.mem inv = (0, pm) at hCall
  have hW4 : memReadU64 sPre.mem inv.progKeyPtr = CPI.TOKEN_2022_W0 ∧
      memReadU64 sPre.mem (inv.progKeyPtr + 8) = CPI.TOKEN_2022_W1 ∧
      memReadU64 sPre.mem (inv.progKeyPtr + 16) = CPI.TOKEN_2022_W2 ∧
      memReadU64 sPre.mem (inv.progKeyPtr + 24) = CPI.TOKEN_2022_W3 := by
    have hk := hTokKeyPre
    unfold readPubkey splToken2022ProgId at hk
    simp only [Pubkey.mk.injEq] at hk
    exact hk
  unfold defaultCpiHandler at hCall
  simp only [hW4.1, hW4.2.1, hW4.2.2.1, hW4.2.2.2] at hCall
  cases hCall

/-- Unified `tokenInitializeAccount3` step for `initVaultCpis` covering SPL Token v1,
    `defaultCpiHandler`, and `splToken2022ProgId` under `Token2022NoOwnerEscalation`. -/
theorem tokenInitializeAccount3_initVault_step
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey}
    (b : TxSlotBundle c metas signers ix p 6) (nd : ∀ i, b.nonDup i = true)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave p hCpi)
    (hGuard : hCpi = defaultCpiHandler ∨ (p ≠ splToken2022ProgId ∧ Token2022NoOwnerEscalation p hCpi))
    {s2 s3 s4 : SvmState} (hHand : s3.cpiHandler = hCpi)
    (hSpLo : 224 ≤ s3.stackSp.toNat) (hSpHi : s3.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokKey : b.key 4 = splTokenProgId ∨ b.key 4 = splToken2022ProgId)
    (hW3 : MemStackOr b.sPre s3 (fun x => inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan (AccountView.ownerPtr (b.slotPtr 3)) 213 x))
    (keyAt3 : ∀ i : Fin 6, i.val ∉ [1, 3] → accKey s3 (b.slotPtr i.val) = b.key i)
    (hKeyAt2 : ∀ i : Fin 6, i.val ∉ [1, 3] → accKey s2 (b.slotPtr i.val) = b.key i)
    (s2Len : s2.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165)
    (s3Own : accOwner s3 (b.slotPtr 3) = readPubkey s2 (AccountView.keyPtr (b.slotPtr 4)))
    (assignFr : MemStackOr s2 s3 (fun x => inSpanNat (AccountView.ownerPtr (b.slotPtr 3)) 32 x))
    (hInit : CPI.tokenInitializeAccount3 (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 2)
      (AccountView.keyPtr (b.slotPtr 3)) s3 = .ok () s4) :
    s4.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) ≤ 165 ∧
      MemStackOr b.sPre s4 (fun x => inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
        inSpan (AccountView.ownerPtr (b.slotPtr 3)) 213 x) := by
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have fits (i : Fin 6) := FrameAuto.slot_subspan (nd i)
    (off := ABI.accLamportsOffset) (w := 8) (by simp [FrameAuto.slotSize, ABI.accLamportsOffset, pad])
  have i2 := b.slot_info (nd ⟨2, by decide⟩)
  have i3 := b.slot_info (nd ⟨3, by decide⟩)
  have i4 := b.slot_info (nd ⟨4, by decide⟩)
  dsimp only at i2 i3 i4
  have k3 := keyPtr_toNat_of_lt (a := b.slotPtr 3) (by omega)
  have own3 := ownerPtr_toNat_of_lt (a := b.slotPtr 3) (by omega)
  have d3 := dataPtr_toNat_of_lt (a := b.slotPtr 3) (by omega)
  have key4 := keyAt3 ⟨4, by decide⟩ (by decide)
  have key2 := keyAt3 ⟨2, by decide⟩ (by decide)
  have key4_2 := hKeyAt2 ⟨4, by decide⟩ (by decide)
  dsimp only at key4 key2 key4_2
  rcases hTokKey with tk1 | tk22
  · obtain ⟨_, _, _, _, _, len, _, _, _, _, _, _, _, initFr⟩ := tokenInitializeAccount3_memStackOr hPol hHand
      hSpLo hSpHi i4.1 (by omega) (key4.trans tk1) i3.1 (by omega)
      i2.1 (by omega) (by omega) (by omega) hInit
    exact ⟨len ▸ Nat.le_refl _, hW3.trans_same (initFr.weaken fun _ hx => Or.inr (by
      simp only [inSpanNat, inSpan, d3, own3, UInt64.reduceToNat] at hx ⊢
      omega))⟩
  · rcases hGuard with rfl | ⟨hNe22, h22⟩
    · exact absurd (key4.trans tk22)
        (defaultCpiHandler_tokenInitializeAccount3_not_2022 hHand hSpLo hSpHi i4.1 (by omega)
          i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit)
    · have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
      have h80 : (b.slotPtr 3 + ABI.accDataLenOffset).toNat = (b.slotPtr 3).toNat + 80 :=
        u64_add_toNat_noWrap (by omega)
      have s3Len : s3.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165 :=
        (assignFr.readU64_disjoint (FrameAuto.slot_spanValid (FrameAuto.slot_subspan (nd ⟨3, by decide⟩)
          (off := ABI.accDataLenOffset) (w := 8) (by simp [FrameAuto.slotSize, ABI.accDataLenOffset, pad]))
          (nd ⟨3, by decide⟩))
          fun _ hx hin => by
            simp only [inSpan, inSpanNat, h80, own3, UInt64.reduceToNat] at hx hin
            omega).symm ▸ s2Len
      have d31 := FrameAuto.slots_disjoint (FrameAuto.slot_subspan (nd 3) (off := ABI.accKeyOffset) (w := 32)
        (by simp [FrameAuto.slotSize, ABI.accKeyOffset, pad])) (fits 1) (by decide) (nd 3) (nd 1)
      have vKey3 : accKey s3 (b.slotPtr 3) = b.key 3 :=
        (hW3.readPubkey_disjoint (b.keyPtr_spanValid (i := 3) (nd 3)) fun x hK h => h.elim
          (not_inSpan_of_spansDisjoint (spansDisjoint_symm d31) hK) fun hv => by
            change inSpan (AccountView.keyPtr (b.slotPtr 3)) 32 x at hK
            simp only [inSpan, k3, own3, UInt64.reduceToNat] at hK hv
            omega).trans (b.lift_read_keyPtr (nd 3))
      have hNe32 : accKey s3 (b.slotPtr 3) ≠ accKey s3 (b.slotPtr 2) := fun eq =>
        b.key_ne (by decide) (nd 3) (nd 2) (vKey3.symm.trans (eq.trans key2))
      obtain ⟨lenLe, initFr, _⟩ := tokenInitializeAccount3_tok22_frame hPol hNe22 h22 hHand hSpLo hSpHi
        i4.1 (by omega) (key4.trans tk22) i3.1 (by omega) s3Len
        (s3Own.trans (key4_2.trans tk22)) i2.1 (by omega) hNe32 (by omega)
        (by omega) hInit
      exact ⟨lenLe, hW3.trans_same (initFr.weaken fun _ hx => Or.inr hx)⟩

end Percolator.Verify.TypedToken2022Guard

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedToken2022Guard."
