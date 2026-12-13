import Percolator.Core.Dispatch
import Percolator.Verify.TypedInsuranceSpecs
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.CalleeLink
namespace Percolator.Verify.TypedInsCpiNonVacuity
open LeanSVM LeanSVM.Verify LeanSVM.ABI Percolator Percolator.Core AccountView
open Percolator.Verify.TypedInsuranceSpecs ConstructiveAuto TxForward SymExec MathSpecs FrameAuto
def DepositPost (mem prop : UInt64 → UInt8) (inv : CpiInvocation) (mi : CpiAccountInfo) : Prop :=
  let amt := memReadU64 mem (inv.dataPtr + 1)
  let ins := memReadU64 mem (mi.dataPtr + MktOff.insurance)
  ins.toNat + amt.toNat < 2 ^ 64 ∧ memReadU64 prop (mi.dataPtr + MktOff.insurance) = ins + amt ∧
  memReadU64 prop (mi.dataPtr + MktOff.insFronted) = memReadU64 mem (mi.dataPtr + MktOff.insFronted) ∧
  prop (mi.dataPtr + MktOff.status) = mem (mi.dataPtr + MktOff.status)
def WithdrawPost (off : UInt64) (mem prop : UInt64 → UInt8) (inv : CpiInvocation) (mi : CpiAccountInfo) : Prop :=
  let amt := memReadU64 mem (inv.dataPtr + 1)
  let cash := memReadU64 mem (mi.dataPtr + off)
  amt.toNat ≤ cash.toNat ∧ memReadU64 prop (mi.dataPtr + off) = cash - amt ∧
  memReadU64 prop (mi.dataPtr + MktOff.insFronted) = memReadU64 mem (mi.dataPtr + MktOff.insFronted) ∧
  prop (mi.dataPtr + MktOff.status) = mem (mi.dataPtr + MktOff.status)
def CoreInsDepositAt (percProgId : Pubkey) (hCpi : VerifyCpiHandler) (mem : UInt64 → UInt8)
    (inv : CpiInvocation) : Prop :=
  ∀ (prop : UInt64 → UInt8) (mi : CpiAccountInfo), hCpi mem inv = (0, prop) → isProgInv percProgId mem inv →
    inv.dataLen = 9 → mem inv.dataPtr = IxOp.depositInsurance → cpiMetaInfo mem inv 1 = some mi →
    MktOff.size.toNat ≤ mi.dataLen.toNat → DepositPost mem prop inv mi
def CoreWithdrawAt (percProgId : Pubkey) (hCpi : VerifyCpiHandler) (op : UInt8) (off : UInt64)
    (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  ∀ (prop : UInt64 → UInt8) (mi : CpiAccountInfo), hCpi mem inv = (0, prop) → isProgInv percProgId mem inv →
    inv.dataLen = 9 → mem inv.dataPtr = op → cpiMetaInfo mem inv 1 = some mi →
    MktOff.size.toNat ≤ mi.dataLen.toNat → WithdrawPost off mem prop inv mi
theorem coreInsDepositCpiContract_iff_at (percProgId : Pubkey) (hCpi : VerifyCpiHandler) :
    CoreInsDepositCpiContract percProgId hCpi ↔ ∀ mem inv, CoreInsDepositAt percProgId hCpi mem inv :=
  ⟨fun h m i p a => h m p i a, fun h m p i a => h m i p a⟩
theorem coreWithdrawCpiContract_iff_at (percProgId : Pubkey) (hCpi : VerifyCpiHandler) (op : UInt8) (off : UInt64) :
    CoreWithdrawCpiContract percProgId hCpi op off ↔ ∀ mem inv, CoreWithdrawAt percProgId hCpi op off mem inv :=
  ⟨fun h m i p a => h m p i a, fun h m p i a => h m i p a⟩
structure InfoPadding (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation) : Prop where
  (progKey : inv₂.progKeyPtr = inv₁.progKeyPtr) (metasPtr : inv₂.metasPtr = inv₁.metasPtr)
  (metasLen : inv₂.metasLen = inv₁.metasLen) (dataPtr : inv₂.dataPtr = inv₁.dataPtr)
  (dataLen : inv₂.dataLen = inv₁.dataLen) (seedsPtr : inv₂.seedsPtr = inv₁.seedsPtr)
  (seedsLen : inv₂.seedsLen = inv₁.seedsLen) (caller : inv₂.callerProgramId = inv₁.callerProgramId)
  (callerPriv : inv₂.callerSlotPrivileges = inv₁.callerSlotPrivileges)
  (txAlloc : inv₂.txDataAllocated = inv₁.txDataAllocated) (nodup₁ : (inv₁.infos.map (cpiInfoKey mem)).Nodup)
  (nodup₂ : (inv₂.infos.map (cpiInfoKey mem)).Nodup) (sub : ∀ info ∈ inv₁.infos, info ∈ inv₂.infos)
theorem cpiMetaInfo_of_padding {mem : UInt64 → UInt8} {inv₁ inv₂ : CpiInvocation} {i : Nat} {mi : CpiAccountInfo}
    (hPad : InfoPadding mem inv₁ inv₂) (hOk : cpiMetasResolveOk mem inv₁ = true)
    (h : cpiMetaInfo mem inv₂ i = some mi) : cpiMetaInfo mem inv₁ i = some mi := by
  unfold cpiMetaInfo at h ⊢
  rw [hPad.metasPtr, hPad.metasLen] at h
  cases hm : (decodeCpiMetas mem inv₁.metasPtr inv₁.metasLen.toNat)[i]? with
  | none => simp [hm] at h
  | some m =>
    simp only [hm, Option.bind_some] at h ⊢
    obtain ⟨-, -, -, -, _, hRes, -⟩ := (cpiMetasResolveOk_eq_true_iff mem inv₁).mp hOk
    cases h1 : resolveCpiInfo mem inv₁ m.pubkeyPtr with
    | none =>
      exact absurd ((resolveCpiInfos_none_iff_exists_missing mem inv₁).mpr ⟨m, List.mem_of_getElem? hm,
        (cpi_find_none_iff_not_mem (cpiInfoKey mem) inv₁.infos _).mp h1⟩) (hRes ▸ Option.some_ne_none _)
    | some a =>
      have h2 := cpi_resolveKey_eq_of_subset_unique (cpiInfoKey mem) inv₁.infos inv₂.infos _ a hPad.nodup₁
        hPad.nodup₂ hPad.sub h1
      exact (Option.some.inj (h2.symm.trans h)) ▸ rfl
theorem faithful_padding_reflects {pk : Pubkey} {entry : SolanaM UInt64} {fb : VerifyCpiHandler}
    {mem : UInt64 → UInt8} {inv₁ inv₂ : CpiInvocation} {prop : UInt64 → UInt8} {mi : CpiAccountInfo}
    (hPad : InfoPadding mem inv₁ inv₂) (hOk : cpiMetasResolveOk mem inv₁ = true) (hProg : isProgInv pk mem inv₂)
    (hCall : calleeLinkedCpiHandler pk entry fb mem inv₂ = (0, prop)) (hMi : cpiMetaInfo mem inv₂ 1 = some mi) :
    isProgInv pk mem inv₁ ∧ calleeLinkedCpiHandler pk entry fb mem inv₁ = (0, prop) ∧
      cpiMetaInfo mem inv₁ 1 = some mi := by
  have hProg1 : isProgInv pk mem inv₁ := by
    unfold isProgInv at hProg ⊢
    rwa [← hPad.progKey]
  exact ⟨hProg1, (calleeLinkedCpiHandler_eq_of_subset_unique pk entry fb mem inv₁ inv₂ hPad.progKey hPad.metasPtr
    hPad.metasLen hPad.dataPtr hPad.dataLen hPad.seedsPtr hPad.seedsLen hPad.caller hPad.callerPriv hPad.txAlloc hProg1
    hPad.nodup₁ hPad.nodup₂ hPad.sub hOk).symm.trans hCall, cpiMetaInfo_of_padding hPad hOk hMi⟩
theorem coreInsDepositAt_of_padding {pk : Pubkey} {entry : SolanaM UInt64} {fb : VerifyCpiHandler}
    {mem : UInt64 → UInt8} {inv₁ inv₂ : CpiInvocation} (hPad : InfoPadding mem inv₁ inv₂)
    (hOk : cpiMetasResolveOk mem inv₁ = true)
    (h₁ : CoreInsDepositAt pk (calleeLinkedCpiHandler pk entry fb) mem inv₁) :
    CoreInsDepositAt pk (calleeLinkedCpiHandler pk entry fb) mem inv₂ := by
  intro prop mi hCall hProg hDl hOp hMi hLen
  obtain ⟨hP1, hC1, hM1⟩ := faithful_padding_reflects hPad hOk hProg hCall hMi
  simpa only [DepositPost, hPad.dataPtr] using h₁ prop mi hC1 hP1 (hPad.dataLen ▸ hDl) (hPad.dataPtr ▸ hOp) hM1 hLen
theorem coreWithdrawAt_of_padding {pk : Pubkey} {entry : SolanaM UInt64} {fb : VerifyCpiHandler}
    {op : UInt8} {off : UInt64} {mem : UInt64 → UInt8} {inv₁ inv₂ : CpiInvocation}
    (hPad : InfoPadding mem inv₁ inv₂) (hOk : cpiMetasResolveOk mem inv₁ = true)
    (h₁ : CoreWithdrawAt pk (calleeLinkedCpiHandler pk entry fb) op off mem inv₁) :
    CoreWithdrawAt pk (calleeLinkedCpiHandler pk entry fb) op off mem inv₂ := by
  intro prop mi hCall hProg hDl hOp hMi hLen
  obtain ⟨hP1, hC1, hM1⟩ := faithful_padding_reflects hPad hOk hProg hCall hMi
  simpa only [WithdrawPost, hPad.dataPtr] using
    h₁ prop mi hC1 hP1 (hPad.dataLen ▸ hDl) (hPad.dataPtr ▸ hOp) hM1 hLen
def pkPerc : Pubkey := ⟨100, 0, 0, 0⟩
private def pkDex : Pubkey := ⟨101, 0, 0, 0⟩
private def pkMkt : Pubkey := ⟨102, 0, 0, 0⟩
private def pkOwner : Pubkey := ⟨103, 0, 0, 0⟩
private def pkSrcTok : Pubkey := ⟨104, 0, 0, 0⟩
private def pkMint : Pubkey := ⟨105, 0, 0, 0⟩
private def pkDummy : Pubkey := ⟨107, 0, 0, 0⟩
private def pkVaultReal : Pubkey :=
  ⟨11267170378617438388, 10543857819829831814, 17078339113764362306, 6863667260965273150⟩
private def BASE_MEM : UInt64 := 0x4_0000_0000
private def accBlk (i : Nat) : UInt64 := BASE_MEM + UInt64.ofNat (0x1000 * (i + 1))
private def dexByte (n : Nat) : UInt8 :=
  if n < 4 then u64Byte MAGIC_DEX.toUInt64 n else if n == 6 then 6 else if 8 ≤ n ∧ n < 40 then pubkeyByte pkMint (n - 8)
  else if 40 ≤ n ∧ n < 72 then pubkeyByte pkVaultReal (n - 40) else 0
private def mktByte (n : Nat) : UInt8 :=
  if n < 4 then u64Byte MAGIC_MARKET.toUInt64 n else if n == 4 then STATUS_ACTIVE
  else if 16 ≤ n ∧ n < 48 then pubkeyByte pkDex (n - 16)
  else if 184 ≤ n ∧ n < 192 then u64Byte 500 (n - 184)
  else if 368 ≤ n ∧ n < 400 then pubkeyByte pkOwner (n - 368) else 0
private def tokByte (owner : Pubkey) (n : Nat) : UInt8 :=
  if n < 32 then pubkeyByte pkMint n else if n < 64 then pubkeyByte owner (n - 32)
  else if n < 72 then u64Byte 1_000 (n - 64) else if n == 108 then 1 else 0
private def acctByte (key owner : Pubkey) (sz : Nat) (d : Nat → UInt8) (b off : UInt64) : UInt8 :=
  let n := off.toNat
  if n < 32 then pubkeyByte key n else if n < 64 then pubkeyByte owner (n - 32)
  else if n < 72 then u64Byte 1_000_000 (n - 64) else if n < 80 then u64Byte (UInt64.ofNat sz) (n - 72)
  else if 80 ≤ n ∧ n < 80 + sz then d (n - 80)
  else if 896 ≤ n ∧ n < 936 then
    let ip := n - 896
    if ip < 8 then u64Byte b ip else if ip < 16 then u64Byte (b + 0x40) (ip - 8)
    else if ip < 24 then u64Byte (UInt64.ofNat sz) (ip - 16)
    else if ip < 32 then u64Byte (b + 0x50) (ip - 24) else u64Byte (b + 0x20) (ip - 32)
  else 0
private def metaByte (pkPtr : UInt64) (isW isS : UInt8) (k : Nat) : UInt8 :=
  if k < 8 then u64Byte pkPtr k else if k == 8 then isW else if k == 9 then isS else 0
private def hdrByte (off : Nat) : UInt8 :=
  if 0x100 ≤ off ∧ off < 0x120 then pubkeyByte pkPerc (off - 0x100)
  else if 0x200 ≤ off ∧ off < 0x210 then metaByte (accBlk 0) 1 0 (off - 0x200)
  else if 0x210 ≤ off ∧ off < 0x220 then metaByte (accBlk 2) 1 0 (off - 0x210)
  else if 0x220 ≤ off ∧ off < 0x230 then metaByte (accBlk 3) 0 1 (off - 0x220)
  else if 0x230 ≤ off ∧ off < 0x240 then metaByte (accBlk 4) 1 0 (off - 0x230)
  else if 0x240 ≤ off ∧ off < 0x250 then metaByte (accBlk 5) 0 0 (off - 0x240)
  else if 0x250 ≤ off ∧ off < 0x260 then metaByte (accBlk 6) 1 0 (off - 0x250)
  else if 0x260 ≤ off ∧ off < 0x270 then metaByte (accBlk 7) 0 0 (off - 0x260)
  else if off == 0x400 then IxOp.depositInsurance
  else if 0x401 ≤ off ∧ off < 0x409 then u64Byte 100 (off - 0x401) else 0
def depMem (x : UInt64) : UInt8 :=
  if x < BASE_MEM ∨ x ≥ BASE_MEM + 0x9000 then 0 else
    let off := (x - BASE_MEM) &&& 0xfff
    match ((x - BASE_MEM) >>> 12).toNat with
    | 0 => hdrByte off.toNat
    | 1 => acctByte pkDex pkPerc Dex.size.toNat dexByte (accBlk 0) off
    | 2 => acctByte pkDummy pkPerc Market.size.toNat (fun _ => 0) (accBlk 1) off
    | 3 => acctByte pkMkt pkPerc Market.size.toNat mktByte (accBlk 2) off
    | 4 => acctByte pkOwner systemProgId 0 (fun _ => 0) (accBlk 3) off
    | 5 => acctByte pkSrcTok splTokenProgId 165 (tokByte pkOwner) (accBlk 4) off
    | 6 => acctByte pkMint splTokenProgId 82 (fun n => if n == 44 then 6 else if n == 45 then 1 else 0) (accBlk 5) off
    | 7 => acctByte pkVaultReal splTokenProgId 165 (tokByte pkVaultReal) (accBlk 6) off
    | 8 => acctByte splTokenProgId systemProgId 0 (fun _ => 0) (accBlk 7) off
    | _ => 0
private def mkInfo (i : Nat) (dataLen : UInt64) (isS isW : Bool) : CpiAccountInfo :=
  let b := accBlk i
  ⟨b + 0x380, b, b + 0x40, dataLen, b + 0x50, b + 0x20, isS, isW⟩
def dummyInfo : CpiAccountInfo := mkInfo 1 Market.size false false
def f13MktInfo : CpiAccountInfo := mkInfo 2 Market.size false true
def f13Inv : CpiInvocation where
  progKeyPtr := BASE_MEM + 0x100
  metasPtr := BASE_MEM + 0x200
  metasLen := 7
  dataPtr := BASE_MEM + 0x400
  dataLen := 9
  infos := [mkInfo 0 Dex.size false true, dummyInfo, f13MktInfo, mkInfo 3 0 true false, mkInfo 4 165 false true,
    mkInfo 5 82 false false, mkInfo 6 165 false true, mkInfo 7 0 false false]
  seedsPtr := 0
  seedsLen := 0
  callerSlotPrivileges := pinCpiCallerSlots fun p =>
    if p == accBlk 3 + 0x40 then some (true, false)
    else if p == accBlk 0 + 0x40 || p == accBlk 2 + 0x40 ||
        p == accBlk 4 + 0x40 || p == accBlk 6 + 0x40 then some (false, true)
    else if p == accBlk 1 + 0x40 || p == accBlk 5 + 0x40 ||
        p == accBlk 7 + 0x40 then some (false, false)
    else none
theorem f13_privileges_valid : cpiPrivilegesValid depMem f13Inv = true := by decide
theorem f13_account_infos_valid : cpiAccountInfosValid f13Inv = true := by decide
def faithfulCoreCpiHandler : VerifyCpiHandler :=
  calleeLinkedCpiHandler pkPerc (calleeEntryOfProgram Percolator.Core.dispatch) defaultCpiHandler
deriving instance DecidableEq for CpiAccountInfo
private def f13Res : List CpiAccountInfo :=
  [mkInfo 0 Dex.size false true, f13MktInfo, mkInfo 3 0 true false, mkInfo 4 165 false true,
   mkInfo 5 82 false false, mkInfo 6 165 false true, mkInfo 7 0 false false]
private def mkSpec (key owner : Pubkey) (dataLen : UInt64) (isS isW : Bool) : SerializedAccSpec :=
  { key, owner, lamports := 1_000_000, dataLen,
    isSigner := if isS then 1 else 0, isWritable := if isW then 1 else 0 }
private abbrev f13Specs : List SerializedAccSpec :=
  [mkSpec pkDex pkPerc Dex.size false true, mkSpec pkMkt pkPerc Market.size false true,
   mkSpec pkOwner systemProgId 0 true false, mkSpec pkSrcTok splTokenProgId 165 false true,
   mkSpec pkMint splTokenProgId 82 false false, mkSpec pkVaultReal splTokenProgId 165 false true,
   mkSpec splTokenProgId systemProgId 0 false false]
private abbrev f13A (k : Nat) : AccountView := accPtr ACC_MEM_LO f13Specs k
private abbrev f13Ix : Ptr := afterAccsPtr ACC_MEM_LO f13Specs + 8
private theorem f13_res_ok : resolveCpiInfos depMem f13Inv = some f13Res := by decide
private theorem f13_specs_eq : cpiCalleeAccSpecs depMem f13Inv = f13Specs := by decide
private instance (a l x : Ptr) : Decidable (inSpan a l x) := inferInstanceAs (Decidable (_ ∧ _))
private instance (a : Ptr) (l : Nat) (x : Ptr) : Decidable (inSpanNat a l x) := inferInstanceAs (Decidable (_ ∧ _))
private instance (a l : Ptr) : Decidable (SpanValid a l) := inferInstanceAs (Decidable (_ ∧ _))
private abbrev f13Ins : Ptr := dataPtr (f13A 1) + Market.insuranceOff
private abbrev f13Tot : Ptr := dataPtr (f13A 0) + Dex.totalInsuranceOff
private abbrev f13Vlt : Ptr := dataPtr (f13A 0) + Dex.vaultBalanceOff
private def f13Wr : List Ptr := [dataPtr (f13A 3) + 64, dataPtr (f13A 5) + 64, f13Ins, f13Tot, f13Vlt]
private def f13Write (x : Ptr) : Prop := ∃ q ∈ f13Wr, inSpan q 8 x
private def f13Off (p l : Ptr) : Bool :=
  f13Wr.all fun q => decide (q.toNat + (8 : Ptr).toNat ≤ p.toNat ∨ p.toNat + l.toNat ≤ q.toNat)
private theorem f13_av {p l : Ptr} (h : f13Off p l = true) (x : Ptr) : inSpan p l x → ¬ f13Write x :=
  fun hx ⟨q, hq, h'⟩ => not_inSpan_of_spansDisjoint (of_decide_eq_true (p := _ ∨ _) (List.all_eq_true.mp h q hq)) hx h'
private def f13Cs : SvmState :=
  { mem := marshalCpiCalleeMem pkPerc depMem f13Inv, stackSp := STACK_MEM_HI,
    callerProgramId := pubkeyToBytes pkPerc, txDataAllocated := f13Inv.txDataAllocated,
    cpiHandler := defaultCpiHandler, linkedCalleeProgs := [],
    cpiBaselineMem := some (marshalCpiCalleeMem pkPerc depMem f13Inv),
    cpiBaselineSlots := cpiBaselineSlotsOf f13Specs,
    callerSlotPrivileges := pinCpiCallerSlots fun p =>
      ((List.range f13Specs.length).find? fun i => p == f13A i + ABI.accLamportsOffset).bind fun i =>
        match f13Specs[i]? with
        | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
        | none => none }
private theorem f13_marshal : marshalCpiCalleeState pkPerc depMem f13Inv = some f13Cs := rfl
private theorem f13_hv : ValidSerializedInput f13Cs ACC_MEM_LO f13Specs 9 := by
  simpa only [f13_specs_eq, show f13Inv.dataLen = 9 from rfl] using marshalCpiCalleeState_valid_input f13_marshal
private abbrev f13Amt : UInt64 := f13Cs.readU64 (f13Ix + 1)
private theorem f13_keep {u : SvmState} (hK : MemStackOr f13Cs u f13Write) {p : Ptr} (sv : SpanValid p 8)
    (h : f13Off p 8 = true) : u.readU64 p = f13Cs.readU64 p := hK.readU64_disjoint sv (f13_av h)
private theorem f13_xfer : TransferInputs f13Cs (f13A 6) (f13A 3) (f13A 4) (f13A 5) (f13A 2) f13Amt
    (f13Cs.readU8 (dataPtr (f13A 0) + Dex.decimalsOff)) := by
  refine ⟨rfl, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    (by decide : _ = pkMint).trans (by decide : _ = pkMint).symm,
    (by decide : _ = pkMint).trans (by decide : _ = pkMint).symm, by decide, by decide,
    (by decide : _ = pkOwner).trans (by decide : _ = pkOwner).symm, by decide, by decide, fun x hx y hy hxy => ?_,
    Or.inl (by decide), Or.inl (by decide), by decide, by decide, ?_, by decide, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rcases hy with rfl | rfl | rfl | rfl
    all_goals first | rfl | exact absurd hxy (by decide)
  · intro _
    exact ⟨by decide, by decide⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals unfold CallerAccount
    all_goals decide
-- A successful nested CPI refreshes the baseline to its committed memory.
private theorem invoke_baseline {s t : SvmState} {ix infos n seeds ns rc : UInt64}
    (run : sysInvokeSignedC ix infos n seeds ns s = .ok rc t) :
    t.cpiBaselineMem = (if s.cpiBaselineMem.isSome then some t.mem else s.cpiBaselineMem) ∧
      t.cpiBaselineSlots = s.cpiBaselineSlots := by
  unfold sysInvokeSignedC at run
  dsimp only at run
  repeat first | split at run | contradiction
  all_goals cases run
  all_goals simp_all
private theorem f13_transfer_baseline {t : SvmState}
    (run : CPI.tokenTransferChecked (f13A 6) (f13A 3) (f13A 4) (f13A 5) (f13A 2) f13Amt
      (f13Cs.readU8 (dataPtr (f13A 0) + Dex.decimalsOff)) f13Cs = .ok () t) :
    t.cpiBaselineMem = some t.mem ∧ t.cpiBaselineSlots = f13Cs.cpiBaselineSlots := by
  have hDef : CPI.tokenTransferChecked (f13A 6) (f13A 3) (f13A 4) (f13A 5) (f13A 2) f13Amt
      (f13Cs.readU8 (dataPtr (f13A 0) + Dex.decimalsOff)) f13Cs =
      (do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 (f13A 3)
        storeU64 accs4 8 (f13A 4)
        storeU64 accs4 16 (f13A 5)
        storeU64 accs4 24 (f13A 2)
        SplTokenSpecs.mirrorExecTransferChecked (f13A 6) accs4 f13Amt
          (f13Cs.readU8 (dataPtr (f13A 0) + Dex.decimalsOff)) 0) f13Cs := rfl
  rw [hDef] at run
  unfold SplTokenSpecs.mirrorExecTransferChecked at run
  svm_symexec +split run
  obtain ⟨hBase, hSlots⟩ := invoke_baseline hcpi
  have metaFields {p a : Ptr} {w sg : UInt8} {s u : SvmState}
      (h : CPI.writeMeta p a w sg s = .ok () u) :
      u.cpiBaselineMem = s.cpiBaselineMem ∧ u.cpiBaselineSlots = s.cpiBaselineSlots := by
    cases h
    exact ⟨rfl, rfl⟩
  have info {p a : Ptr} {s u : SvmState} (h : CPI.writeAccountInfo p a s = .ok () u) :
      u.cpiBaselineMem = s.cpiBaselineMem ∧ u.cpiBaselineSlots = s.cpiBaselineSlots := by
    cases h
    exact ⟨rfl, rfl⟩
  have ix {p pk mp nm dp dl : Ptr} {s u : SvmState}
      (h : CPI.writeInstruction p pk mp nm dp dl s = .ok () u) :
      u.cpiBaselineMem = s.cpiBaselineMem ∧ u.cpiBaselineSlots = s.cpiBaselineSlots := by
    cases h
    exact ⟨rfl, rfl⟩
  have m0 := metaFields hwriteMeta
  have m1 := metaFields hwriteMeta_1
  have m2 := metaFields hwriteMeta_2
  have m3 := metaFields hwriteMeta_3
  have i0 := info hwriteAccountInfo
  have i1 := info hwriteAccountInfo_1
  have i2 := info hwriteAccountInfo_2
  have i3 := info hwriteAccountInfo_3
  have i4 := ix hwriteInstruction
  have base : s₁₈.cpiBaselineMem = f13Cs.cpiBaselineMem := by
    rw [i4.1, i3.1, i2.1, i1.1, i0.1, m3.1, m2.1, m1.1, m0.1]
    simp only [hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  have slots : s₁₈.cpiBaselineSlots = f13Cs.cpiBaselineSlots := by
    rw [i4.2, i3.2, i2.2, i1.2, i0.2, m3.2, m2.2, m1.2, m0.2]
    simp only [hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  exact ⟨by simpa only [base, show f13Cs.cpiBaselineMem.isSome = true from rfl, ite_true] using hBase,
    hSlots.trans slots⟩
private def f13CoreWr : List Ptr := [f13Ins, f13Tot, f13Vlt]
private def f13CoreWrite (x : Ptr) : Prop := ∃ q ∈ f13CoreWr, inSpan q 8 x
private def f13CoreOff (p l : Ptr) : Bool :=
  f13CoreWr.all fun q => decide (q.toNat + (8 : Ptr).toNat ≤ p.toNat ∨ p.toNat + l.toNat ≤ q.toNat)
private theorem f13_core_av {p l : Ptr} (h : f13CoreOff p l = true) (x : Ptr) :
    inSpan p l x → ¬ f13CoreWrite x :=
  fun hx ⟨q, hq, h'⟩ =>
    not_inSpan_of_spansDisjoint (of_decide_eq_true (p := _ ∨ _) (List.all_eq_true.mp h q hq)) hx h'
private theorem range_same (m n : UInt64 → UInt8) (p : Ptr) (len : Nat)
    (bound : p.toNat + len < 2 ^ 64)
    (same : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + len → m x = n x) :
    memEqRangeBool m n p len = true := by
  induction len generalizing p with
  | zero => rfl
  | succ k ih =>
    have hp : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (b := 1) (by
      have one : (1 : UInt64).toNat = 1 := rfl
      omega)
    have head := same p (Nat.le_refl _) (by omega)
    have tail := ih (p + 1) (by omega) (fun x lo hi => same x (by omega) (by omega))
    simp only [memEqRangeBool, head, beq_self_eq_true, tail, Bool.and_self]
-- The remaining direct writes touch only writable accounts owned by Percolator.
private theorem f13_diff {s t : SvmState} (hs : MemStackOr f13Cs s f13Write)
    (ht : MemStackOr s t f13CoreWrite) :
    cpiDirectDiffValid s.mem t.mem (pubkeyToBytes pkPerc) f13Cs.cpiBaselineSlots = true := by
  have len (k : Fin 7) : s.readU64 (f13A k.1 + 80) = f13Specs[k.1].dataLen := by
    have spans : ∀ k : Fin 7, SpanValid (f13A k.1 + 80) 8 := by decide
    have off : ∀ k : Fin 7, f13Off (f13A k.1 + 80) 8 = true := by decide
    have initial : ∀ k : Fin 7, f13Cs.readU64 (f13A k.1 + 80) = f13Specs[k.1].dataLen := by decide
    exact (f13_keep hs (spans k) (off k)).trans (initial k)
  have owner (k : Fin 7) : memReadBytes s.mem (f13A k.1 + 40) 32 = pubkeyToBytes f13Specs[k.1].owner := by
    have spans : ∀ k : Fin 7, SpanValid (f13A k.1 + 40) 32 := by decide
    have off : ∀ k : Fin 7, f13Off (f13A k.1 + 40) 32 = true := by decide
    have initial : ∀ k : Fin 7, readPubkey f13Cs (f13A k.1 + 40) = f13Specs[k.1].owner := by decide
    rw [memReadBytes_32_eq_pubkeyToBytes]
    exact congrArg pubkeyToBytes ((hs.readPubkey_disjoint (spans k) (f13_av (off k))).trans (initial k))
  have word (k : Fin 7) (off : Fin 2) :
      t.readU64 (f13A k.1 + (if off.1 = 0 then 72 else 80)) =
        s.readU64 (f13A k.1 + (if off.1 = 0 then 72 else 80)) := by
    have spans : ∀ k : Fin 7, ∀ off : Fin 2,
        SpanValid (f13A k.1 + (if off.1 = 0 then 72 else 80)) 8 := by decide
    have away : ∀ k : Fin 7, ∀ off : Fin 2,
        f13CoreOff (f13A k.1 + (if off.1 = 0 then 72 else 80)) 8 = true := by decide
    exact ht.readU64_disjoint (spans k off) (f13_core_av (away k off))
  have ownSame (k : Fin 7) : memEqRangeBool s.mem t.mem (f13A k.1 + 40) 32 = true := by
    have spans : ∀ k : Fin 7, SpanValid (f13A k.1 + 40) 32 := by decide
    have away : ∀ k : Fin 7, f13CoreOff (f13A k.1 + 40) 32 = true := by decide
    exact range_same _ _ _ _ (spans k).2 fun x lo hi =>
      ht.accMemUnchanged (spans k) (f13_core_av (away k)) x ⟨lo, hi⟩
  have dataSame (k : Fin 7) (hk : 2 ≤ k.1) :
      memEqRangeBool s.mem t.mem (f13A k.1 + 88) f13Specs[k.1].dataLen.toNat = true := by
    have spans : ∀ k : Fin 7, SpanValid (f13A k.1 + 88) f13Specs[k.1].dataLen := by decide
    have away : ∀ k : Fin 7, 2 ≤ k.1 →
        f13CoreOff (f13A k.1 + 88) f13Specs[k.1].dataLen = true := by decide
    exact range_same _ _ _ _ (spans k).2 fun x lo hi =>
      ht.accMemUnchanged (spans k) (f13_core_av (away k hk)) x ⟨lo, hi⟩
  unfold cpiDirectDiffValid
  rw [show f13Cs.cpiBaselineSlots = (List.finRange 7).map
    (fun k : Fin 7 => (f13A k.1, f13Specs[k.1].isWritable != 0)) from rfl, List.all_eq_true]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index]
  rintro _ k rfl
  dsimp only
  have lam := word k 0
  have size := word k 1
  change t.readU64 (f13A k.1 + 72) = s.readU64 (f13A k.1 + 72) at lam
  change t.readU64 (f13A k.1 + 80) = s.readU64 (f13A k.1 + 80) at size
  simp only [memReadU64_eq_readU64, lam, size, len k, owner k, ownSame k]
  have cases : k.1 = 0 ∨ k.1 = 1 ∨ 2 ≤ k.1 := by omega
  rcases cases with h | h | h
  · have hk : k = ⟨0, by decide⟩ := Fin.ext h
    subst k
    rw [show (f13Specs[0].isWritable != 0) = true from rfl,
      show (pubkeyToBytes f13Specs[0].owner == pubkeyToBytes pkPerc) = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    decide
  · have hk : k = ⟨1, by decide⟩ := Fin.ext h
    subst k
    rw [show (f13Specs[1].isWritable != 0) = true from rfl,
      show (pubkeyToBytes f13Specs[1].owner == pubkeyToBytes pkPerc) = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    decide
  · rw [dataSame k h]
    simp only [beq_self_eq_true, Bool.and_self, UInt64.le_refl]
    split
    · rfl
    · split
      · rfl
      · have bound : ∀ k : Fin 7, f13Specs[k.1].dataLen ≤
            f13Specs[k.1].dataLen + MAX_PERMITTED_DATA_INCREASE := by decide
        simpa only [decide_eq_true_eq] using bound k
private theorem f13_run_with_diff : ∃ u, VaultOps.handleDepositInsurance ACC_MEM_LO f13Cs = .ok () u ∧
    u.readU64 f13Ins = 600 ∧ MemStackOr f13Cs u f13Write ∧
    cpiDirectDiffValid (u.cpiBaselineMem.getD f13Cs.mem) u.mem
      (pubkeyToBytes pkPerc) f13Cs.cpiBaselineSlots = true := by
  have hP7 : TxExecState (fun _ => False) (VaultOps.VaultTransferAccs.unpack ACC_MEM_LO) f13Cs
      (f13A 0, f13A 1, f13A 2, f13A 3, f13A 4, f13A 5, f13A 6, { ptr := f13Ix, len := 9 }, f13Ix + 9) f13Cs := by
    apply fwd_of_eq
    unfold VaultOps.VaultTransferAccs.unpack unpack7 Input.parseStrict7
    have hnd (k : Nat) (hk : k < 7 := by decide) := (AccountView.requireNonDup_ok_iff (f13A k) PErr.aliasedAccounts
      f13Cs f13Cs).mpr ⟨(by decide : ∀ k < 7, f13Cs.readU8 (f13A k) = ABI.nonDupMarker) k hk, rfl⟩
    simp only [Bind.bind, SolanaM.bind, f13_hv.parse7_valid (by decide), hnd 0, hnd 1, hnd 2, hnd 3, hnd 4, hnd 5,
      hnd 6]
    rfl
  have hDex : readPubkey f13Cs (keyPtr (f13A 0)) = readPubkey f13Cs (Market.ptr_dex (dataPtr (f13A 1))) :=
    (by decide : _ = pkDex).trans (by decide : _ = pkDex).symm
  have hQ : readPubkey f13Cs (keyPtr (f13A 4)) = readPubkey f13Cs (Dex.ptr_quoteMint (dataPtr (f13A 0))) :=
    (by decide : _ = pkMint).trans (by decide : _ = pkMint).symm
  have hV : readPubkey f13Cs (keyPtr (f13A 5)) = readPubkey f13Cs (Dex.ptr_vaultPda (dataPtr (f13A 0))) :=
    (by decide : _ = pkVaultReal).trans (by decide : _ = pkVaultReal).symm
  have hMO : readPubkey f13Cs (ownerPtr (f13A 4)) = readPubkey f13Cs (keyPtr (f13A 6)) :=
    (by decide : _ = splTokenProgId).trans (by decide : _ = splTokenProgId).symm
  have hVO : readPubkey f13Cs (ownerPtr (f13A 5)) = readPubkey f13Cs (keyPtr (f13A 6)) :=
    (by decide : _ = splTokenProgId).trans (by decide : _ = splTokenProgId).symm
  obtain ⟨⟨⟩, t1, exec, -⟩ := tokenTransferChecked_succeeds f13_xfer ⟨by decide, by decide⟩ (by decide)
  obtain ⟨hBase, -⟩ := f13_transfer_baseline exec.run
  have rd {p : Ptr} {v : UInt64} (hv : f13Cs.readU64 p = v) (sv : SpanValid p 8)
      (d : ∀ k ∈ [3, 5], (dataPtr (f13A k) + 64).toNat + (8 : Ptr).toNat ≤ p.toNat ∨
        p.toNat + (8 : Ptr).toNat ≤ (dataPtr (f13A k) + 64).toNat) : t1.readU64 p = v :=
    (exec.mem.readU64_disjoint sv fun _ hx h => h.elim (not_inSpan_of_spansDisjoint (d 3 (by decide)) hx)
      (not_inSpan_of_spansDisjoint (d 5 (by decide)) hx)).trans hv
  have hm : t1.readU64 f13Ins = 500 := rd (by decide) ⟨by decide, by decide⟩ (by decide)
  have hd1 : t1.readU64 f13Tot = 0 := rd (by decide) ⟨by decide, by decide⟩ (by decide)
  have hd2 : t1.readU64 f13Vlt = 0 := rd (by decide) ⟨by decide, by decide⟩ (by decide)
  have skip (a b : Ptr) (h : a + 8 ≤ b ∨ b + 8 ≤ a := by decide) (ha : a ≤ 0xFFFFFFFFFFFFFFF7 := by decide)
      (hb : b ≤ 0xFFFFFFFFFFFFFFF7 := by decide) (s : SvmState) (v : UInt64) :
      (s.writeU64 a v).readU64 b = s.readU64 b := SvmState.readU64_writeU64_disjoint s a b v h ha hb
  have ok {s : SvmState} {a : Ptr} {v : UInt64} (h : s.readU64 a = v) (hb : v.toNat + f13Amt.toNat < 2 ^ 64) :
      (s.readU64 a).toNat + f13Amt.toNat < 2 ^ 64 := h ▸ hb
  have p1 := ok hm (by decide)
  have p2 := ok (((skip f13Ins f13Tot) t1 (t1.readU64 f13Ins + f13Amt)).trans hd1) (by decide)
  have p3 := ok (((skip f13Tot f13Vlt) _ ((t1.writeU64 f13Ins (t1.readU64 f13Ins + f13Amt)).readU64 f13Tot +
    f13Amt)).trans (((skip f13Ins f13Vlt) t1 (t1.readU64 f13Ins + f13Amt)).trans hd2)) (by decide)
  show ∃ u, _ ∧ _
  svm_fwd_step using [hP7]
  iterate 16 svm_fwd_step
  svm_fwd_step using [exec]
  iterate 3 svm_fwd_step
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · rw [skip f13Vlt f13Ins, skip f13Tot f13Ins, SvmState.readU64_writeU64_same, hm]
    decide
  · refine (exec.mem.trans_union ((WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide)).trans_union
      ((WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide)).trans_union
      (WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide))))).weaken fun x h => ?_
    rcases h with (h | h) | h | h | h
    all_goals exact ⟨_, by decide, h⟩
  · have hs : MemStackOr f13Cs t1 f13Write := exec.mem.weaken fun x h => by
      rcases h with h | h
      all_goals exact ⟨_, by decide, h⟩
    change cpiDirectDiffValid (t1.cpiBaselineMem.getD f13Cs.mem) _ _ _ = true
    rw [hBase]
    apply f13_diff hs
    refine ((WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide)).trans_union
      ((WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide)).trans_union
      (WireAuto.CpiBufAuto.memStackOr_writeU64 _ (by decide)))).weaken fun x h => ?_
    rcases h with h | h | h
    all_goals exact ⟨_, by decide, h⟩
theorem f13_meta1_resolves_market : cpiMetaInfo depMem f13Inv 1 = some f13MktInfo := by decide
theorem f13_dummy_never_resolved : cpiMetaInfo depMem f13Inv 1 ≠ some dummyInfo :=
  fun h => absurd (f13_meta1_resolves_market.symm.trans h) (by decide)
private theorem f13_handler_eq :
    ∃ u, faithfulCoreCpiHandler depMem f13Inv = (0, commitCpiCalleeWritable depMem f13Inv u) ∧
    u.readU64 (dataPtr (f13A 1) + MktOff.insurance) = 600 ∧
    u.readU64 (dataPtr (f13A 1) + MktOff.insFronted) = f13Cs.readU64 (dataPtr (f13A 1) + MktOff.insFronted) ∧
    u.mem (dataPtr (f13A 1) + MktOff.status) = f13Cs.mem (dataPtr (f13A 1) + MktOff.status) := by
  obtain ⟨u, hRun, h600, hKeep, hDiff⟩ := f13_run_with_diff
  have hDisp : Percolator.Core.dispatch ACC_MEM_LO f13Cs = .ok () u := by
    rw [Percolator.Verify.TypedChainComposition.dispatch_eq_route f13_hv.parseIxOnly_valid (by decide),
      show f13Cs.readU8 f13Ix = IxOp.depositInsurance by decide]
    exact hRun
  exact ⟨u, calleeLinkedCpiHandler_callee_succeeds pkPerc _ defaultCpiHandler depMem f13Inv f13Cs u
    ((isProgInvBool_eq_true_iff pkPerc depMem f13Inv).mp (by decide)) (by decide) f13_marshal
    ((calleeEntryOfProgram_ok0_iff Percolator.Core.dispatch f13Cs u).mpr hDisp) hDiff, h600,
    f13_keep hKeep ⟨by decide, by decide⟩ (by decide),
    hKeep.readU8_disjoint ⟨by decide, by decide⟩ (f13_av (by decide))⟩
theorem f13_faithful_core_ok : (faithfulCoreCpiHandler depMem f13Inv).1 = 0 := by
  obtain ⟨_, hOk, -⟩ := f13_handler_eq
  rw [hOk]
theorem f13_faithful_core_deposit_post :
    DepositPost depMem (faithfulCoreCpiHandler depMem f13Inv).2 f13Inv f13MktInfo := by
  obtain ⟨cs', hOk, h600, hF, hS⟩ := f13_handler_eq
  rw [hOk]
  have cIns := commitCpiCalleeWritable_data_u64 depMem f13Inv cs' f13_res_ok (i := 1) (by decide) 184 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have cFr := commitCpiCalleeWritable_data_u64 depMem f13Inv cs' f13_res_ok (i := 1) (by decide) 360 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have cSt := commitCpiCalleeWritable_data_byte depMem f13Inv cs' f13_res_ok (i := 1) (by decide) 4 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [f13_specs_eq] at cSt
  simp only [f13Res, List.getElem_cons_succ, List.getElem_cons_zero] at cSt
  rw [show UInt64.ofNat 4 = MktOff.status from rfl] at cSt
  refine ⟨by decide, ?_, ?_, ?_⟩
  · exact cIns.trans (h600.trans (by decide))
  · have initial : f13Cs.readU64 (dataPtr (f13A 1) + MktOff.insFronted) =
        memReadU64 depMem (f13MktInfo.dataPtr + MktOff.insFronted) := by decide
    exact cFr.trans (hF.trans initial)
  · have initial : f13Cs.mem (dataPtr (f13A 1) + MktOff.status) =
        depMem (f13MktInfo.dataPtr + MktOff.status) := by decide
    have result := hS.trans initial
    with_reducible exact cSt.trans result
theorem f13_faithful_core_satisfies_deposit_at :
    CoreInsDepositAt pkPerc faithfulCoreCpiHandler depMem f13Inv := by
  intro prop mi hCall _ _ _ hMi _
  rw [f13_meta1_resolves_market] at hMi
  have market : f13MktInfo = mi := Option.some.inj hMi
  have post := f13_faithful_core_deposit_post
  rw [market, hCall] at post
  exact post
end Percolator.Verify.TypedInsCpiNonVacuity
