/-
  Percolator.Verify.ProofD_CalleeLinkedModules
  Proof D: Concrete Callee-Linked `InsuranceModule` Eliminating Assumed `CoreIns*CpiContract`!

  Wires `LeanSVM.Verify.CalleeLink` directly to compiled Core `Percolator.Program.dispatch`
  (= `Percolator.Program.entrypoint`) so `InsuranceModule` CPIs into Core execute the real
  compiled `Op 8 DepositInsurance` and `Op 9 WithdrawInsurance` handlers with ZERO assumed
  `T11.CoreInsDepositCpiContract` / `T11.CoreInsWithdrawCpiContract` hypotheses, and combines
  them via `LeanSVM.Verify.linked_callee_joint_trace_preserves` into the end-to-end unconditional
  LP cash-floor theorem.

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 `axiom`, 0 warnings, 0 heartbeat/recDepth bumps, 0 `bv_decide`, 0 `native_decide`.
-/
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.ProgramTrace
import Percolator.Program
import Percolator.Verify.T11InsuranceModule
import Percolator.Verify.ChainPnlSolvent
import Percolator.Verify.ChainPnlSolventRefreshed
import Percolator.Verify.PnlSolventDispatch
import Percolator.Verify.KeeperTraceAlgebra

namespace Percolator.Verify.ProofD

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Input
open Percolator Percolator.InsuranceModule Percolator.Verify Percolator.Verify.T11

/-! ===========================================================================
    SECTION 1: CONCRETE CALLEE-LINKED CPI HANDLER FOR CORE PERCOLATOR
    =========================================================================== -/

/-- Concrete Agave callee-linked `VerifyCpiHandler` wiring CPIs targeting `percProgId` directly
    to Core `Percolator.Program.dispatch` (= `Percolator.Program.entrypoint`), and delegating
    SPL Token / System Program / other CPIs to `defaultCpiHandler`. -/
def coreLinkedCpiHandler (percProgId : Pubkey) : VerifyCpiHandler :=
  calleeLinkedProgramCpiHandler percProgId Percolator.Program.dispatch defaultCpiHandler

/-- Every successful `coreLinkedCpiHandler` call on `percProgId` executes BOTH
    `Percolator.Program.dispatch ACC_MEM_LO cs = .ok () cs'` AND
    `Percolator.Program.entrypoint ACC_MEM_LO cs = (0, cs')` on the marshaled Agave input `cs`. -/
theorem coreLinkedCpiHandler_eq_entrypoint_ok
    {percProgId : Pubkey} {mem proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    (hProg : isProgInv percProgId mem inv)
    (hOk : coreLinkedCpiHandler percProgId mem inv = (0, proposedMem)) :
    ∃ cs cs',
      marshalCpiCalleeState percProgId mem inv = some cs ∧
      ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen ∧
      Percolator.Program.dispatch ACC_MEM_LO cs = .ok () cs' ∧
      Percolator.Program.entrypoint ACC_MEM_LO cs = (0, cs') ∧
      proposedMem = commitCpiCalleeWritable mem inv cs' := by
  obtain ⟨cs, cs', hM, hv, hRun, hMem⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok percProgId Percolator.Program.dispatch
      defaultCpiHandler mem proposedMem inv hProg hOk
  exact ⟨cs, cs', hM, hv, hRun, by unfold Percolator.Program.entrypoint SolanaM.runEntry; rw [hRun], hMem⟩

/-- `coreLinkedCpiHandler` unconditionally satisfies `CpiPolicyAgave` for any non-SPL, non-System
    `percProgId` (via `CalleeLink` + `defaultCpiHandler_satisfies_cpiPolicyAgave`). -/
theorem coreLinkedCpiHandler_satisfies_cpiPolicyAgave
    (callerProgId percProgId : Pubkey)
    (hNeSpl : percProgId ≠ splTokenProgId) (hNeSys : percProgId ≠ systemProgId) :
    CpiPolicyAgave callerProgId (coreLinkedCpiHandler percProgId) :=
  calleeLinkedProgramCpiHandler_satisfies_cpiPolicyAgave
    callerProgId percProgId Percolator.Program.dispatch defaultCpiHandler
    hNeSpl hNeSys (defaultCpiHandler_satisfies_cpiPolicyAgave callerProgId)

/-- Every successful `coreLinkedCpiHandler` call on `percProgId` enforces Agave
    account-order, key, signer, and writable flag matching (`cpiMetasMatchInfos mem inv = true`
    and `(cpiCalleeAccSpecs mem inv).map (·.key) = metas.map pubkey`). -/
theorem coreLinkedCpiHandler_callee_ok_metasMatch
    {percProgId : Pubkey} {mem proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    (hProg : isProgInv percProgId mem inv)
    (hOk : coreLinkedCpiHandler percProgId mem inv = (0, proposedMem)) :
    cpiMetasMatchInfos mem inv = true ∧
    (cpiCalleeAccSpecs mem inv).map (·.key) =
      (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map (fun m => memReadPubkey mem m.pubkeyPtr) :=
  calleeLinkedProgramCpiHandler_callee_ok_metasMatch
    percProgId Percolator.Program.dispatch defaultCpiHandler mem proposedMem inv hProg hOk

/-- Exact `Nat`-coordinate interval disjointness `[p1, p1 + l1) ∩ [p2, p2 + l2) = ∅`. -/
def spanNatDisj (p1 : UInt64) (l1 : Nat) (p2 : UInt64) (l2 : Nat) : Prop :=
  p1.toNat + l1 ≤ p2.toNat ∨ p2.toNat + l2 ≤ p1.toNat

/-- Agave non-overlapping callee-owned CPI account layout condition for account index 1 (`mktInfo`):
    `mktInfo.dataPtr[0..dataLen)` does not wrap, does not overlap its own `lamportsPtr[0..8)`,
    and does not overlap any later (`j > 1`) writable account's `lamportsPtr` or callee-owned data. -/
def cpiMkt1NonOverlapping (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  match inv.infos[1]? with
  | none => True
  | some mktInfo =>
    mktInfo.dataPtr.toNat + mktInfo.dataLen.toNat ≤ 2 ^ 64 ∧
    spanNatDisj mktInfo.lamportsPtr 8 mktInfo.dataPtr mktInfo.dataLen.toNat ∧
    ∀ (j : Nat) (hj : j < inv.infos.length), 1 < j →
      cpiMetaAllowsWrite mem inv (inv.infos[j]'hj) = true →
      spanNatDisj (inv.infos[j]'hj).lamportsPtr 8 mktInfo.dataPtr mktInfo.dataLen.toNat ∧
      (memEq32 mem (inv.infos[j]'hj).ownerPtr inv.progKeyPtr = true →
        spanNatDisj (inv.infos[j]'hj).dataPtr (inv.infos[j]'hj).dataLen.toNat
          mktInfo.dataPtr mktInfo.dataLen.toNat)

/-! ===========================================================================
    SECTION 2: CORE `Op 8` & `Op 9` CALLEE PROOFS ELIMINATING `CoreIns*CpiContract`
    =========================================================================== -/

private theorem peel_pure {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (hp : PureM m) (h : (m >>= f) s = .ok r s') : ∃ v, m s = .ok v s ∧ f v s = .ok r s' := by
  rcases (bind_ok_iff ..).mp h with ⟨v, s1, h1, h2⟩; have hs := hp _ _ _ h1; subst hs; exact ⟨v, h1, h2⟩

private theorem peel_req {α : Type} {c : Bool} {e : UInt64} {f : Unit → SolanaM α} {r : α} {s s' : SvmState}
    (h : (SolanaM.require c e >>= f) s = .ok r s') : c = true ∧ f () s = .ok r s' := by
  rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, s1, h1, h2⟩; rcases (require_ok_iff ..).mp h1 with ⟨hc, hs⟩; subst hs; exact ⟨hc, h2⟩

private theorem peel_loadU64 {α : Type} {p o : UInt64} {f : UInt64 → SolanaM α} {r : α} {s s' : SvmState}
    (h : (loadU64 p o >>= f) s = .ok r s') : f (s.readU64 (p + o)) s = .ok r s' := by
  rcases (bind_ok_iff ..).mp h with ⟨v, s1, h1, h2⟩; rcases (loadU64_ok_iff ..).mp h1 with ⟨hv, hs⟩; subst hv; subst hs; exact h2

private theorem peel_loadU8 {α : Type} {p o : UInt64} {f : UInt8 → SolanaM α} {r : α} {s s' : SvmState}
    (h : (loadU8 p o >>= f) s = .ok r s') : f (s.readU8 (p + o)) s = .ok r s' := by
  rcases (bind_ok_iff ..).mp h with ⟨v, s1, h1, h2⟩; rcases (loadU8_ok_iff ..).mp h1 with ⟨hv, hs⟩; subst hv; subst hs; exact h2

private theorem readU64_writeU64_disj {s : SvmState} {p q v : UInt64}
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) (hd : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
    (s.writeU64 p v).readU64 q = s.readU64 q :=
  readU64_eq_of_memEqRange hq fun x hx => mem_writeU64_outside_span s p x v hp fun hin => by
    unfold inSpan at hx hin; have : (8 : UInt64).toNat = 8 := rfl; omega

private def SafeStep (W : UInt64 → Prop) (drop : Nat) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s r s' h2, drop < s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat → m s = .ok r s' →
    m { s with cpiHandler := h2 } = .ok r { s' with cpiHandler := h2 } ∧
    s'.cpiHandler = s.cpiHandler ∧
    s.stackSp.toNat - drop ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    ∀ x, ¬ W x → s'.mem x = s.mem x

private theorem safe_bind {W : UInt64 → Prop} {d1 d2 : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (h1 : SafeStep W d1 m) (h2 : ∀ a, SafeStep W d2 (f a)) : SafeStep W (d1 + d2) (m >>= f) :=
  fun s r s' hc hLo hHi hOk => by
    rcases (bind_ok_iff ..).mp hOk with ⟨a, s1, hm, hf⟩
    have ⟨hmC, hmCp, hmLo, hmHi, hmM⟩ := h1 s a s1 hc (by omega) hHi hm
    have ⟨hfC, hfCp, hfLo, hfHi, hfM⟩ := h2 a s1 r s' hc (by omega) (by omega) hf
    exact ⟨(bind_ok_iff ..).mpr ⟨a, _, hmC, hfC⟩, hfCp.trans hmCp, by omega, by omega,
      fun x hW => (hfM x hW).trans (hmM x hW)⟩

private theorem safe_bind0 {W : UInt64 → Prop} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (h1 : SafeStep W 0 m) (h2 : ∀ a, SafeStep W 0 (f a)) : SafeStep W 0 (m >>= f) :=
  safe_bind h1 h2

private theorem safe_mono {W : UInt64 → Prop} {d1 d2 : Nat} {α : Type} {m : SolanaM α} (h : SafeStep W d1 m) (hd : d1 ≤ d2) :
    SafeStep W d2 m := fun s r s' hc hLo hHi hOk => by
  have ⟨a, b, c, d, e⟩ := h s r s' hc (by omega) hHi hOk; exact ⟨a, b, by omega, d, e⟩

private theorem safe_of_pure {W : UInt64 → Prop} {α : Type} {m : SolanaM α}
    (hp : PureM m) (hci : ∀ s r s' h2, m s = .ok r s' → m { s with cpiHandler := h2 } = .ok r { s' with cpiHandler := h2 }) :
    SafeStep W 0 m := fun s r s' h2 _ _ hOk => by
  have hs := hp s r s' hOk; rw [hs]; rw [hs] at hOk
  exact ⟨hci s r s h2 hOk, rfl, by change s.stackSp.toNat - 0 ≤ s.stackSp.toNat; omega, Nat.le_refl _, fun _ _ => rfl⟩

private theorem safe_store64_span {W : UInt64 → Prop} {b : Ptr} {len : Nat} {o v : UInt64}
    (hNW : b.toNat + len ≤ 2 ^ 64) (hFit : o.toNat + 8 ≤ len) (hIn : ∀ x, inSpanNat b len x → W x) :
    SafeStep W 0 (storeU64 b o v) := fun s _ s' _ _ _ hOk => by
  have hO := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
  rw [storeU64_ok_iff] at hOk; subst hOk
  exact ⟨by rw [storeU64_ok_iff]; rfl, rfl, by change s.stackSp.toNat - 0 ≤ s.stackSp.toNat; omega, Nat.le_refl _,
    fun x hW => mem_writeU64_outside_span _ _ x v (by omega) fun hin => hW (hIn x ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)⟩

private theorem safe_store32_span {W : UInt64 → Prop} {b : Ptr} {len : Nat} {o : UInt64} {v : UInt32}
    (hNW : b.toNat + len ≤ 2 ^ 64) (hFit : o.toNat + 4 ≤ len) (hIn : ∀ x, inSpanNat b len x → W x) :
    SafeStep W 0 (storeU32 b o v) := fun s _ s' _ _ _ hOk => by
  have hO := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
  rw [storeU32_ok_iff] at hOk; subst hOk
  exact ⟨by rw [storeU32_ok_iff]; rfl, rfl, by change s.stackSp.toNat - 0 ≤ s.stackSp.toNat; omega, Nat.le_refl _,
    fun x hW => mem_writeU32_outside _ _ x v (by omega) fun hin => hW (hIn x ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; have : (4 : UInt64).toNat = 4 := rfl; omega⟩)⟩

private theorem safe_store8_span {W : UInt64 → Prop} {b : Ptr} {len : Nat} {o : UInt64} {v : UInt8}
    (hNW : b.toNat + len ≤ 2 ^ 64) (hFit : o.toNat < len) (hIn : ∀ x, inSpanNat b len x → W x) :
    SafeStep W 0 (storeU8 b o v) := fun s _ s' _ _ _ hOk => by
  have hO := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
  rw [storeU8_ok_iff] at hOk; subst hOk
  exact ⟨by rw [storeU8_ok_iff]; rfl, rfl, by change s.stackSp.toNat - 0 ≤ s.stackSp.toNat; omega, Nat.le_refl _,
    fun x hW => mem_writeU8_ne _ _ x v fun he => hW (he ▸ hIn (b + o) ⟨by omega, by omega⟩)⟩

private theorem u64_sub_ge_of_out {a p w : UInt64}
    (hpw : p.toNat + w.toNat ≤ 2 ^ 64) (hout : a.toNat < p.toNat ∨ p.toNat + w.toNat ≤ a.toNat) :
    ¬ (a - p < w) := by
  intro h; have hlt := UInt64.lt_iff_toNat_lt.mp h
  rcases hout with hLo | hHi
  · have ha := a.toNat_lt; have hp := p.toNat_lt
    have hsub : (a - p).toNat = 2 ^ 64 - p.toNat + a.toNat := by rw [UInt64.toNat_sub]; exact Nat.mod_eq_of_lt (by omega)
    omega
  · rw [u64_sub_toNat_noWrap (by omega)] at hlt; omega

private theorem cpiAccountWritable_false_of_below
    {origMem proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    {s0 : SvmState} {infoPtr : Ptr} {a x : UInt64} {hi : Nat}
    (hAccLo : ACC_MEM_LO.toNat ≤ x.toNat) (hxHi : x.toNat < hi)
    (hInfoLo : infoPtr.toNat + 56 ≤ ACC_MEM_LO.toNat) (haGe : hi ≤ a.toNat)
    (haNW : a.toNat + 88 + (s0.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    cpiAccountWritable origMem proposedMem inv (expectedCpiInfo s0 infoPtr a) x = false := by
  unfold cpiAccountWritable
  cases hw : cpiWriteWindowOf origMem proposedMem inv (expectedCpiInfo s0 infoPtr a) with
  | none => rfl
  | some win =>
    unfold cpiWriteWindowOf at hw; split at hw
    · cases hw
    · injection hw with hwin; subst hwin
      have hAccLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
      have hInfo16 : (infoPtr + 16).toNat = infoPtr.toNat + 16 := by rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)]; rfl
      have hLam : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := by rw [u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; rfl
      have hLam8 : (a + ABI.accLamportsOffset + 8).toNat = a.toNat + 80 := by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), hLam]; rfl
      have hOwn : (AccountView.ownerPtr a).toNat = a.toNat + 40 := by change (a + 40).toNat = _; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
      have hDp : (AccountView.dataPtr a).toNat = a.toNat + 88 := by change (a + 88).toNat = _; rw [u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
      have hNotLam : ¬ (x - (a + ABI.accLamportsOffset) < 8) := u64_sub_ge_of_out (by have : (8 : UInt64).toNat = 8 := rfl; omega) (Or.inl (by omega))
      have hNotOwn : ¬ (x - AccountView.ownerPtr a < 32) := u64_sub_ge_of_out (by have : (32 : UInt64).toNat = 32 := rfl; omega) (Or.inl (by omega))
      have hNotInfo16 : ¬ (x - (infoPtr + 16) < 8) := u64_sub_ge_of_out (by have : (8 : UInt64).toNat = 8 := rfl; omega) (Or.inr (by have : (8 : UInt64).toNat = 8 := rfl; omega))
      have hNotLam8 : ¬ (x - (a + ABI.accLamportsOffset + 8) < 8) := u64_sub_ge_of_out (by have : (8 : UInt64).toNat = 8 := rfl; omega) (Or.inl (by omega))
      let dl := s0.readU64 (a + ABI.accDataLenOffset)
      have hDlEq : dl.toNat = (s0.readU64 (a + ABI.accDataLenOffset)).toNat := rfl
      let maxL : UInt64 :=
        if !memEq32 origMem (AccountView.ownerPtr a) inv.progKeyPtr then 0
        else if memReadU64 proposedMem (infoPtr + 16) > dl then
          if memReadU64 proposedMem (infoPtr + 16) ≤ dl + MAX_PERMITTED_DATA_INCREASE then memReadU64 proposedMem (infoPtr + 16)
          else dl + MAX_PERMITTED_DATA_INCREASE
        else dl
      have hMaxLe : maxL.toNat ≤ dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
        have hAddNat : (dl + MAX_PERMITTED_DATA_INCREASE).toNat = dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := u64_add_toNat_noWrap (by omega)
        dsimp only [maxL]
        split
        · simp
        · split
          · split
            · rename_i hle; have := UInt64.le_iff_toNat_le.mp hle; omega
            · omega
          · omega
      have hNotData : ¬ (x - AccountView.dataPtr a < maxL) := u64_sub_ge_of_out (by omega) (Or.inl (by omega))
      unfold CpiWriteWindow.contains; dsimp only [expectedCpiInfo]
      simp only [decide_eq_false hNotLam, decide_eq_false hNotOwn, decide_eq_false hNotInfo16, decide_eq_false hNotLam8,
        Bool.and_false, Bool.false_or, Bool.or_false]
      change (_ && decide (x - AccountView.dataPtr a < maxL)) = false
      rw [decide_eq_false hNotData, Bool.and_false]

private def mirrorExecTransfer (tokProg accs4 : Ptr) (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  let source ← loadU64 accs4 0; let mint ← loadU64 accs4 8; let dest ← loadU64 accs4 16; let authority ← loadU64 accs4 24
  let buf ← stackAlloc 344; let metas := buf + 40; let infos := buf + 104; let data := buf + 328
  storeU8 data 0 12; storeU64 data 1 amount; storeU8 data 9 decimals
  CPI.writeMeta metas source 1 0; CPI.writeMeta (metas + 16) mint 0 0
  CPI.writeMeta (metas + 32) dest 1 0; CPI.writeMeta (metas + 48) authority 0 1
  CPI.writeAccountInfo infos source; CPI.writeAccountInfo (infos + 56) mint
  CPI.writeAccountInfo (infos + 112) dest; CPI.writeAccountInfo (infos + 168) authority
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos 4 signersPtr signersLen; SolanaM.require (rc == 0) rc

private theorem store4_chain {a v0 v1 v2 v3 : UInt64} {s0 s4 : SvmState} (hNW : a.toNat + 32 ≤ 2 ^ 64)
    (hOk : (do storeU64 a 0 v0; storeU64 a 8 v1; storeU64 a 16 v2; storeU64 a 24 v3) s0 = .ok () s4) :
    s4.stackSp = s0.stackSp ∧
    s4.readU64 (a + 0) = v0 ∧ s4.readU64 (a + 8) = v1 ∧ s4.readU64 (a + 16) = v2 ∧ s4.readU64 (a + 24) = v3 ∧
    ∀ x, ¬ inSpanNat a 32 x → s4.mem x = s0.mem x := by
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s1, h0, hOk⟩; rw [storeU64_ok_iff] at h0
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s2, h1, hOk⟩; rw [storeU64_ok_iff] at h1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s3, h2, h3⟩; rw [storeU64_ok_iff] at h2 h3
  have h0n : (a + 0).toNat = a.toNat + 0 := u64_add_toNat_noWrap (by have : (0 : UInt64).toNat = 0 := rfl; omega)
  have h8n : (a + 8).toNat = a.toNat + 8 := u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have h16n : (a + 16).toNat = a.toNat + 16 := u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)
  have h24n : (a + 24).toNat = a.toNat + 24 := u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega)
  have hO : ∀ (st : SvmState) (c v x : UInt64), c.toNat ≤ 24 → ¬ inSpanNat a 32 x → (st.writeU64 (a + c) v).mem x = st.mem x :=
    fun st c v x hc hx => by
      have hAc : (a + c).toNat = a.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
      exact mem_writeU64_outside_span st (a + c) x v (by omega) fun hin =>
        hx ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩
  refine ⟨by rw [h3, h2, h1, h0]; rfl,
    by rw [h3, readU64_writeU64_disj (by omega) (by omega) (Or.inr (by omega)), h2, readU64_writeU64_disj (by omega) (by omega) (Or.inr (by omega)), h1, readU64_writeU64_disj (by omega) (by omega) (Or.inr (by omega)), h0, SvmState.readU64_writeU64_same],
    by rw [h3, readU64_writeU64_disj (by omega) (by omega) (Or.inr (by omega)), h2, readU64_writeU64_disj (by omega) (by omega) (Or.inr (by omega)), h1, SvmState.readU64_writeU64_same],
    by rw [h3, readU64_writeU64_disj (by omega) (by omega) (Or.inr (by omega)), h2, SvmState.readU64_writeU64_same],
    by rw [h3, SvmState.readU64_writeU64_same],
    fun x hx => by rw [h3, hO _ 24 _ x (by decide) hx, h2, hO _ 16 _ x (by decide) hx, h1, hO _ 8 _ x (by decide) hx, h0, hO _ 0 _ x (by decide) hx]⟩

private theorem execTransferChecked_preserves_below
    {tokProg accs4 : Ptr} {amount : UInt64} {decimals : UInt8} {signersPtr : Ptr}
    {s0 s1 : SvmState} {hi : Nat}
    (hSpLo : 344 < s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAccs : ∀ i ∈ ([0, 8, 16, 24] : List UInt64),
      let a := s0.readU64 (accs4 + i)
      hi ≤ a.toNat ∧ ACC_MEM_LO.toNat ≤ a.toNat ∧
      a.toNat + 88 + (s0.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hOk : mirrorExecTransfer tokProg accs4 amount decimals signersPtr s0 = .ok () s1) :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → x.toNat < hi → s1.mem x = s0.mem x := by
  have hStkLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAccLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  unfold mirrorExecTransfer at hOk
  replace hOk := peel_loadU64 hOk; replace hOk := peel_loadU64 hOk; replace hOk := peel_loadU64 hOk; replace hOk := peel_loadU64 hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨buf, sA, hAl, hOk⟩
  rcases (stackAlloc_ok_iff 344 buf s0 sA).mp hAl with ⟨hBufEq, hsA⟩
  have h344 : ((344 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 344 := by decide
  rw [h344] at hBufEq; subst hsA
  have hBufNat : buf.toNat = s0.stackSp.toNat - 344 := by rw [hBufEq, u64_sub_toNat_noWrap (by have : (344 : UInt64).toNat = 344 := rfl; omega)]; rfl
  have hAdd : ∀ c : UInt64, c.toNat ≤ 344 → (buf + c).toNat = buf.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have h328 : (buf + 328).toNat = buf.toNat + 328 := hAdd 328 (by decide)
  have h40 : (buf + 40).toNat = buf.toNat + 40 := hAdd 40 (by decide)
  have h104 : (buf + 104).toNat = buf.toNat + 104 := hAdd 104 (by decide)
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD1, hD1, hOk⟩; rw [storeU8_ok_iff] at hD1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD2, hD2, hOk⟩; rw [storeU64_ok_iff] at hD2
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD, hD3, hOk⟩; rw [storeU8_ok_iff] at hD3
  have hSDOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sD.mem x = s0.mem x := fun x hx => by
    have hD3p : (buf + 328 + 9).toNat = buf.toNat + 337 := by rw [u64_add_toNat_noWrap (by have : (9 : UInt64).toNat = 9 := rfl; omega), h328]; rfl
    have hD2p : (buf + 328 + 1).toNat = buf.toNat + 329 := by rw [u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega), h328]; rfl
    have hD1p : (buf + 328 + 0).toNat = buf.toNat + 328 := by rw [u64_add_toNat_noWrap (by have : (0 : UInt64).toNat = 0 := rfl; omega), h328]; rfl
    rw [hD3, mem_writeU8_ne _ _ x _ (fun he => by have := congrArg UInt64.toNat he; omega),
        hD2, mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega),
        hD1, mem_writeU8_ne _ _ x _ (fun he => by have := congrArg UInt64.toNat he; omega)]
  have hSDDl : ∀ a : AccountView, ACC_MEM_LO.toNat ≤ a.toNat → a.toNat + 88 ≤ 2 ^ 64 →
      sD.readU64 (a + ABI.accDataLenOffset) = s0.readU64 (a + ABI.accDataLenOffset) := fun a hLo hNW => by
    have h80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; rfl
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hSDOut x (by unfold inSpan at hx; omega)
  have hA0 := hAccs 0 (by simp); have hA1 := hAccs 8 (by simp); have hA2 := hAccs 16 (by simp); have hA3 := hAccs 24 (by simp)
  obtain ⟨sPre, proposedMem, _, _, _, _, _, hPreFrame, _, _, _, _, _, _, _, _, hInfos, _, _, _, _, _, _, hCommit⟩ :=
    cpi_setup_and_invoke4_require_spec buf (buf + 40) (buf + 104) (AccountView.keyPtr tokProg)
      (buf + 328) 10 signersPtr (if signersPtr == 0 then 0 else 1)
      (s0.readU64 (accs4 + 0)) (s0.readU64 (accs4 + 8)) (s0.readU64 (accs4 + 16)) (s0.readU64 (accs4 + 24))
      1 0 0 0 1 0 0 1 (fun rc => rc) sD s1
      (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      ⟨hA0.2.1, by omega⟩ ⟨hA1.2.1, by omega⟩ ⟨hA2.2.1, by omega⟩ ⟨hA3.2.1, by omega⟩ hOk
  intro x hxLo hxHi
  have hPreEq : sPre.mem x = s0.mem x :=
    (hPreFrame x (fun hin => by unfold inSpanNat at hin; omega) (fun hin => by unfold inSpanNat at hin; omega)
      (fun hin => by unfold inSpanNat at hin; omega)).trans (hSDOut x hxLo)
  have hI56 : (buf + 104 + 56).toNat = buf.toNat + 160 := by rw [u64_add_toNat_noWrap (by have : (56 : UInt64).toNat = 56 := rfl; omega), h104]; rfl
  have hI112 : (buf + 104 + 112).toNat = buf.toNat + 216 := by rw [u64_add_toNat_noWrap (by have : (112 : UInt64).toNat = 112 := rfl; omega), h104]; rfl
  have hI168 : (buf + 104 + 168).toNat = buf.toNat + 272 := by rw [u64_add_toNat_noWrap (by have : (168 : UInt64).toNat = 168 := rfl; omega), h104]; rfl
  let inv := decodeCpiInvocation sPre.mem buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1) sD.callerProgramId sD.txDataAllocated
  have hCwF : cpiAddrWritable sPre.mem proposedMem inv x = false := by
    unfold cpiAddrWritable; rw [hInfos]
    have h0 := cpiAccountWritable_false_of_below (origMem := sPre.mem) (proposedMem := proposedMem) (inv := inv) (s0 := sD) (infoPtr := buf + 104) (a := s0.readU64 (accs4 + 0)) hxLo hxHi (by omega) hA0.1 (by rw [hSDDl _ hA0.2.1 (by omega)]; exact hA0.2.2)
    have h1 := cpiAccountWritable_false_of_below (origMem := sPre.mem) (proposedMem := proposedMem) (inv := inv) (s0 := sD) (infoPtr := buf + 104 + 56) (a := s0.readU64 (accs4 + 8)) hxLo hxHi (by omega) hA1.1 (by rw [hSDDl _ hA1.2.1 (by omega)]; exact hA1.2.2)
    have h2 := cpiAccountWritable_false_of_below (origMem := sPre.mem) (proposedMem := proposedMem) (inv := inv) (s0 := sD) (infoPtr := buf + 104 + 112) (a := s0.readU64 (accs4 + 16)) hxLo hxHi (by omega) hA2.1 (by rw [hSDDl _ hA2.2.1 (by omega)]; exact hA2.2.2)
    have h3 := cpiAccountWritable_false_of_below (origMem := sPre.mem) (proposedMem := proposedMem) (inv := inv) (s0 := sD) (infoPtr := buf + 104 + 168) (a := s0.readU64 (accs4 + 24)) hxLo hxHi (by omega) hA3.1 (by rw [hSDDl _ hA3.2.1 (by omega)]; exact hA3.2.2)
    simp only [List.any_cons, List.any_nil, Bool.or_false, h0, h1, h2, h3]
  rw [hCommit x, hCwF]; exact hPreEq

private theorem execTransfer_from_buf {tokProg a : Ptr} {source mint dest auth : AccountView}
    {amount : UInt64} {decimals : UInt8} {signersPtr : Ptr} {s0 sP s1 : SvmState} {hi : Nat}
    (hSpLo : 344 < sP.stackSp.toNat) (hSpHi : sP.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sP.mem x = s0.mem x)
    (hR : sP.readU64 (a + 0) = source ∧ sP.readU64 (a + 8) = mint ∧ sP.readU64 (a + 16) = dest ∧ sP.readU64 (a + 24) = auth)
    (hAccs : ∀ acc ∈ [source, mint, dest, auth], hi ≤ acc.toNat ∧ ACC_MEM_LO.toNat ≤ acc.toNat ∧
      acc.toNat + 88 + (s0.readU64 (acc + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hExec : mirrorExecTransfer tokProg a amount decimals signersPtr sP = .ok () s1) :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → x.toNat < hi → s1.mem x = s0.mem x := by
  have hSPDl : ∀ acc : AccountView, ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 ≤ 2 ^ 64 →
      sP.readU64 (acc + ABI.accDataLenOffset) = s0.readU64 (acc + ABI.accDataLenOffset) := fun acc hLo hNW => by
    have h80 : (acc + ABI.accDataLenOffset).toNat = acc.toNat + 80 := by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; rfl
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hOut x (by unfold inSpan at hx; omega)
  have hRes := execTransferChecked_preserves_below (s0 := sP) (s1 := s1) (hi := hi) hSpLo hSpHi
    (fun i hiMem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hiMem; rcases hiMem with rfl | rfl | rfl | rfl
      · dsimp only; rw [hR.1]; have h := hAccs source (by simp); rw [hSPDl source h.2.1 (by omega)]; exact h
      · dsimp only; rw [hR.2.1]; have h := hAccs mint (by simp); rw [hSPDl mint h.2.1 (by omega)]; exact h
      · dsimp only; rw [hR.2.2.1]; have h := hAccs dest (by simp); rw [hSPDl dest h.2.1 (by omega)]; exact h
      · dsimp only; rw [hR.2.2.2]; have h := hAccs auth (by simp); rw [hSPDl auth h.2.1 (by omega)]; exact h) hExec
  exact fun x hxLo hxHi => (hRes x hxLo hxHi).trans (hOut x hxLo)

private theorem tokenTransferChecked_preserves_below
    {tokProg source mint dest authority : AccountView} {amount : UInt64} {decimals : UInt8} {s0 s1 : SvmState} {hi : Nat}
    (hSpLo : 376 < s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAccs : ∀ a ∈ [source, mint, dest, authority], hi ≤ a.toNat ∧ ACC_MEM_LO.toNat ≤ a.toNat ∧
      a.toNat + 88 + (s0.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hOk : CPI.tokenTransferChecked tokProg source mint dest authority amount decimals s0 = .ok () s1) :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → x.toNat < hi → s1.mem x = s0.mem x := by
  have hDef : CPI.tokenTransferChecked tokProg source mint dest authority amount decimals s0 =
      (do let a ← stackAlloc 32; storeU64 a 0 source; storeU64 a 8 mint; storeU64 a 16 dest; storeU64 a 24 authority
          mirrorExecTransfer tokProg a amount decimals 0) s0 := rfl
  rw [hDef] at hOk
  have hStkLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAccLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  rcases (bind_ok_iff ..).mp hOk with ⟨a, sA, hAl, hOk⟩; rcases (stackAlloc_ok_iff 32 a s0 sA).mp hAl with ⟨hAEq, hsA⟩
  have h32 : ((32 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 32 := by decide
  rw [h32] at hAEq; subst hsA
  have hANat : a.toNat = s0.stackSp.toNat - 32 := by rw [hAEq, u64_sub_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t1, h0, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, t2, h1, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t3, h2, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, sP, h3, hExec⟩
  have hW4 : (do storeU64 a 0 source; storeU64 a 8 mint; storeU64 a 16 dest; storeU64 a 24 authority) { s0 with stackSp := a } = .ok () sP :=
    (bind_ok_iff ..).mpr ⟨(), t1, h0, (bind_ok_iff ..).mpr ⟨(), t2, h1, (bind_ok_iff ..).mpr ⟨(), t3, h2, h3⟩⟩⟩
  obtain ⟨hSpP, hP0, hP8, hP16, hP24, hPOut⟩ := store4_chain (by omega) hW4
  exact execTransfer_from_buf (by rw [hSpP]; show 344 < a.toNat; omega) (by rw [hSpP]; show a.toNat ≤ STACK_MEM_HI.toNat; omega)
    (fun x hx => hPOut x (fun hin => by unfold inSpanNat at hin; omega)) ⟨hP0, hP8, hP16, hP24⟩ hAccs hExec

private theorem tokenTransferCheckedSigned_preserves_below
    {tokProg source mint dest pdaAuthority : AccountView} {amount : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 s1 : SvmState} {hi : Nat}
    (hSpLo : 448 < s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAccs : ∀ a ∈ [source, mint, dest, pdaAuthority], hi ≤ a.toNat ∧ ACC_MEM_LO.toNat ≤ a.toNat ∧
      a.toNat + 88 + (s0.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr bump s0 = .ok () s1) :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → x.toNat < hi → s1.mem x = s0.mem x := by
  have hDef : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr bump s0 =
      (do let a ← stackAlloc 104; storeU64 a 0 source; storeU64 a 8 mint; storeU64 a 16 dest; storeU64 a 24 pdaAuthority
          storeU32 (a + 32) 0 tagU32; storeU8 (a + 32) 4 bump
          storeU64 (a + 40) 0 (a + 32); storeU64 (a + 40) 8 4; storeU64 (a + 40) 16 keySeedPtr
          storeU64 (a + 40) 24 32; storeU64 (a + 40) 32 (a + 32 + 4); storeU64 (a + 40) 40 1
          storeU64 (a + 88) 0 (a + 40); storeU64 (a + 88) 8 3
          mirrorExecTransfer tokProg a amount decimals (a + 88)) s0 := rfl
  rw [hDef] at hOk
  have hStkLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAccLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  rcases (bind_ok_iff ..).mp hOk with ⟨a, sA, hAl, hOk⟩; rcases (stackAlloc_ok_iff 104 a s0 sA).mp hAl with ⟨hAEq, hsA⟩
  have h104 : ((104 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 104 := by decide
  rw [h104] at hAEq; subst hsA
  have hANat : a.toNat = s0.stackSp.toNat - 104 := by rw [hAEq, u64_sub_toNat_noWrap (by have : (104 : UInt64).toNat = 104 := rfl; omega)]; rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t1, h0, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, t2, h1, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t3, h2, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, sA0, h3, hOk⟩
  have hW4 : (do storeU64 a 0 source; storeU64 a 8 mint; storeU64 a 16 dest; storeU64 a 24 pdaAuthority) { s0 with stackSp := a } = .ok () sA0 :=
    (bind_ok_iff ..).mpr ⟨(), t1, h0, (bind_ok_iff ..).mpr ⟨(), t2, h1, (bind_ok_iff ..).mpr ⟨(), t3, h2, h3⟩⟩⟩
  obtain ⟨hSpA0, hA0, hA8, hA16, hA24, hA0Out⟩ := store4_chain (by omega) hW4
  have hAdd : ∀ c : UInt64, c.toNat ≤ 104 → (a + c).toNat = a.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have h32 : (a + 32).toNat = a.toNat + 32 := hAdd 32 (by decide)
  have h40 : (a + 40).toNat = a.toNat + 40 := hAdd 40 (by decide)
  have h88 : (a + 88).toNat = a.toNat + 88 := hAdd 88 (by decide)
  have hStep : ∀ {st1 st2 : SvmState} {m : SolanaM Unit}, SafeStep (inSpanNat (a + 32) 72) 0 m →
      st1.stackSp = a → m st1 = .ok () st2 → st2.stackSp = a ∧ ∀ x, ¬ inSpanNat (a + 32) 72 x → st2.mem x = st1.mem x :=
    fun {st1 st2 _} hS hSp hM => by
      have ⟨_, _, hL, hH, hF⟩ := hS st1 () st2 defaultCpiHandler (by rw [hSp]; omega) (by rw [hSp]; omega) hM
      exact ⟨UInt64.toNat_inj.mp (by rw [hSp] at hL hH; omega), hF⟩
  have hIn40 : ∀ x, inSpanNat (a + 40) 48 x → inSpanNat (a + 32) 72 x := fun x hx => by unfold inSpanNat at hx ⊢; omega
  have hIn88 : ∀ x, inSpanNat (a + 88) 16 x → inSpanNat (a + 32) 72 x := fun x hx => by unfold inSpanNat at hx ⊢; omega
  rcases (bind_ok_iff ..).mp hOk with ⟨_, u1, hu1, hOk⟩; have ⟨hSp1, hM1⟩ := hStep (safe_store32_span (by omega) (by decide) (fun _ h => h)) hSpA0 hu1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, u2, hu2, hOk⟩; have ⟨hSp2, hM2⟩ := hStep (safe_store8_span (by omega) (by decide) (fun _ h => h)) hSp1 hu2
  rcases (bind_ok_iff ..).mp hOk with ⟨_, u3, hu3, hOk⟩; have ⟨hSp3, hM3⟩ := hStep (safe_store64_span (by omega) (by decide) hIn40) hSp2 hu3
  rcases (bind_ok_iff ..).mp hOk with ⟨_, u4, hu4, hOk⟩; have ⟨hSp4, hM4⟩ := hStep (safe_store64_span (by omega) (by decide) hIn40) hSp3 hu4
  rcases (bind_ok_iff ..).mp hOk with ⟨_, u5, hu5, hOk⟩; have ⟨hSp5, hM5⟩ := hStep (safe_store64_span (by omega) (by decide) hIn40) hSp4 hu5
  rcases (bind_ok_iff ..).mp hOk with ⟨_, u6, hu6, hOk⟩; have ⟨hSp6, hM6⟩ := hStep (safe_store64_span (by omega) (by decide) hIn40) hSp5 hu6
  rcases (bind_ok_iff ..).mp hOk with ⟨_, u7, hu7, hOk⟩; have ⟨hSp7, hM7⟩ := hStep (safe_store64_span (by omega) (by decide) hIn40) hSp6 hu7
  rcases (bind_ok_iff ..).mp hOk with ⟨_, u8, hu8, hOk⟩; have ⟨hSp8, hM8⟩ := hStep (safe_store64_span (by omega) (by decide) hIn40) hSp7 hu8
  rcases (bind_ok_iff ..).mp hOk with ⟨_, u9, hu9, hOk⟩; have ⟨hSp9, hM9⟩ := hStep (safe_store64_span (by omega) (by decide) hIn88) hSp8 hu9
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sP, hu10, hExec⟩; have ⟨hSpP, hM10⟩ := hStep (safe_store64_span (by omega) (by decide) hIn88) hSp9 hu10
  have hPOutTail : ∀ x, ¬ inSpanNat (a + 32) 72 x → sP.mem x = sA0.mem x := fun x hx =>
    (hM10 x hx).trans <| (hM9 x hx).trans <| (hM8 x hx).trans <| (hM7 x hx).trans <| (hM6 x hx).trans <|
    (hM5 x hx).trans <| (hM4 x hx).trans <| (hM3 x hx).trans <| (hM2 x hx).trans (hM1 x hx)
  have hEq32 : ∀ c : UInt64, c.toNat + 8 ≤ 32 → sP.readU64 (a + c) = sA0.readU64 (a + c) := fun c hc =>
    readU64_eq_of_memEqRange (by rw [hAdd c (by omega)]; omega) fun x hx =>
      hPOutTail x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; rw [hAdd c (by omega)] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  exact execTransfer_from_buf (by rw [hSpP]; omega) (by rw [hSpP]; omega)
    (fun x hx => (hPOutTail x (fun hin => by unfold inSpanNat at hin; omega)).trans (hA0Out x (fun hin => by unfold inSpanNat at hin; omega)))
    ⟨(hEq32 0 (by decide)).trans hA0, (hEq32 8 (by decide)).trans hA8, (hEq32 16 (by decide)).trans hA16, (hEq32 24 (by decide)).trans hA24⟩
    hAccs hExec

private theorem accOffsetNat_add_stride_le_of_lt :
    ∀ (specs : List SerializedAccSpec) (i j : Nat) (hi : i < specs.length),
      i < j → accOffsetNat specs i + (specs[i]'hi).stride.toNat ≤ accOffsetNat specs j
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ + 1, _, _ => by simp only [accOffsetNat, Nat.zero_add, List.getElem_cons_zero]; omega
  | _ :: rest, i + 1, j + 1, hi, hlt => by
    have ih := accOffsetNat_add_stride_le_of_lt rest i j (by simpa using hi) (Nat.lt_of_succ_lt_succ hlt)
    simp only [accOffsetNat, List.getElem_cons_succ]; omega

private theorem marshal_slot_geom {percProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs : SvmState}
    (hM : marshalCpiCalleeState percProgId mem inv = some cs) {k : Nat} (hk : k < inv.infos.length) :
    let specs := cpiCalleeAccSpecs mem inv
    let a := accPtr ACC_MEM_LO specs k; let dl := (inv.infos[k]'hk).dataLen
    ACC_MEM_LO.toNat ≤ a.toNat ∧ cs.readU64 (a + ABI.accDataLenOffset) = dl ∧
    a.toNat + 88 + dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ a.toNat + (specs[k]'(by rw [cpiCalleeAccSpecs_length]; exact hk)).stride.toNat ∧
    a.toNat + (specs[k]'(by rw [cpiCalleeAccSpecs_length]; exact hk)).stride.toNat < 2 ^ 64 ∧
    (∀ k' : Nat, k < k' → k' < inv.infos.length →
      a.toNat + (specs[k]'(by rw [cpiCalleeAccSpecs_length]; exact hk)).stride.toNat ≤ (accPtr ACC_MEM_LO specs k').toNat) := by
  obtain ⟨hB, _, _, _, _, _⟩ := marshalCpiCalleeState_fields hM
  have hv := marshalCpiCalleeState_valid_input hM
  have hk' : k < (cpiCalleeAccSpecs mem inv).length := by rw [cpiCalleeAccSpecs_length]; exact hk
  have hSpecEq := cpiCalleeAccSpecs_getElem mem inv hk; have hPk := hv.accPtr_toNat (Nat.le_of_lt hk')
  have hStrBd := accStride_bounds (inv.infos[k]'hk).dataLen (hB.2.1 (inv.infos[k]'hk) (List.getElem_mem hk))
  have hTot := accOffsetNat_add_stride_le_total hk'; have hNoWrap := hB.2.2
  have hSlot := hv.slotsValid k hk'; rw [hSpecEq] at hSlot
  have hDlEq : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accDataLenOffset) = (inv.infos[k]'hk).dataLen := by
    unfold ValidAccSlot at hSlot; simpa [cpiCalleeAccSpec] using hSlot.2.2.2.2.2.2.2.1
  have hStrEq : ((cpiCalleeAccSpecs mem inv)[k]'hk').stride = ((inv.infos[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by rw [hSpecEq]; rfl
  have hMpi1 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl; have hMpi2 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  refine ⟨by omega, hDlEq, by rw [hStrEq]; omega, by omega, fun k' hlt hk'i => ?_⟩
  have hPk' := hv.accPtr_toNat (Nat.le_of_lt (by rw [cpiCalleeAccSpecs_length]; exact hk'i))
  have hMono := accOffsetNat_add_stride_le_of_lt (cpiCalleeAccSpecs mem inv) k k' hk' hlt; omega

private theorem memReadU64_eq_of_8b {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64}
    (hb : ∀ i : Nat, i < 8 → m1 (p1 + UInt64.ofNat i) = m2 (p2 + UInt64.ofNat i)) : memReadU64 m1 p1 = memReadU64 m2 p2 := by
  have h0 : m1 p1 = m2 p2 := by simpa [u64_add_0] using hb 0 (by decide)
  have h1 : m1 (p1 + 1) = m2 (p2 + 1) := hb 1 (by decide)
  have h2 : m1 (p1 + 2) = m2 (p2 + 2) := hb 2 (by decide)
  have h3 : m1 (p1 + 3) = m2 (p2 + 3) := hb 3 (by decide)
  have h4 : m1 (p1 + 4) = m2 (p2 + 4) := hb 4 (by decide)
  have h5 : m1 (p1 + 4 + 1) = m2 (p2 + 4 + 1) := by rw [u64_add_assoc, u64_add_assoc]; exact hb 5 (by decide)
  have h6 : m1 (p1 + 4 + 2) = m2 (p2 + 4 + 2) := by rw [u64_add_assoc, u64_add_assoc]; exact hb 6 (by decide)
  have h7 : m1 (p1 + 4 + 3) = m2 (p2 + 4 + 3) := by rw [u64_add_assoc, u64_add_assoc]; exact hb 7 (by decide)
  unfold memReadU64 memReadU32; rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem marshal_ix_u64_at1 {percProgId : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation} {cs : SvmState}
    (hM : marshalCpiCalleeState percProgId mem inv = some cs) (hLen : inv.dataLen = 9) :
    cs.readU64 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1) = memReadU64 mem (inv.dataPtr + 1) := by
  rw [← memReadU64_eq_readU64]; apply memReadU64_eq_of_8b; intro i hi
  rw [u64_add_assoc (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8) 1, u64_add_assoc inv.dataPtr 1]
  rw [show (1 : UInt64) + UInt64.ofNat i = UInt64.ofNat (1 + i) from UInt64.toNat_inj.mp (by
    rw [u64_add_ofNat_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; rfl)]
  exact marshalCpiCalleeState_ix_byte hM (off := 1 + i) (by rw [hLen]; change 1 + i < (9 : UInt64).toNat; have : (9 : UInt64).toNat = 9 := rfl; omega)

private theorem marshal_data_u64_free {percProgId : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation} {cs : SvmState}
    (hM : marshalCpiCalleeState percProgId mem inv = some cs) {k : Nat} (hk : k < inv.infos.length) {off : UInt64}
    (hoff : off.toNat + 8 ≤ (inv.infos[k]'hk).dataLen.toNat) :
    cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) + off) = memReadU64 mem ((inv.infos[k]'hk).dataPtr + off) := by
  rw [← memReadU64_eq_readU64]; apply memReadU64_eq_of_8b; intro i hi; rw [u64_add_assoc, u64_add_assoc]
  rw [show off + UInt64.ofNat i = UInt64.ofNat (off.toNat + i) from UInt64.toNat_inj.mp (by
    have := (inv.infos[k]'hk).dataLen.toNat_lt; rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])]
  exact marshalCpiCalleeState_data_byte hM hk (by omega)

private theorem pureM_core_checks :
    (∀ a, PureM (Program.requireSigner a)) ∧ (∀ a, PureM (Program.requireWritable a)) ∧
    (∀ a b e, PureM (Program.requireKeyEq a b e)) ∧ (∀ a b e, PureM (Program.requireKeyNe a b e)) ∧
    (∀ p, PureM (Program.pubkeyIsZero p)) ∧ (∀ d m v t, PureM (Program.checkDexVaultAndMint d m v t)) := by
  have hB : ∀ {α β} {m : SolanaM α} {f : α → SolanaM β}, PureM m → (∀ a, PureM (f a)) → PureM (m >>= f) :=
    fun hm hf s _ s' h' => by rcases (bind_ok_iff ..).mp h' with ⟨v, _, h1, h2⟩; rw [hf v _ _ _ h2, hm _ _ _ h1]
  have hR8 : ∀ p, PureM (rawLoadU8 p) := fun p _ _ _ h => ((rawLoadU8_ok_iff ..).mp h).2
  have hL64 : ∀ p o, PureM (loadU64 p o) := fun p o _ _ _ h => ((loadU64_ok_iff ..).mp h).2
  have hRq : ∀ c e, PureM (SolanaM.require c e) := fun c e _ _ _ h => ((require_ok_iff ..).mp h).2
  have hPkEq : ∀ a b, PureM (pubkeyEq a b) := fun a b _ _ _ h => ((pubkeyEq_ok_iff ..).mp h).2
  have hKEq : ∀ a b e, PureM (Program.requireKeyEq a b e) := fun a b e => by unfold Program.requireKeyEq; exact hB (hPkEq a b) fun _ => hRq _ _
  have hKNe : ∀ a b e, PureM (Program.requireKeyNe a b e) := fun a b e => by unfold Program.requireKeyNe; exact hB (hPkEq a b) fun _ => hRq _ _
  have hZ : ∀ p, PureM (Program.pubkeyIsZero p) := fun p => by
    unfold Program.pubkeyIsZero; exact hB (hL64 p 0) fun _ => hB (hL64 p 8) fun _ => hB (hL64 p 16) fun _ => hB (hL64 p 24) fun _ _ _ _ h => ((pure_ok_iff ..).mp h).2
  have hTok : ∀ t, PureM (Program.checkTokenProg t) := fun t => by
    unfold Program.checkTokenProg; exact hB (hL64 _ _) fun _ => hB (hRq _ _) fun _ => hB (hL64 _ _) fun _ => hB (hRq _ _) fun _ =>
      hB (hL64 _ _) fun _ => hB (hRq _ _) fun _ => hB (hL64 _ _) fun _ => hRq _ _
  refine ⟨fun a => by unfold Program.requireSigner AccountView.isSigner; exact hB (hB (hR8 _) fun _ _ _ _ h => ((pure_ok_iff ..).mp h).2) fun _ => hRq _ _,
    fun a => by unfold Program.requireWritable AccountView.isWritable; exact hB (hB (hR8 _) fun _ _ _ _ h => ((pure_ok_iff ..).mp h).2) fun _ => hRq _ _,
    hKEq, hKNe, hZ, fun d m v t => by
      unfold Program.checkDexVaultAndMint
      exact hB (hR8 _) fun _ => hB (hRq _ _) fun _ => hB (hR8 _) fun _ => hB (hRq _ _) fun _ =>
        hB (hR8 _) fun _ => hB (hRq _ _) fun _ => hB (hTok t) fun _ => hB (hKEq _ _ _) fun _ => hKEq _ _ _⟩

private theorem checkOwnedMagic_elim {acc : AccountView} {progId exactLen : UInt64} {magic : UInt32} {s s' : SvmState}
    (h : Program.checkOwnedMagic acc progId exactLen magic s = .ok () s') :
    accOwner s acc = readPubkey s progId ∧ s.readU64 (acc + ABI.accDataLenOffset) = exactLen ∧
    s.readU32 (AccountView.dataPtr acc + 0) = magic ∧ s' = s := by
  unfold Program.checkOwnedMagic Program.requireKeyEq AccountView.dataLen at h
  rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, s1, hOwnStep, hA⟩
  rcases (bind_ok_iff ..).mp hOwnStep with ⟨b, s0, hEq, hReqO⟩
  rcases (pubkeyEq_ok_iff ..).mp hEq with ⟨hb, hs0⟩; subst hb; subst hs0
  rcases (require_ok_iff ..).mp hReqO with ⟨hOwnB, hs1⟩; subst hs1
  rcases (bind_ok_iff ..).mp hA with ⟨vL, s2, hL64, hB⟩
  rcases (rawLoadU64_ok_iff ..).mp hL64 with ⟨hvL, hs2⟩; subst hvL; subst hs2
  have ⟨hLen, hC⟩ := peel_req hB
  rcases (bind_ok_iff ..).mp hC with ⟨vM, s3, hL32, hD⟩
  rcases (loadU32_ok_iff ..).mp hL32 with ⟨hvM, hs3⟩; subst hvM; subst hs3
  rcases (require_ok_iff ..).mp hD with ⟨hMag, hs'⟩
  exact ⟨of_decide_eq_true hOwnB, beq_iff_eq.mp hLen, beq_iff_eq.mp hMag, hs'⟩

private theorem addU64At_op {base off delta : UInt64} {s s' : SvmState} (h : Program.addU64At base off delta s = .ok () s') :
    (s.readU64 (base + off)).toNat + delta.toNat < 2 ^ 64 ∧ s'.stackSp = s.stackSp ∧
    s'.readU64 (base + off) = s.readU64 (base + off) + delta ∧
    ((base + off).toNat + 8 ≤ 2 ^ 64 → ∀ x, ¬ inSpan (base + off) 8 x → s'.mem x = s.mem x) := by
  unfold Program.addU64At at h; replace h := peel_loadU64 h
  rcases (bind_ok_iff ..).mp h with ⟨_, _, hAdd, hS⟩
  rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨hNW, rfl, _, rfl⟩
  rw [storeU64_ok_iff] at hS
  exact ⟨hNW, by rw [hS]; rfl, by rw [hS]; exact SvmState.readU64_writeU64_same _ _ _,
    fun hP x hx => by rw [hS]; exact mem_writeU64_outside_span _ _ x _ hP hx⟩

private theorem subU64At_op {base off delta : UInt64} {s s' : SvmState} (h : Program.subU64At base off delta s = .ok () s') :
    delta.toNat ≤ (s.readU64 (base + off)).toNat ∧ s'.stackSp = s.stackSp ∧
    s'.readU64 (base + off) = s.readU64 (base + off) - delta ∧
    ((base + off).toNat + 8 ≤ 2 ^ 64 → ∀ x, ¬ inSpan (base + off) 8 x → s'.mem x = s.mem x) := by
  unfold Program.subU64At at h; replace h := peel_loadU64 h
  rcases (bind_ok_iff ..).mp h with ⟨_, _, hSub, hS⟩
  rcases MathSpecs.checkedSub64_exact_spec _ _ _ _ _ _ hSub with ⟨hLe, rfl, _, rfl⟩
  rw [storeU64_ok_iff] at hS
  exact ⟨hLe, by rw [hS]; rfl, by rw [hS]; exact SvmState.readU64_writeU64_same _ _ _,
    fun hP x hx => by rw [hS]; exact mem_writeU64_outside_span _ _ x _ hP hx⟩

private theorem dispatch_at_op {percProgId : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs cs' : SvmState} {op : UInt8} (hM : marshalCpiCalleeState percProgId mem inv = some cs)
    (hv : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen)
    (hLen : inv.dataLen = 9) (hOp : mem inv.dataPtr = op) (hRun : Percolator.Program.dispatch ACC_MEM_LO cs = .ok () cs') :
    (op = IxOp.depositInsurance → Percolator.Program.handleDepositInsurance ACC_MEM_LO cs = .ok () cs') ∧
    (op = IxOp.withdrawInsurance → Percolator.Program.handleWithdrawInsurance ACC_MEM_LO cs = .ok () cs') := by
  unfold Percolator.Program.dispatch at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨⟨_, _, _, _⟩, _, hP, hRun⟩; rw [hv.parseIxOnly_valid] at hP; cases hP; dsimp only at hRun
  have ⟨_, hRun⟩ := peel_req hRun; replace hRun := peel_loadU8 hRun
  have hOpEq : cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 0) = op := by
    change cs.mem _ = op; simpa [u64_add_0, hOp] using marshalCpiCalleeState_ix_byte hM (off := 0) (by rw [hLen]; decide)
  rw [hOpEq] at hRun
  exact ⟨fun h8 => by subst h8; simpa [IxOp.initDex, IxOp.createMarket, IxOp.updateOracle, IxOp.initPortfolio, IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance] using hRun,
    fun h9 => by subst h9; simpa [IxOp.initDex, IxOp.createMarket, IxOp.updateOracle, IxOp.initPortfolio, IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance, IxOp.withdrawInsurance] using hRun⟩

private theorem writeback_mkt1_fields
    {percProgId : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation} {cs cs' : SvmState} {mktInfo : CpiAccountInfo}
    (hM : marshalCpiCalleeState percProgId mem inv = some cs) (h1 : 1 < inv.infos.length) (hMkt : inv.infos[1]'h1 = mktInfo)
    (hW : cpiMetaAllowsWrite mem inv mktInfo = true) (hOwn : memEq32 mem mktInfo.ownerPtr inv.progKeyPtr = true)
    (hDL : mktInfo.dataLen = MktOff.size) (hNonOv : cpiMkt1NonOverlapping mem inv) :
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)
    let pm := commitCpiCalleeWritable mem inv cs'
    memReadU64 pm (mktInfo.dataPtr + MktOff.insurance) = cs'.readU64 (mData + MktOff.insurance) ∧
    memReadU64 pm (mktInfo.dataPtr + MktOff.insFronted) = cs'.readU64 (mData + MktOff.insFronted) ∧
    pm (mktInfo.dataPtr + MktOff.status) = cs'.mem (mData + MktOff.status) := by
  have hAt1 : inv.infos[1]? = some mktInfo := by rw [List.getElem?_eq_getElem h1, hMkt]
  unfold cpiMkt1NonOverlapping at hNonOv; rw [hAt1] at hNonOv; rcases hNonOv with ⟨hNW, hSelfLamD, hLaterD⟩
  have hG1 := marshal_slot_geom hM h1
  have hMDataNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)).toNat + MktOff.size.toNat ≤ 2 ^ 64 := by
    have h88 : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)).toNat = (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat + 88 := by
      change (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + 88).toNat = _; rw [u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
    rw [hMkt, hDL] at hG1; omega
  have hNotSpan : ∀ {p : UInt64} {l k : Nat}, k < mktInfo.dataLen.toNat → spanNatDisj p l mktInfo.dataPtr mktInfo.dataLen.toNat →
      ¬ inSpanNat p l (mktInfo.dataPtr + UInt64.ofNat k) := fun {p l k} hk hD hin => by
    have hAdd := u64_add_ofNat_toNat_noWrap (a := mktInfo.dataPtr) (k := k) (by omega)
    unfold inSpanNat at hin; unfold spanNatDisj at hD; rw [hAdd] at hin; rcases hD with h | h <;> omega
  have hSelfNotLam : ∀ k : Nat, k < mktInfo.dataLen.toNat → ¬ inSpan mktInfo.lamportsPtr 8 (mktInfo.dataPtr + UInt64.ofNat k) :=
    fun k hk hin => hNotSpan hk hSelfLamD ⟨hin.1, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩
  have hLaterNot : ∀ (j : Nat) (hj : j < inv.infos.length), 1 < j → cpiMetaAllowsWrite mem inv (inv.infos[j]'hj) = true →
      ∀ k : Nat, k < mktInfo.dataLen.toNat → ¬ inSpan (inv.infos[j]'hj).lamportsPtr 8 (mktInfo.dataPtr + UInt64.ofNat k) ∧
        (memEq32 mem (inv.infos[j]'hj).ownerPtr inv.progKeyPtr = true → ¬ inSpanNat (inv.infos[j]'hj).dataPtr (inv.infos[j]'hj).dataLen.toNat (mktInfo.dataPtr + UInt64.ofNat k)) :=
    fun j hj hlt hWJ k hk => ⟨fun hin => hNotSpan hk (hLaterD j hj hlt hWJ).1 ⟨hin.1, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩,
      fun hOJ => hNotSpan hk ((hLaterD j hj hlt hWJ).2 hOJ)⟩
  have hU64 : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
      memReadU64 (commitCpiCalleeWritable mem inv cs') (mktInfo.dataPtr + off) = cs'.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + off) := fun off hoff => by
    have hOffEq : UInt64.ofNat off.toNat = off := UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt off.toNat_lt])
    simpa [hMkt, hOffEq] using commitCpiCalleeWritable_data_u64 mem inv cs' h1 off.toNat
      (by rw [hMkt]; exact hW) (by rw [hMkt]; exact hOwn) (by rw [hMkt]; exact hNW) (by omega) (by rw [hMkt, hDL]; exact hoff)
      (fun k hk => by rw [hMkt]; exact hSelfNotLam (off.toNat + k) (by rw [hDL]; omega))
      (fun j hj hlt hWJ k hk => by rw [hMkt]; exact hLaterNot j hj hlt hWJ (off.toNat + k) (by rw [hDL]; omega))
  refine ⟨hU64 MktOff.insurance (by decide), hU64 MktOff.insFronted (by decide), ?_⟩
  simpa [hMkt, show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl] using
    commitCpiCalleeWritable_data_byte mem inv cs' h1 MktOff.status.toNat
      (by rw [hMkt]; exact hW) (by rw [hMkt]; exact hOwn) (by rw [hMkt]; exact hNW) (by rw [hMkt, hDL]; decide)
      (by rw [hMkt]; exact hSelfNotLam MktOff.status.toNat (by rw [hDL]; decide))
      (fun j hj hlt hWJ => by rw [hMkt]; exact hLaterNot j hj hlt hWJ MktOff.status.toNat (by rw [hDL]; decide))

private theorem mkt_meta_from_callee {percProgId : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation} {cs : SvmState} {mktInfo : CpiAccountInfo}
    (hProg : isProgInv percProgId mem inv) (hM : marshalCpiCalleeState percProgId mem inv = some cs)
    (hv : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen)
    (h1 : 1 < inv.infos.length) (hMkt : inv.infos[1]'h1 = mktInfo)
    (hW : Program.requireWritable (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) cs = .ok () cs)
    (hOwn : accOwner cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) = readPubkey cs (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen))
    (hDL : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + ABI.accDataLenOffset) = MktOff.size) :
    cpiMetaAllowsWrite mem inv mktInfo = true ∧ memEq32 mem mktInfo.ownerPtr inv.progKeyPtr = true ∧ mktInfo.dataLen = MktOff.size := by
  have hMktW : cs.readU8 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + ABI.accIsWritableOffset) ≠ 0 := by
    unfold Program.requireWritable AccountView.isWritable at hW
    simp only [bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff, require_ok_iff] at hW
    rcases hW with ⟨_, _, ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩, hne, _⟩; exact bne_iff_ne.mp hne
  have hSlot := hv.slotsValid 1 (by rw [cpiCalleeAccSpecs_length]; exact h1)
  rw [cpiCalleeAccSpecs_getElem mem inv h1, hMkt] at hSlot
  unfold ValidAccSlot at hSlot; simp only [cpiCalleeAccSpec, Bool.false_eq_true, ↓reduceIte] at hSlot
  have hWTrue : cpiMetaAllowsWrite mem inv mktInfo = true := by
    rw [hSlot.2.2.1] at hMktW; cases hc : cpiMetaAllowsWrite mem inv mktInfo <;> simp [hc] at hMktW; rfl
  have hOwnEq : memReadPubkey mem mktInfo.ownerPtr = percProgId := by
    rw [← hSlot.2.2.2.2.2.1]; exact hOwn.trans (marshalCpiCalleeState_progId hM)
  have hProgEq : memReadPubkey mem inv.progKeyPtr = percProgId := by
    rcases hProg with ⟨h0, h1p, h2p, h3p⟩; rcases percProgId with ⟨w0, w1, w2, w3⟩; unfold memReadPubkey; simp only [h0, h1p, h2p, h3p]
  exact ⟨hWTrue, (memEq32_iff_readPubkey { SvmState.empty with mem := mem } mktInfo.ownerPtr inv.progKeyPtr).mpr (hOwnEq.trans hProgEq.symm), hSlot.2.2.2.2.2.2.2.1.symm.trans hDL⟩

private theorem mkt_fields_of_memEq {sA sB : SvmState} {mData : UInt64}
    (hNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hEq : ∀ x, mData.toNat ≤ x.toNat → x.toNat < mData.toNat + MktOff.size.toNat → sB.mem x = sA.mem x) :
    sB.readU64 (mData + MktOff.insurance) = sA.readU64 (mData + MktOff.insurance) ∧
    sB.readU64 (mData + MktOff.insFronted) = sA.readU64 (mData + MktOff.insFronted) ∧
    sB.mem (mData + MktOff.status) = sA.mem (mData + MktOff.status) := by
  have hSz : MktOff.size.toNat = 464 := rfl
  have hI : (mData + MktOff.insurance).toNat = mData.toNat + 184 := by rw [u64_add_toNat_noWrap (by have : MktOff.insurance.toNat = 184 := rfl; omega)]; rfl
  have hF : (mData + MktOff.insFronted).toNat = mData.toNat + 360 := by rw [u64_add_toNat_noWrap (by have : MktOff.insFronted.toNat = 360 := rfl; omega)]; rfl
  have hS : (mData + MktOff.status).toNat = mData.toNat + 4 := by rw [u64_add_toNat_noWrap (by have : MktOff.status.toNat = 4 := rfl; omega)]; rfl
  exact ⟨readU64_eq_of_memEqRange (by omega) fun x hx => hEq x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega),
    readU64_eq_of_memEqRange (by omega) fun x hx => hEq x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega),
    hEq _ (by omega) (by omega)⟩

private theorem mkt_ins_step_pres {sA sB : SvmState} {mData : UInt64}
    (hNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hOut : (mData + MktOff.insurance).toNat + 8 ≤ 2 ^ 64 → ∀ x, ¬ inSpan (mData + MktOff.insurance) 8 x → sB.mem x = sA.mem x) :
    sB.readU64 (mData + MktOff.insFronted) = sA.readU64 (mData + MktOff.insFronted) ∧
    sB.mem (mData + MktOff.status) = sA.mem (mData + MktOff.status) := by
  have hSz : MktOff.size.toNat = 464 := rfl
  have hI : (mData + MktOff.insurance).toNat = mData.toNat + 184 := by rw [u64_add_toNat_noWrap (by have : MktOff.insurance.toNat = 184 := rfl; omega)]; rfl
  have hF : (mData + MktOff.insFronted).toNat = mData.toNat + 360 := by rw [u64_add_toNat_noWrap (by have : MktOff.insFronted.toNat = 360 := rfl; omega)]; rfl
  have hS : (mData + MktOff.status).toNat = mData.toNat + 4 := by rw [u64_add_toNat_noWrap (by have : MktOff.status.toNat = 4 := rfl; omega)]; rfl
  exact ⟨readU64_eq_of_memEqRange (by omega) fun x hx => hOut (by omega) x (fun hin => by unfold inSpan at hx hin; have : (8 : UInt64).toNat = 8 := rfl; omega),
    hOut (by omega) _ (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)⟩

private theorem dex_two_ops_pres_ge1 {percProgId : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs sM sD1 sD2 : SvmState} (hM : marshalCpiCalleeState percProgId mem inv = some cs)
    (h1 : 1 < inv.infos.length) (hDexDL : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0 + ABI.accDataLenOffset) = DexOff.size)
    (hD1Out : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + DexOff.totalInsurance).toNat + 8 ≤ 2 ^ 64 →
      ∀ x, ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + DexOff.totalInsurance) 8 x → sD1.mem x = sM.mem x)
    (hD2Out : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + DexOff.vaultBalance).toNat + 8 ≤ 2 ^ 64 →
      ∀ x, ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + DexOff.vaultBalance) 8 x → sD2.mem x = sD1.mem x) :
    ∀ x, (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat ≤ x.toNat → sD2.mem x = sM.mem x := fun x hx => by
  have hG0 := marshal_slot_geom hM (k := 0) (by omega)
  have hSlot0Le1 := hG0.2.2.2.2 1 (by omega) h1
  have hDexDLN : (inv.infos[0]'(by omega)).dataLen = DexOff.size := hG0.2.1.symm.trans hDexDL
  rw [hDexDLN] at hG0
  have hSz : DexOff.size.toNat = 136 := rfl
  have hDDataNat : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0)).toNat = (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0).toNat + 88 := by
    change (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0 + 88).toNat = _; rw [u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
  have hD1P : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + DexOff.totalInsurance).toNat = (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0).toNat + 88 + 104 := by
    rw [u64_add_toNat_noWrap (by have : DexOff.totalInsurance.toNat = 104 := rfl; omega), hDDataNat]; rfl
  have hD2P : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + DexOff.vaultBalance).toNat = (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0).toNat + 88 + 88 := by
    rw [u64_add_toNat_noWrap (by have : DexOff.vaultBalance.toNat = 88 := rfl; omega), hDDataNat]; rfl
  rw [hD2Out (by omega) x (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega),
      hD1Out (by omega) x (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]

/-- **Proof D Theorem 1 (`coreLinkedCpiHandler_satisfies_CoreInsDepositCpiContract`)**:
    Eliminates the assumed `T11.CoreInsDepositCpiContract` directly from Core's compiled
    `Percolator.Program.dispatch` (`Op 8 DepositInsurance`) via `calleeLinkedProgram_contract_from_spec`! -/
theorem coreLinkedCpiHandler_satisfies_CoreInsDepositCpiContract
    {percProgId : Pubkey} {mem proposedMem : UInt64 → UInt8} {inv : CpiInvocation} {mktInfo : CpiAccountInfo}
    (hOk : coreLinkedCpiHandler percProgId mem inv = (0, proposedMem))
    (hProg : isProgInv percProgId mem inv) (hLen : inv.dataLen = 9) (hOp : mem inv.dataPtr = IxOp.depositInsurance)
    (hMktAt1 : inv.infos[1]? = some mktInfo) (hNonOv : cpiMkt1NonOverlapping mem inv) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let ins := memReadU64 mem (mktInfo.dataPtr + MktOff.insurance)
    ins.toNat + amt.toNat < 2 ^ 64 ∧
    memReadU64 proposedMem (mktInfo.dataPtr + MktOff.insurance) = ins + amt ∧
    memReadU64 proposedMem (mktInfo.dataPtr + MktOff.insFronted) = memReadU64 mem (mktInfo.dataPtr + MktOff.insFronted) ∧
    proposedMem (mktInfo.dataPtr + MktOff.status) = mem (mktInfo.dataPtr + MktOff.status) := by
  let CalleePost : SvmState → SvmState → Prop := fun _ cs' =>
    ∃ (h1 : 1 < inv.infos.length), inv.infos[1]'h1 = mktInfo ∧
      cpiMetaAllowsWrite mem inv mktInfo = true ∧ memEq32 mem mktInfo.ownerPtr inv.progKeyPtr = true ∧ mktInfo.dataLen = MktOff.size ∧
      let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)
      let amt := memReadU64 mem (inv.dataPtr + 1); let ins := memReadU64 mem (mktInfo.dataPtr + MktOff.insurance)
      ins.toNat + amt.toNat < 2 ^ 64 ∧ cs'.readU64 (mData + MktOff.insurance) = ins + amt ∧
      cs'.readU64 (mData + MktOff.insFronted) = memReadU64 mem (mktInfo.dataPtr + MktOff.insFronted) ∧
      cs'.mem (mData + MktOff.status) = mem (mktInfo.dataPtr + MktOff.status)
  refine calleeLinkedProgram_contract_from_spec percProgId Percolator.Program.dispatch defaultCpiHandler
    (fun m i => m = mem ∧ i = inv) CalleePost
    (fun _ pm _ => let amt := memReadU64 mem (inv.dataPtr + 1); let ins := memReadU64 mem (mktInfo.dataPtr + MktOff.insurance)
      ins.toNat + amt.toNat < 2 ^ 64 ∧ memReadU64 pm (mktInfo.dataPtr + MktOff.insurance) = ins + amt ∧
      memReadU64 pm (mktInfo.dataPtr + MktOff.insFronted) = memReadU64 mem (mktInfo.dataPtr + MktOff.insFronted) ∧
      pm (mktInfo.dataPtr + MktOff.status) = mem (mktInfo.dataPtr + MktOff.status))
    (fun m i cs cs' hP ⟨hM0, hI0⟩ hM hv hRun => ?_)
    (fun m i cs cs' _ ⟨hM0, hI0⟩ hM _ ⟨h1, hMkt, hW, hOwn, hDL, hNW, hI, hF, hS⟩ => by
      subst m; subst i; have ⟨hPI, hPF, hPS⟩ := writeback_mkt1_fields (cs' := cs') hM h1 hMkt hW hOwn hDL hNonOv
      exact ⟨hNW, hPI.trans hI, hPF.trans hF, hPS.trans hS⟩)
    hProg ⟨rfl, rfl⟩ hOk
  subst m; subst i
  have hH8 := (dispatch_at_op hM hv hLen hOp hRun).1 rfl; unfold Percolator.Program.handleDepositInsurance at hH8
  rcases (bind_ok_iff ..).mp hH8 with ⟨⟨_, _, _, _, _, _, _, _, _⟩, sP7, hP7, hH8⟩
  obtain ⟨hsP7, h7s, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := hv.parseStrict7_ok hP7
  rw [hsP7] at hH8
  have h7 : 7 ≤ inv.infos.length := by simpa [cpiCalleeAccSpecs_length] using h7s
  have h1 : 1 < inv.infos.length := by omega
  have hMkt : inv.infos[1]'h1 = mktInfo := by rw [List.getElem?_eq_getElem h1] at hMktAt1; cases hMktAt1; rfl
  obtain ⟨hPSig, hPWrt, hPKEq, hPKNe, _, hPDexV⟩ := pureM_core_checks
  have ⟨_, hH8⟩ := peel_req hH8
  obtain ⟨_, _, hH8⟩ := peel_pure (hPSig _) hH8; obtain ⟨_, _, hH8⟩ := peel_pure (hPWrt _) hH8
  obtain ⟨_, hMktWOk, hH8⟩ := peel_pure (hPWrt _) hH8; obtain ⟨_, _, hH8⟩ := peel_pure (hPWrt _) hH8
  obtain ⟨_, _, hH8⟩ := peel_pure (hPWrt _) hH8
  rcases (bind_ok_iff ..).mp hH8 with ⟨_, sD0, hChkD, hH8a⟩; obtain ⟨_, hDexDL, _, hsD0⟩ := checkOwnedMagic_elim hChkD; rw [hsD0] at hH8a
  rcases (bind_ok_iff ..).mp hH8a with ⟨_, sM0, hChkM, hH8b⟩; obtain ⟨hMktOwn, hMktDL, _, hsM0⟩ := checkOwnedMagic_elim hChkM; rw [hsM0] at hH8b
  obtain ⟨_, _, hH8c⟩ := peel_pure (hPKEq _ _ _) hH8b; obtain ⟨_, _, hH8d⟩ := peel_pure (hPDexV _ _ _ _) hH8c
  obtain ⟨_, _, hH8e⟩ := peel_pure (hPKNe _ _ _) hH8d
  have ⟨_, hH8f⟩ := peel_req (peel_loadU8 hH8e); have ⟨_, hH8g⟩ := peel_req (peel_loadU64 hH8f); have hH8h := peel_loadU8 hH8g
  rcases (bind_ok_iff ..).mp hH8h with ⟨_, sT, hTok, hH8i⟩
  rcases (bind_ok_iff ..).mp hH8i with ⟨_, sM, hAddM, hH8j⟩
  rcases (bind_ok_iff ..).mp hH8j with ⟨_, sD1, hAddD1, hAddD2⟩
  obtain ⟨hWTrue, hOwnTrue, hDLTrue⟩ := mkt_meta_from_callee hP hM hv h1 hMkt hMktWOk hMktOwn hMktDL
  have hG1 := marshal_slot_geom hM h1; have hG2 := marshal_slot_geom hM (k := 2) (by omega)
  have hG3 := marshal_slot_geom hM (k := 3) (by omega); have hG4 := marshal_slot_geom hM (k := 4) (by omega); have hG5 := marshal_slot_geom hM (k := 5) (by omega)
  have hSlot1Le2 := hG1.2.2.2.2 2 (by omega) (by omega); have hMktDLN : (inv.infos[1]'h1).dataLen = MktOff.size := by rw [hMkt]; exact hDLTrue
  have hSpCs : cs.stackSp = STACK_MEM_HI := (marshalCpiCalleeState_fields hM).2.2.1
  have hTokPres := tokenTransferChecked_preserves_below (hi := (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 2).toNat)
    (by rw [hSpCs]; decide) (by rw [hSpCs]; exact Nat.le_refl _)
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨by have := hG2.2.2.2.2 3 (by omega) (by omega); omega, hG3.1, by rw [hG3.2.1]; omega⟩
      · exact ⟨by have := hG2.2.2.2.2 4 (by omega) (by omega); omega, hG4.1, by rw [hG4.2.1]; omega⟩
      · exact ⟨by have := hG2.2.2.2.2 5 (by omega) (by omega); omega, hG5.1, by rw [hG5.2.1]; omega⟩
      · exact ⟨Nat.le_refl _, hG2.1, by rw [hG2.2.1]; omega⟩) hTok
  have hMDataNat : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)).toNat = (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat + 88 := by
    change (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + 88).toNat = _; rw [u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
  have ⟨hTI, hTF, hTS⟩ := mkt_fields_of_memEq (mData := AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1))
    (sA := cs) (sB := sT) (by rw [hMktDLN] at hG1; omega)
    fun x hLo hHi => hTokPres x (by omega) (by rw [hMktDLN] at hG1; omega)
  have hCsI : cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + MktOff.insurance) = memReadU64 mem (mktInfo.dataPtr + MktOff.insurance) := by rw [← hMkt]; exact marshal_data_u64_free hM h1 (by rw [hMktDLN]; decide)
  have hCsF : cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + MktOff.insFronted) = memReadU64 mem (mktInfo.dataPtr + MktOff.insFronted) := by rw [← hMkt]; exact marshal_data_u64_free hM h1 (by rw [hMktDLN]; decide)
  have hCsS : cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + MktOff.status) = mem (mktInfo.dataPtr + MktOff.status) := by
    simpa [hMkt, show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl] using marshalCpiCalleeState_data_byte hM h1 (off := MktOff.status.toNat) (by rw [hMktDLN]; decide)
  obtain ⟨hAddNW, _, hMI, hMOut⟩ := addU64At_op hAddM
  obtain ⟨_, _, _, hD1Out⟩ := addU64At_op hAddD1; obtain ⟨_, _, _, hD2Out⟩ := addU64At_op hAddD2
  have ⟨hMF, hMS⟩ := mkt_ins_step_pres (by rw [hMktDLN] at hG1; omega) hMOut
  have hDOut := dex_two_ops_pres_ge1 hM h1 hDexDL hD1Out hD2Out
  have ⟨hFI, hFF, hFS⟩ := mkt_fields_of_memEq (mData := AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1))
    (sA := sM) (sB := cs') (by rw [hMktDLN] at hG1; omega) fun x hLo _ => hDOut x (by omega)
  rw [marshal_ix_u64_at1 hM hLen, hTI, hCsI] at hAddNW hMI
  exact ⟨h1, hMkt, hWTrue, hOwnTrue, hDLTrue, hAddNW, hFI.trans hMI, hFF.trans (hMF.trans (hTF.trans hCsF)), hFS.trans (hMS.trans (hTS.trans hCsS))⟩

private theorem handleWithdrawInsurance_peel
    {percProgId : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation} {cs cs' : SvmState}
    (hLen : inv.dataLen = 9) (hOp : mem inv.dataPtr = IxOp.withdrawInsurance)
    (hM : marshalCpiCalleeState percProgId mem inv = some cs)
    (hv : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen)
    (hRun : Percolator.Program.dispatch ACC_MEM_LO cs = .ok () cs') :
    let specs := cpiCalleeAccSpecs mem inv
    let dex := accPtr ACC_MEM_LO specs 0; let mkt := accPtr ACC_MEM_LO specs 1
    let dst := accPtr ACC_MEM_LO specs 3; let mint := accPtr ACC_MEM_LO specs 4
    let vault := accPtr ACC_MEM_LO specs 5; let tok := accPtr ACC_MEM_LO specs 6
    let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
    let pid := afterAccsPtr ACC_MEM_LO specs + 8 + inv.dataLen
    7 ≤ inv.infos.length ∧
    Program.requireWritable mkt cs = .ok () cs ∧
    cs.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
    accOwner cs mkt = readPubkey cs pid ∧
    cs.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
    ∃ sM sD1 sD2 : SvmState,
      Program.subU64At (AccountView.dataPtr mkt) MktOff.insurance amt cs = .ok () sM ∧
      Program.subU64At (AccountView.dataPtr dex) DexOff.totalInsurance amt sM = .ok () sD1 ∧
      Program.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt sD1 = .ok () sD2 ∧
      CPI.tokenTransferCheckedSigned tok vault mint dst vault amt
        (sD2.readU8 (AccountView.dataPtr dex + DexOff.decimals)) TAG_DEX_VAULT
        (AccountView.keyPtr dex) (sD2.readU8 (AccountView.dataPtr dex + DexOff.vaultBump)) sD2 = .ok () cs' := by
  have hH9 := (dispatch_at_op hM hv hLen hOp hRun).2 rfl; unfold Percolator.Program.handleWithdrawInsurance at hH9
  rcases (bind_ok_iff ..).mp hH9 with ⟨⟨_, _, _, _, _, _, _, _, _⟩, sP7, hP7, hH9⟩
  obtain ⟨hsP7, h7s, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := hv.parseStrict7_ok hP7
  rw [hsP7] at hH9
  have h7 : 7 ≤ inv.infos.length := by simpa [cpiCalleeAccSpecs_length] using h7s
  obtain ⟨hPSig, hPWrt, hPKEq, hPKNe, hPZ, hPDexV⟩ := pureM_core_checks
  have ⟨_, hH9⟩ := peel_req hH9
  obtain ⟨_, _, hH9⟩ := peel_pure (hPSig _) hH9; obtain ⟨_, _, hH9⟩ := peel_pure (hPWrt _) hH9
  obtain ⟨_, hMktWOk, hH9⟩ := peel_pure (hPWrt _) hH9; obtain ⟨_, _, hH9⟩ := peel_pure (hPWrt _) hH9
  obtain ⟨_, _, hH9⟩ := peel_pure (hPWrt _) hH9
  rcases (bind_ok_iff ..).mp hH9 with ⟨_, sD0, hChkD, hH9a⟩; obtain ⟨_, hDexDL, _, hsD0⟩ := checkOwnedMagic_elim hChkD; rw [hsD0] at hH9a
  rcases (bind_ok_iff ..).mp hH9a with ⟨_, sM0, hChkM, hH9b⟩; obtain ⟨hMktOwn, hMktDL, _, hsM0⟩ := checkOwnedMagic_elim hChkM; rw [hsM0] at hH9b
  obtain ⟨_, _, hH9c⟩ := peel_pure (hPKEq _ _ _) hH9b
  obtain ⟨_, _, hH9e⟩ := peel_pure (hPZ _) hH9c; have ⟨_, hH9f⟩ := peel_req hH9e
  obtain ⟨_, _, hH9g⟩ := peel_pure (hPKEq _ _ _) hH9f; obtain ⟨_, _, hH9h⟩ := peel_pure (hPDexV _ _ _ _) hH9g
  obtain ⟨_, _, hH9i⟩ := peel_pure (hPKNe _ _ _) hH9h
  have ⟨_, hH9j⟩ := peel_req (peel_loadU64 hH9i); have ⟨_, hH9k⟩ := peel_req (peel_loadU64 hH9j)
  rcases (bind_ok_iff ..).mp hH9k with ⟨_, sM, hSubM, hH9l⟩
  rcases (bind_ok_iff ..).mp hH9l with ⟨_, sD1, hSubD1, hH9m⟩
  rcases (bind_ok_iff ..).mp hH9m with ⟨_, sD2, hSubD2, hH9n⟩
  exact ⟨h7, hMktWOk, hDexDL, hMktOwn, hMktDL, sM, sD1, sD2, hSubM, hSubD1, hSubD2, peel_loadU8 (peel_loadU8 hH9n)⟩

private theorem handleWithdrawInsurance_callee_post
    {percProgId : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation} {mktInfo : CpiAccountInfo} {cs cs' : SvmState}
    (hProg : isProgInv percProgId mem inv) (hLen : inv.dataLen = 9) (hOp : mem inv.dataPtr = IxOp.withdrawInsurance)
    (hMktAt1 : inv.infos[1]? = some mktInfo)
    (hM : marshalCpiCalleeState percProgId mem inv = some cs)
    (hv : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen)
    (hRun : Percolator.Program.dispatch ACC_MEM_LO cs = .ok () cs') :
    ∃ (h1 : 1 < inv.infos.length), inv.infos[1]'h1 = mktInfo ∧
      cpiMetaAllowsWrite mem inv mktInfo = true ∧ memEq32 mem mktInfo.ownerPtr inv.progKeyPtr = true ∧ mktInfo.dataLen = MktOff.size ∧
      let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)
      let amt := memReadU64 mem (inv.dataPtr + 1); let ins := memReadU64 mem (mktInfo.dataPtr + MktOff.insurance)
      amt.toNat ≤ ins.toNat ∧ cs'.readU64 (mData + MktOff.insurance) = ins - amt ∧
      cs'.readU64 (mData + MktOff.insFronted) = memReadU64 mem (mktInfo.dataPtr + MktOff.insFronted) ∧
      cs'.mem (mData + MktOff.status) = mem (mktInfo.dataPtr + MktOff.status) := by
  obtain ⟨h7, hMktWOk, hDexDL, hMktOwn, hMktDL, sM, sD1, sD2, hSubM, hSubD1, hSubD2, hTok⟩ :=
    handleWithdrawInsurance_peel hLen hOp hM hv hRun
  have h1 : 1 < inv.infos.length := by omega
  have hMkt : inv.infos[1]'h1 = mktInfo := by rw [List.getElem?_eq_getElem h1] at hMktAt1; cases hMktAt1; rfl
  obtain ⟨hWTrue, hOwnTrue, hDLTrue⟩ := mkt_meta_from_callee hProg hM hv h1 hMkt hMktWOk hMktOwn hMktDL
  have hG1 := marshal_slot_geom hM h1; have hG2 := marshal_slot_geom hM (k := 2) (by omega)
  have hG3 := marshal_slot_geom hM (k := 3) (by omega); have hG4 := marshal_slot_geom hM (k := 4) (by omega); have hG5 := marshal_slot_geom hM (k := 5) (by omega)
  have hSlot1Le2 := hG1.2.2.2.2 2 (by omega) (by omega); have hMktDLN : (inv.infos[1]'h1).dataLen = MktOff.size := by rw [hMkt]; exact hDLTrue
  have hMDataNat : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)).toNat = (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat + 88 := by
    change (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + 88).toNat = _; rw [u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
  obtain ⟨hSubLe, hSpM, hMI, hMOut⟩ := subU64At_op hSubM
  obtain ⟨_, hSpD1, _, hD1Out⟩ := subU64At_op hSubD1; obtain ⟨_, hSpD2, _, hD2Out⟩ := subU64At_op hSubD2
  have hCsI : cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + MktOff.insurance) = memReadU64 mem (mktInfo.dataPtr + MktOff.insurance) := by rw [← hMkt]; exact marshal_data_u64_free hM h1 (by rw [hMktDLN]; decide)
  have hCsF : cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + MktOff.insFronted) = memReadU64 mem (mktInfo.dataPtr + MktOff.insFronted) := by rw [← hMkt]; exact marshal_data_u64_free hM h1 (by rw [hMktDLN]; decide)
  have hCsS : cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + MktOff.status) = mem (mktInfo.dataPtr + MktOff.status) := by
    simpa [hMkt, show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl] using marshalCpiCalleeState_data_byte hM h1 (off := MktOff.status.toNat) (by rw [hMktDLN]; decide)
  have ⟨hMF, hMS⟩ := mkt_ins_step_pres (by rw [hMktDLN] at hG1; omega) hMOut
  have hD2EqGe1 := dex_two_ops_pres_ge1 hM h1 hDexDL hD1Out hD2Out
  have hD2EqGe2 : ∀ x, (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 2).toNat ≤ x.toNat → sD2.mem x = cs.mem x := fun x hx => by
    rw [hD2EqGe1 x (by omega)]
    have hInsP : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + MktOff.insurance).toNat = (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat + 88 + 184 := by
      rw [u64_add_toNat_noWrap (by rw [hMktDLN] at hG1; have : MktOff.insurance.toNat = 184 := rfl; have : MktOff.size.toNat = 464 := rfl; omega), hMDataNat]; rfl
    exact hMOut (by rw [hMktDLN] at hG1; have : MktOff.size.toNat = 464 := rfl; omega) x (fun hin => by unfold inSpan at hin; rw [hMktDLN] at hG1; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.size.toNat = 464 := rfl; omega)
  have hD2Dl : ∀ k : Nat, 2 ≤ k → (hk : k < inv.infos.length) →
      sD2.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accDataLenOffset) = (inv.infos[k]'hk).dataLen := fun k hk2 hk => by
    have hGk := marshal_slot_geom hM hk
    have hGe2 : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 2).toNat ≤ (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k).toNat := by
      by_cases heq : k = 2; · subst heq; exact Nat.le_refl _
      · have := hG2.2.2.2.2 k (by omega) hk; omega
    have h80 : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; rfl
    rw [readU64_eq_of_memEqRange (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accDataLenOffset) (s1 := sD2) (s2 := cs) (by omega) (fun x hx => hD2EqGe2 x (by unfold inSpan at hx; omega))]; exact hGk.2.1
  have hSpD2All : sD2.stackSp = STACK_MEM_HI := hSpD2.trans (hSpD1.trans (hSpM.trans (marshalCpiCalleeState_fields hM).2.2.1))
  have hTokPres := tokenTransferCheckedSigned_preserves_below (s0 := sD2) (s1 := cs')
    (hi := (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 2).toNat) (by rw [hSpD2All]; decide) (by rw [hSpD2All]; exact Nat.le_refl _)
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨by have := hG2.2.2.2.2 5 (by omega) (by omega); omega, hG5.1, by rw [hD2Dl 5 (by omega) (by omega)]; omega⟩
      · exact ⟨by have := hG2.2.2.2.2 4 (by omega) (by omega); omega, hG4.1, by rw [hD2Dl 4 (by omega) (by omega)]; omega⟩
      · exact ⟨by have := hG2.2.2.2.2 3 (by omega) (by omega); omega, hG3.1, by rw [hD2Dl 3 (by omega) (by omega)]; omega⟩
      · exact ⟨by have := hG2.2.2.2.2 5 (by omega) (by omega); omega, hG5.1, by rw [hD2Dl 5 (by omega) (by omega)]; omega⟩) hTok
  have ⟨hFI, hFF, hFS⟩ := mkt_fields_of_memEq (mData := AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1))
    (sA := sM) (sB := cs') (by rw [hMktDLN] at hG1; omega)
    fun x hLo hHi => (hTokPres x (by omega) (by rw [hMktDLN] at hG1; omega)).trans (hD2EqGe1 x (by omega))
  rw [marshal_ix_u64_at1 hM hLen, hCsI] at hSubLe hMI
  exact ⟨h1, hMkt, hWTrue, hOwnTrue, hDLTrue, hSubLe, hFI.trans hMI, hFF.trans (hMF.trans hCsF), hFS.trans (hMS.trans hCsS)⟩

/-- **Proof D Theorem 2 (`coreLinkedCpiHandler_satisfies_CoreInsWithdrawCpiContract`)**:
    Eliminates the assumed `T11.CoreInsWithdrawCpiContract` directly from Core's compiled
    `Percolator.Program.dispatch` (`Op 9 WithdrawInsurance`) via `calleeLinkedProgram_contract_from_spec`! -/
theorem coreLinkedCpiHandler_satisfies_CoreInsWithdrawCpiContract
    {percProgId : Pubkey} {mem proposedMem : UInt64 → UInt8} {inv : CpiInvocation} {mktInfo : CpiAccountInfo}
    (hOk : coreLinkedCpiHandler percProgId mem inv = (0, proposedMem))
    (hProg : isProgInv percProgId mem inv) (hLen : inv.dataLen = 9) (hOp : mem inv.dataPtr = IxOp.withdrawInsurance)
    (hMktAt1 : inv.infos[1]? = some mktInfo) (hNonOv : cpiMkt1NonOverlapping mem inv) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let ins := memReadU64 mem (mktInfo.dataPtr + MktOff.insurance)
    amt.toNat ≤ ins.toNat ∧
    memReadU64 proposedMem (mktInfo.dataPtr + MktOff.insurance) = ins - amt ∧
    memReadU64 proposedMem (mktInfo.dataPtr + MktOff.insFronted) = memReadU64 mem (mktInfo.dataPtr + MktOff.insFronted) ∧
    proposedMem (mktInfo.dataPtr + MktOff.status) = mem (mktInfo.dataPtr + MktOff.status) := by
  let CalleePost : SvmState → SvmState → Prop := fun _ cs' =>
    ∃ (h1 : 1 < inv.infos.length), inv.infos[1]'h1 = mktInfo ∧
      cpiMetaAllowsWrite mem inv mktInfo = true ∧ memEq32 mem mktInfo.ownerPtr inv.progKeyPtr = true ∧ mktInfo.dataLen = MktOff.size ∧
      let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)
      let amt := memReadU64 mem (inv.dataPtr + 1); let ins := memReadU64 mem (mktInfo.dataPtr + MktOff.insurance)
      amt.toNat ≤ ins.toNat ∧ cs'.readU64 (mData + MktOff.insurance) = ins - amt ∧
      cs'.readU64 (mData + MktOff.insFronted) = memReadU64 mem (mktInfo.dataPtr + MktOff.insFronted) ∧
      cs'.mem (mData + MktOff.status) = mem (mktInfo.dataPtr + MktOff.status)
  exact calleeLinkedProgram_contract_from_spec percProgId Percolator.Program.dispatch defaultCpiHandler
    (fun m i => m = mem ∧ i = inv) CalleePost
    (fun _ pm _ => let amt := memReadU64 mem (inv.dataPtr + 1); let ins := memReadU64 mem (mktInfo.dataPtr + MktOff.insurance)
      amt.toNat ≤ ins.toNat ∧ memReadU64 pm (mktInfo.dataPtr + MktOff.insurance) = ins - amt ∧
      memReadU64 pm (mktInfo.dataPtr + MktOff.insFronted) = memReadU64 mem (mktInfo.dataPtr + MktOff.insFronted) ∧
      pm (mktInfo.dataPtr + MktOff.status) = mem (mktInfo.dataPtr + MktOff.status))
    (fun m i cs cs' hP ⟨hM0, hI0⟩ hM hv hRun => by
      subst m; subst i; exact handleWithdrawInsurance_callee_post hP hLen hOp hMktAt1 hM hv hRun)
    (fun m i cs cs' _ ⟨hM0, hI0⟩ hM _ ⟨h1, hMkt, hW, hOwn, hDL, hLe, hI, hF, hS⟩ => by
      subst m; subst i; have ⟨hPI, hPF, hPS⟩ := writeback_mkt1_fields (cs' := cs') hM h1 hMkt hW hOwn hDL hNonOv
      exact ⟨hLe, hPI.trans hI, hPF.trans hF, hPS.trans hS⟩)
    hProg ⟨rfl, rfl⟩ hOk

/-! ===========================================================================
    SECTION 3: ZERO-ASSUMPTION `InsuranceModule` DEPOSIT & WITHDRAW SPECS
    =========================================================================== -/

/-- Agave non-overlapping caller account layout for callee-linked `InsuranceModule.handleDeposit`. -/
def InsDepositCalleeLayoutOk (s : SvmState)
    (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView) : Prop :=
  InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg ∧
  (∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg], ACC_MEM_LO.toNat ≤ a.toNat) ∧
  (∀ a ∈ [owner, srcTok, mint, vaultPda, tokProg],
    accSlotDisjointFrom s a (AccountView.dataPtr mkt) (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)

/-- Agave non-overlapping caller account layout for callee-linked `InsuranceModule.handleWithdraw`. -/
def InsWithdrawCalleeLayoutOk (s : SvmState)
    (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView) : Prop :=
  InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg ∧
  (∀ a ∈ [dex, mkt, pool, destTok, mint, vaultPda, tokProg], ACC_MEM_LO.toNat ≤ a.toNat) ∧
  (∀ a ∈ [pool, destTok, mint, vaultPda, tokProg],
    accSlotDisjointFrom s a (AccountView.dataPtr mkt) (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)

private noncomputable def agaveGuardedCpiHandler (percProgId : Pubkey) : VerifyCpiHandler :=
  fun mem inv => open Classical in
    if cpiMkt1NonOverlapping mem inv then coreLinkedCpiHandler percProgId mem inv else (1, mem)

private theorem agaveGuardedCpiHandler_CoreInsDeposit (percProgId : Pubkey) :
    CoreInsDepositCpiContract percProgId (agaveGuardedCpiHandler percProgId) := by
  intro mem pm inv mktInfo hOk hProg hLen hOp hAt1 _; unfold agaveGuardedCpiHandler at hOk
  by_cases hNO : cpiMkt1NonOverlapping mem inv
  · simp only [hNO, ↓reduceIte] at hOk; exact coreLinkedCpiHandler_satisfies_CoreInsDepositCpiContract hOk hProg hLen hOp hAt1 hNO
  · simp only [hNO, ↓reduceIte] at hOk; cases hOk

private theorem agaveGuardedCpiHandler_CoreInsWithdraw (percProgId : Pubkey) :
    CoreInsWithdrawCpiContract percProgId (agaveGuardedCpiHandler percProgId) := by
  intro mem pm inv mktInfo hOk hProg hLen hOp hAt1 _; unfold agaveGuardedCpiHandler at hOk
  by_cases hNO : cpiMkt1NonOverlapping mem inv
  · simp only [hNO, ↓reduceIte] at hOk; exact coreLinkedCpiHandler_satisfies_CoreInsWithdrawCpiContract hOk hProg hLen hOp hAt1 hNO
  · simp only [hNO, ↓reduceIte] at hOk; cases hOk

private theorem safe_prims (W : UInt64 → Prop) :
    (∀ {α : Type} (a : α), SafeStep W 0 (pure a)) ∧ (∀ c e, SafeStep W 0 (SolanaM.require c e)) ∧
    (∀ p, SafeStep W 0 (rawLoadU8 p)) ∧ (∀ p, SafeStep W 0 (rawLoadU64 p)) ∧
    (∀ p o, SafeStep W 0 (loadU8 p o)) ∧ (∀ p o, SafeStep W 0 (loadU32 p o)) ∧ (∀ p o, SafeStep W 0 (loadU64 p o)) ∧
    (∀ a b, SafeStep W 0 (pubkeyEq a b)) ∧ (∀ a b, SafeStep W 0 (checkedAdd64 a b)) ∧
    (∀ a, SafeStep W 0 (AccountView.nextCursor a)) ∧ (∀ input, SafeStep W 0 (parseIxOnly input)) ∧
    (∀ a b c d e, SafeStep W 0 (log64 a b c d e)) := by
  have hL : ∀ {α : Type} (a : α), SafeStep W 0 (pure a) := fun a => safe_of_pure (fun _ _ _ h => ((pure_ok_iff ..).mp h).2) (fun _ _ _ _ h => by rcases (pure_ok_iff ..).mp h with ⟨rfl, rfl⟩; rfl)
  have hRq : ∀ c e, SafeStep W 0 (SolanaM.require c e) := fun c e => safe_of_pure (fun _ _ _ h => ((require_ok_iff ..).mp h).2) (fun _ _ _ _ h => by rcases (require_ok_iff ..).mp h with ⟨hc, rfl⟩; exact (require_ok_iff ..).mpr ⟨hc, rfl⟩)
  have hR8 : ∀ p, SafeStep W 0 (rawLoadU8 p) := fun p => safe_of_pure (fun _ _ _ h => ((rawLoadU8_ok_iff ..).mp h).2) (fun _ _ _ _ h => by rcases (rawLoadU8_ok_iff ..).mp h with ⟨rfl, rfl⟩; rfl)
  have hR64 : ∀ p, SafeStep W 0 (rawLoadU64 p) := fun p => safe_of_pure (fun _ _ _ h => ((rawLoadU64_ok_iff ..).mp h).2) (fun _ _ _ _ h => by rcases (rawLoadU64_ok_iff ..).mp h with ⟨rfl, rfl⟩; rfl)
  have hNext : ∀ a, SafeStep W 0 (AccountView.nextCursor a) := fun a => by
    unfold AccountView.nextCursor; refine safe_bind0 (hR8 a) fun b => ?_
    by_cases hb : (b == ABI.nonDupMarker) = true
    · simp only [hb, ↓reduceIte]; exact safe_bind0 (hR64 _) fun _ => hL _
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hL _
  have hSkip : ∀ p rem, SafeStep W 0 (Input.skipAccounts p rem) := fun p rem => by
    suffices ∀ n : Nat, ∀ q r : UInt64, r.toNat = n → SafeStep W 0 (Input.skipAccounts q r) from this rem.toNat p rem rfl
    intro n; induction n with
    | zero => intro q r hr; have h0 : r = 0 := UInt64.toNat_inj.mp hr; subst h0
              exact safe_of_pure (fun _ _ _ h => by unfold Input.skipAccounts at h; simp only [↓reduceDIte, pure_ok_iff] at h; exact h.2)
                (fun _ _ _ _ h => by unfold Input.skipAccounts at h ⊢; simp only [↓reduceDIte, pure_ok_iff] at h ⊢; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
    | succ k ih =>
      intro q r hr s v s' h2 hLo hHi hOk
      have hne : r ≠ 0 := fun h0 => by rw [h0] at hr; cases hr
      rw [Input.skipAccounts] at hOk ⊢
      simp only [hne, ↓reduceDIte] at hOk ⊢
      have h1 : (1 : UInt64).toNat = 1 := rfl
      exact safe_bind0 (hNext q) (fun nxt => ih nxt (r - 1) (by rw [u64_sub_toNat_noWrap (by omega), h1]; omega)) s v s' h2 hLo hHi hOk
  refine ⟨hL, hRq, hR8, hR64,
    fun p o => safe_of_pure (fun _ _ _ h => ((loadU8_ok_iff ..).mp h).2) (fun _ _ _ _ h => by rcases (loadU8_ok_iff ..).mp h with ⟨rfl, rfl⟩; rfl),
    fun p o => safe_of_pure (fun _ _ _ h => ((loadU32_ok_iff ..).mp h).2) (fun _ _ _ _ h => by rcases (loadU32_ok_iff ..).mp h with ⟨rfl, rfl⟩; rfl),
    fun p o => safe_of_pure (fun _ _ _ h => ((loadU64_ok_iff ..).mp h).2) (fun _ _ _ _ h => by rcases (loadU64_ok_iff ..).mp h with ⟨rfl, rfl⟩; rfl),
    fun a b => safe_of_pure (fun _ _ _ h => ((pubkeyEq_ok_iff ..).mp h).2) (fun _ _ _ _ h => by rcases (pubkeyEq_ok_iff ..).mp h with ⟨rfl, rfl⟩; exact (pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩),
    fun a b => by unfold checkedAdd64; exact safe_bind0 (hRq _ _) fun _ => hL _,
    hNext, fun input => by unfold parseIxOnly Input.numAccounts; exact safe_bind0 (hR64 input) fun n => safe_bind0 (hSkip _ n) fun p => safe_bind0 (hR64 p) fun _ => hL _,
    fun a b c d e s r s' h2 _ _ hOk => by unfold log64 sysLog64 at hOk ⊢; cases hOk; exact ⟨rfl, rfl, by change s.stackSp.toNat - 0 ≤ s.stackSp.toNat; omega, Nat.le_refl _, fun _ _ => rfl⟩⟩

private theorem safe_mulDiv64 {W : UInt64 → Prop} (hStk : ∀ x, x.toNat < STACK_MEM_HI.toNat → W x) (a b d : UInt64) :
    SafeStep W 8 (Math.mulDiv64 a b d) := fun s r s' h2 hLo hHi hOk => by
  have hMeta := MathSpecs.mulDiv64_preservesMeta a b d s r s' hOk
  have ⟨_, _, _, _, hSt, hFr, _, _⟩ := MathSpecs.mulDiv64_full_spec a b d r s s' ⟨by omega, hHi⟩ hOk
  refine ⟨?_, hMeta.2.2.2.2.2.2.2, hSt.1, hSt.2, fun x hW => hFr x (fun hlt => hW (hStk x hlt))⟩
  unfold Math.mulDiv64 at hOk ⊢
  rcases (bind_ok_iff ..).mp hOk with ⟨⟨⟩, s0, hRq, hOk1⟩; rcases (require_ok_iff ..).mp hRq with ⟨hD, hs0⟩; rw [hs0] at hOk1
  refine (bind_ok_iff ..).mpr ⟨(), _, (require_ok_iff ..).mpr ⟨hD, rfl⟩, ?_⟩
  by_cases h0 : (a == 0 || b == 0) = true
  · simp only [h0, ↓reduceIte] at hOk1 ⊢; rcases (pure_ok_iff ..).mp hOk1 with ⟨hr, hs'⟩; rw [hr, hs']; rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hOk1 ⊢
    by_cases hSm : (a ||| b) ≤ 0xFFFFFFFF
    · simp only [hSm, ↓reduceIte] at hOk1 ⊢; rcases (pure_ok_iff ..).mp hOk1 with ⟨hr, hs'⟩; rw [hr, hs']; rfl
    · simp only [hSm, ↓reduceIte] at hOk1 ⊢
      rcases (bind_ok_iff ..).mp hOk1 with ⟨outBuf, s1, hAl, hOk2⟩; rcases (stackAlloc_ok_iff 8 outBuf s s1).mp hAl with ⟨hOB, hs1⟩; rw [hs1] at hOk2
      rcases (bind_ok_iff ..).mp hOk2 with ⟨⟨⟩, s2, hSlow, hLd⟩; rcases (rawLoadU64_ok_iff ..).mp hLd with ⟨hr, hs'⟩; rw [hr, hs']
      refine (bind_ok_iff ..).mpr ⟨outBuf, _, (stackAlloc_ok_iff 8 outBuf { s with cpiHandler := h2 } { s with stackSp := outBuf, cpiHandler := h2 }).mpr ⟨hOB, rfl⟩,
        (bind_ok_iff ..).mpr ⟨(), { s2 with cpiHandler := h2 }, ?_, rfl⟩⟩
      change ((if _ then rawStoreU64 _ _ else (do SolanaM.require _ _; rawStoreU64 _ _)) : SolanaM Unit) _ = _ at hSlow ⊢
      split at hSlow
      · rename_i hH; simp only [hH, ↓reduceIte]; rw [rawStoreU64_ok_iff] at hSlow ⊢; rw [hSlow]; rfl
      · rename_i hH; simp only [hH]
        rcases (bind_ok_iff ..).mp hSlow with ⟨⟨⟩, sR, hR, hS⟩; rcases (require_ok_iff ..).mp hR with ⟨hC, hsR⟩; rw [hsR] at hS
        rw [rawStoreU64_ok_iff] at hS; exact (bind_ok_iff ..).mpr ⟨(), _, (require_ok_iff ..).mpr ⟨hC, rfl⟩, by rw [rawStoreU64_ok_iff, hS]; rfl⟩

private theorem writeU64_withCpi (st : SvmState) (p v : UInt64) (h2 : VerifyCpiHandler) :
    { st.writeU64 p v with cpiHandler := h2 } = { st with cpiHandler := h2 }.writeU64 p v := rfl

private theorem safe_getClockSlot {W : UInt64 → Prop} (hStk : ∀ x, x.toNat < STACK_MEM_HI.toNat → W x) :
    SafeStep W 40 InsuranceModule.getClockSlot := fun s r s' h2 hLo hHi hOk => by
  unfold InsuranceModule.getClockSlot at hOk ⊢
  rcases (bind_ok_iff ..).mp hOk with ⟨buf, s0, hAl, hOk⟩; rcases (stackAlloc_ok_iff 40 buf s s0).mp hAl with ⟨hBEq, hs0⟩
  have h40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [h40] at hBEq; subst hs0
  rcases (bind_ok_iff ..).mp hOk with ⟨rc, s1, hClk, hOk⟩
  have ⟨hRc0, hLd⟩ := peel_req hOk; rcases (loadU64_ok_iff ..).mp hLd with ⟨hr, hs'⟩; subst hr
  have hBNat : buf.toNat = s.stackSp.toNat - 40 := by rw [hBEq, u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
  have hBNe0 : (buf == 0) = false := beq_false_of_ne (fun h0 => by have := congrArg UInt64.toNat h0; rw [hBNat] at this; simp at this; omega)
  unfold sysGetClock at hClk; simp only [hBNe0, Bool.false_eq_true, ↓reduceIte, SvmStep.ok.injEq] at hClk
  rcases hClk with ⟨rfl, hs1⟩
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hO : ∀ (st : SvmState) (c v x : UInt64), c.toNat + 8 ≤ 40 → STACK_MEM_HI.toNat ≤ x.toNat → (st.writeU64 (buf + c) v).mem x = st.mem x :=
    fun st c v x hc hx => mem_writeU64_outside_span st _ x v (by rw [u64_add_toNat_noWrap (by omega)]; omega)
      (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hSp1 : s'.stackSp = buf := by rw [hs', ← hs1]; rfl
  have hCp1 : s'.cpiHandler = s.cpiHandler := by rw [hs', ← hs1]; rfl
  have hMem1 : ∀ x, ¬ W x → s'.mem x = s.mem x := fun x hW => by
    have hx : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt (fun hlt => hW (hStk x hlt))
    rw [hs', ← hs1]
    rw [hO _ 32 _ x (by decide) hx, hO _ 24 _ x (by decide) hx, hO _ 16 _ x (by decide) hx, hO _ 8 _ x (by decide) hx]
    exact mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hClk2 : sysGetClock buf { s with stackSp := buf, cpiHandler := h2 } = .ok 0 { s' with cpiHandler := h2 } := by
    unfold sysGetClock; simp only [hBNe0, Bool.false_eq_true, ↓reduceIte, SvmStep.ok.injEq, true_and]
    rw [hs', ← hs1, writeU64_withCpi, writeU64_withCpi, writeU64_withCpi, writeU64_withCpi, writeU64_withCpi]
  refine ⟨(bind_ok_iff ..).mpr ⟨buf, _, (stackAlloc_ok_iff 40 buf { s with cpiHandler := h2 } { s with stackSp := buf, cpiHandler := h2 }).mpr ⟨by rw [h40]; exact hBEq, rfl⟩,
    (bind_ok_iff ..).mpr ⟨0, _, hClk2, (bind_ok_iff ..).mpr ⟨(), _, (require_ok_iff ..).mpr ⟨hRc0, rfl⟩,
      by rw [loadU64_ok_iff, hs']; exact ⟨rfl, rfl⟩⟩⟩⟩,
    hCp1, by rw [hSp1, hBNat]; omega, by rw [hSp1, hBNat]; omega, hMem1⟩

private theorem safe_zeroWords_in {W : UInt64 → Prop} {base off nw : UInt64}
    (hNW : (base + off).toNat + nw.toNat * 8 ≤ 2 ^ 64) (hOff : off.toNat + nw.toNat * 8 < 2 ^ 64)
    (hIn : ∀ x, inSpanNat (base + off) (nw.toNat * 8) x → W x) : SafeStep W 0 (CPI.zeroWords base off nw) := by
  suffices ∀ k : Nat, ∀ o n : UInt64, n.toNat = k → (base + o).toNat + n.toNat * 8 ≤ 2 ^ 64 → o.toNat + n.toNat * 8 < 2 ^ 64 →
      (∀ x, inSpanNat (base + o) (n.toNat * 8) x → W x) → SafeStep W 0 (CPI.zeroWords base o n) from this nw.toNat off nw rfl hNW hOff hIn
  intro k; induction k with
  | zero => intro o n hn _ _ _; have h0 : n = 0 := UInt64.toNat_inj.mp hn; subst h0
            exact safe_of_pure (fun _ _ _ h => by rw [CPI.zeroWords] at h; simp only [beq_self_eq_true, ↓reduceDIte, pure_ok_iff] at h; exact h.2)
              (fun _ _ _ _ h => by rw [CPI.zeroWords] at h ⊢; simp only [beq_self_eq_true, ↓reduceDIte, pure_ok_iff] at h ⊢; rcases h with ⟨_, hs⟩; exact ⟨trivial, by rw [hs]⟩)
  | succ k' ih =>
    intro o n hn hB hO hI s r s' h2 hLo hHi hOk
    have hne : (n == 0) = false := beq_false_of_ne (fun h0 => by rw [h0] at hn; cases hn)
    rw [CPI.zeroWords] at hOk ⊢; simp only [hne, Bool.false_eq_true, ↓reduceDIte] at hOk ⊢
    have h1 : (1 : UInt64).toNat = 1 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have hMul : (k' + 1) * 8 = k' * 8 + 8 := Nat.add_mul k' 1 8
    rw [hn, hMul] at hB hO
    have hn1 : (n - 1).toNat = k' := by rw [u64_sub_toNat_noWrap (by omega), h1]; omega
    have hS0 : SafeStep W 0 (storeU64 base o 0) := fun st _ st' _ _ _ hS => by
      rw [storeU64_ok_iff] at hS; subst hS
      exact ⟨by rw [storeU64_ok_iff]; rfl, rfl, by change st.stackSp.toNat - 0 ≤ st.stackSp.toNat; omega, Nat.le_refl _,
        fun x hW => mem_writeU64_outside_span _ _ x 0 (by omega) fun hin => hW (hI x ⟨hin.1, by have := hin.2; rw [hn, hMul]; omega⟩)⟩
    by_cases hk0 : k' = 0
    · subst hk0
      have hTail : SafeStep W 0 (CPI.zeroWords base (o + 8) (n - 1)) :=
        ih (o + 8) (n - 1) hn1 (by rw [hn1, Nat.zero_mul, Nat.add_zero]; exact Nat.le_of_lt (base + (o + 8)).toNat_lt)
          (by rw [hn1, Nat.zero_mul, Nat.add_zero]; exact (o + 8).toNat_lt)
          (fun x hx => by unfold inSpanNat at hx; rw [hn1, Nat.zero_mul, Nat.add_zero] at hx; omega)
      exact safe_bind0 hS0 (fun _ => hTail) s r s' h2 hLo hHi hOk
    · have hbo8 : (base + (o + 8)).toNat = (base + o).toNat + 8 := by rw [← u64_add_assoc, u64_add_toNat_noWrap (by omega), h8]
      have ho8 : (o + 8).toNat = o.toNat + 8 := by rw [u64_add_toNat_noWrap (by omega), h8]
      exact safe_bind0 hS0 (fun _ => ih (o + 8) (n - 1) hn1 (by omega) (by omega) fun x hx => hI x ⟨by unfold inSpanNat at hx; omega, by unfold inSpanNat at hx; rw [hn, hMul]; omega⟩) s r s' h2 hLo hHi hOk

private theorem safe_pubkeyCopy_in {W : UInt64 → Prop} {dst src : Ptr}
    (hNW : dst.toNat + 32 ≤ 2 ^ 64) (hIn : ∀ x, inSpanNat dst 32 x → W x) : SafeStep W 0 (pubkeyCopy dst src) := by
  have ⟨_, _, _, hR64, _, _, _, _, _, _, _, _⟩ := safe_prims W
  have hRS : ∀ (c v : UInt64), c.toNat + 8 ≤ 32 → SafeStep W 0 (rawStoreU64 (dst + c) v) := fun c v hc s _ s' _ _ _ hOk => by
    have hA : (dst + c).toNat = dst.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    rw [rawStoreU64_ok_iff] at hOk; subst hOk
    exact ⟨by rw [rawStoreU64_ok_iff]; rfl, rfl, by change s.stackSp.toNat - 0 ≤ s.stackSp.toNat; omega, Nat.le_refl _,
      fun x hW => mem_writeU64_outside_span _ _ x v (by omega) fun hin => hW (hIn x ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)⟩
  unfold pubkeyCopy
  exact safe_bind (hR64 _) fun v0 => safe_bind (by simpa [u64_add_0] using hRS 0 v0 (by decide)) fun _ =>
    safe_bind (hR64 _) fun v1 => safe_bind (hRS 8 v1 (by decide)) fun _ =>
    safe_bind (hR64 _) fun v2 => safe_bind (hRS 16 v2 (by decide)) fun _ =>
    safe_bind (hR64 _) fun v3 => hRS 24 v3 (by decide)

private theorem safe_common_checks (W : UInt64 → Prop) :
    (∀ a, SafeStep W 0 (InsuranceModule.requireNonDup a)) ∧
    (∀ a, SafeStep W 0 (AccountView.isWritable a)) ∧ (∀ a, SafeStep W 0 (AccountView.isSigner a)) ∧
    (∀ a, SafeStep W 0 (AccountView.dataLen a)) ∧
    (∀ p pid, SafeStep W 0 (checkInsPool p pid)) ∧ (∀ t, SafeStep W 0 (CPI.checkTokenProg t)) := by
  obtain ⟨hP, hRq, hR8, hR64, _, hL32, hL64, hPkEq, _, _, _, _⟩ := safe_prims W
  refine ⟨fun a => by unfold InsuranceModule.requireNonDup AccountView.requireNonDup; exact safe_bind (hR8 a) fun _ => hRq _ _,
    fun a => by unfold AccountView.isWritable; exact safe_bind (hR8 _) fun _ => hP _,
    fun a => by unfold AccountView.isSigner; exact safe_bind (hR8 _) fun _ => hP _,
    fun a => by unfold AccountView.dataLen; exact hR64 _,
    fun p pid => by unfold checkInsPool AccountView.dataLen; exact safe_bind (hPkEq _ _) fun _ => safe_bind (hRq _ _) fun _ => safe_bind (hR64 _) fun _ => safe_bind (hRq _ _) fun _ => safe_bind (hL32 _ _) fun _ => hRq _ _,
    fun t => by unfold CPI.checkTokenProg; exact safe_bind (hL64 _ _) fun _ => safe_bind (hL64 _ _) fun _ => safe_bind (hL64 _ _) fun _ => safe_bind (hL64 _ _) fun _ => hRq _ _⟩

private theorem sysInvokeSignedC_withCpi {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {s s' : SvmState} {h2 : VerifyCpiHandler}
    (hOk : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s')
    (hEq : h2 s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated) =
      s.cpiHandler s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated)) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen { s with cpiHandler := h2 } = .ok 0 { s' with cpiHandler := h2 } := by
  unfold sysInvokeSignedC at hOk ⊢
  generalize decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated = inv at hOk hEq ⊢
  split at hOk <;> simp_all only [Bool.false_eq_true, ↓reduceIte]
  · cases hOk
  · split at hOk <;> simp_all only [Bool.false_eq_true, ↓reduceIte]
    · cases hOk
    · change (match h2 s.mem inv with | _ => _) = _
      rw [hEq]
      cases hCall : s.cpiHandler s.mem inv with
      | mk rc pm =>
        simp only [hCall] at hOk
        by_cases hrc : (rc != 0) = true
        · simp only [hrc, ↓reduceIte, SvmStep.ok.injEq] at hOk; rcases hOk with ⟨hrc0, _⟩; subst hrc0; simp at hrc
        · simp only [hrc, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
          by_cases hAl : (decide (s.txDataAllocated + cpiTotalDataIncrease s.mem pm inv inv.infos < s.txDataAllocated) ||
            decide (s.txDataAllocated + cpiTotalDataIncrease s.mem pm inv inv.infos > MAX_TX_DATA_ALLOC)) = true
          · simp only [hAl, ↓reduceIte] at hOk; cases hOk
          · simp only [hAl, Bool.false_eq_true, ↓reduceIte] at hOk ⊢; cases hOk; rfl

private theorem cpiMkt1NonOverlapping_of_disj {s0 : SvmState} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {p0 p1 p2 p3 p4 p5 p6 : Ptr} {a0 mkt a2 a3 a4 a5 a6 : AccountView}
    (hInfos : inv.infos = [expectedCpiInfo s0 p0 a0, expectedCpiInfo s0 p1 mkt,
      expectedCpiInfo s0 p2 a2, expectedCpiInfo s0 p3 a3, expectedCpiInfo s0 p4 a4,
      expectedCpiInfo s0 p5 a5, expectedCpiInfo s0 p6 a6])
    (hMktNW : mkt.toNat + 88 + (s0.readU64 (mkt + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hDisj : ∀ a ∈ [a2, a3, a4, a5, a6],
      accSlotDisjointFrom s0 a (AccountView.dataPtr mkt) (s0.readU64 (mkt + ABI.accDataLenOffset)).toNat) :
    cpiMkt1NonOverlapping mem inv := by
  unfold cpiMkt1NonOverlapping; rw [hInfos]
  have hMD : (AccountView.dataPtr mkt).toNat = mkt.toNat + 88 := by change (mkt + 88).toNat = _; rw [u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
  have hML : (mkt + ABI.accLamportsOffset).toNat = mkt.toNat + 72 := by rw [u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; rfl
  refine ⟨by dsimp [expectedCpiInfo]; omega, Or.inl (by dsimp [expectedCpiInfo]; omega), fun j hj hlt _ => ?_⟩
  have hEach : ∀ a, accSlotDisjointFrom s0 a (AccountView.dataPtr mkt) (s0.readU64 (mkt + ABI.accDataLenOffset)).toNat →
      spanNatDisj (a + ABI.accLamportsOffset) 8 (AccountView.dataPtr mkt) (s0.readU64 (mkt + ABI.accDataLenOffset)).toNat ∧
      (memEq32 mem (AccountView.ownerPtr a) inv.progKeyPtr = true →
        spanNatDisj (AccountView.dataPtr a) (s0.readU64 (a + ABI.accDataLenOffset)).toNat (AccountView.dataPtr mkt) (s0.readU64 (mkt + ABI.accDataLenOffset)).toNat) :=
    fun a ⟨_, _, haNW, hOut⟩ => by
      have hAL : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := by rw [u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; rfl
      have hAD : (AccountView.dataPtr a).toNat = a.toNat + 88 := by change (a + 88).toNat = _; rw [u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
      exact ⟨by unfold spanNatDisj; rcases hOut with h | h; exact Or.inl (by omega); exact Or.inr (by omega),
        fun _ => by unfold spanNatDisj; rcases hOut with h | h; exact Or.inl (by omega); exact Or.inr (by omega)⟩
  have hjCase : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by simp at hj; omega
  rcases hjCase with rfl | rfl | rfl | rfl | rfl
  · exact hEach a2 (hDisj a2 (by simp))
  · exact hEach a3 (hDisj a3 (by simp))
  · exact hEach a4 (hDisj a4 (by simp))
  · exact hEach a5 (hDisj a5 (by simp))
  · exact hEach a6 (hDisj a6 (by simp))

private theorem writeU8_withCpi (st : SvmState) (p : UInt64) (v : UInt8) (h2 : VerifyCpiHandler) :
    { st.writeU8 p v with cpiHandler := h2 } = { st with cpiHandler := h2 }.writeU8 p v := rfl

private theorem safe_cpi_writers :
    (∀ p a w sg, SafeStep (fun _ => True) 0 (CPI.writeMeta p a w sg)) ∧
    (∀ p a, SafeStep (fun _ => True) 0 (CPI.writeAccountInfo p a)) ∧
    (∀ i p m n d l, SafeStep (fun _ => True) 0 (CPI.writeInstruction i p m n d l)) := by
  have hS8 : ∀ p o v s s' h2, storeU8 p o v s = .ok () s' →
      storeU8 p o v { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } ∧ s'.cpiHandler = s.cpiHandler ∧ s'.stackSp = s.stackSp :=
    fun _ _ _ _ _ _ ho => by rw [storeU8_ok_iff] at ho; subst ho; exact ⟨by rw [storeU8_ok_iff, writeU8_withCpi], rfl, rfl⟩
  have hS64 : ∀ p o v s s' h2, storeU64 p o v s = .ok () s' →
      storeU64 p o v { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } ∧ s'.cpiHandler = s.cpiHandler ∧ s'.stackSp = s.stackSp :=
    fun _ _ _ _ _ _ ho => by rw [storeU64_ok_iff] at ho; subst ho; exact ⟨by rw [storeU64_ok_iff, writeU64_withCpi], rfl, rfl⟩
  have hS8S : ∀ p o v, SafeStep (fun _ => True) 0 (storeU8 p o v) := fun p o v s _ s' h2 _ _ ho => by
    have ⟨a, b, c⟩ := hS8 p o v s s' h2 ho; exact ⟨a, b, by rw [c]; omega, by rw [c]; exact Nat.le_refl _, fun _ hT => absurd trivial hT⟩
  have hS64S : ∀ p o v, SafeStep (fun _ => True) 0 (storeU64 p o v) := fun p o v s _ s' h2 _ _ ho => by
    have ⟨a, b, c⟩ := hS64 p o v s s' h2 ho; exact ⟨a, b, by rw [c]; omega, by rw [c]; exact Nat.le_refl _, fun _ hT => absurd trivial hT⟩
  refine ⟨fun p a w sg => by unfold CPI.writeMeta; exact safe_bind0 (hS64S _ _ _) fun _ => safe_bind0 (hS8S _ _ _) fun _ => hS8S _ _ _,
    fun p a s _ s' h2 _ _ hOk => by
      unfold CPI.writeAccountInfo AccountView.dataLen at hOk ⊢
      rcases (bind_ok_iff ..).mp hOk with ⟨dl, t0, h0, hOk⟩; rcases (rawLoadU64_ok_iff ..).mp h0 with ⟨hdl, ht0⟩; rw [ht0] at hOk
      rcases (bind_ok_iff ..).mp hOk with ⟨sg, t1, h1, hOk⟩; rcases (rawLoadU8_ok_iff ..).mp h1 with ⟨hsg, ht1⟩; rw [ht1] at hOk
      rcases (bind_ok_iff ..).mp hOk with ⟨wr, t2, h2', hOk⟩; rcases (rawLoadU8_ok_iff ..).mp h2' with ⟨hwr, ht2⟩; rw [ht2] at hOk
      rcases (bind_ok_iff ..).mp hOk with ⟨ex, t3, h3, hOk⟩; rcases (rawLoadU8_ok_iff ..).mp h3 with ⟨hex, ht3⟩; rw [ht3] at hOk
      rcases (bind_ok_iff ..).mp hOk with ⟨⟨⟩, t4, h4, hOk⟩; have ⟨g4, c4, p4⟩ := hS64 _ _ _ _ _ h2 h4
      rcases (bind_ok_iff ..).mp hOk with ⟨⟨⟩, t5, h5, hOk⟩; have ⟨g5, c5, p5⟩ := hS64 _ _ _ _ _ h2 h5
      rcases (bind_ok_iff ..).mp hOk with ⟨⟨⟩, t6, h6, hOk⟩; have ⟨g6, c6, p6⟩ := hS64 _ _ _ _ _ h2 h6
      rcases (bind_ok_iff ..).mp hOk with ⟨⟨⟩, t7, h7, hOk⟩; have ⟨g7, c7, p7⟩ := hS64 _ _ _ _ _ h2 h7
      rcases (bind_ok_iff ..).mp hOk with ⟨⟨⟩, t8, h8, hOk⟩; have ⟨g8, c8, p8⟩ := hS64 _ _ _ _ _ h2 h8
      rcases (bind_ok_iff ..).mp hOk with ⟨⟨⟩, t9, h9, hOk⟩; have ⟨g9, c9, p9⟩ := hS64 _ _ _ _ _ h2 h9
      rcases (bind_ok_iff ..).mp hOk with ⟨⟨⟩, t10, h10, hOk⟩; have ⟨g10, c10, p10⟩ := hS8 _ _ _ _ _ h2 h10
      rcases (bind_ok_iff ..).mp hOk with ⟨⟨⟩, t11, h11, h12⟩; have ⟨g11, c11, p11⟩ := hS8 _ _ _ _ _ h2 h11
      have ⟨g12, c12, p12⟩ := hS8 _ _ _ _ _ h2 h12
      have hCp : s'.cpiHandler = s.cpiHandler := c12.trans <| c11.trans <| c10.trans <| c9.trans <| c8.trans <| c7.trans <| c6.trans <| c5.trans c4
      have hSp : s'.stackSp = s.stackSp := p12.trans <| p11.trans <| p10.trans <| p9.trans <| p8.trans <| p7.trans <| p6.trans <| p5.trans p4
      exact ⟨(bind_ok_iff ..).mpr ⟨dl, _, (rawLoadU64_ok_iff ..).mpr ⟨hdl, rfl⟩,
        (bind_ok_iff ..).mpr ⟨sg, _, (rawLoadU8_ok_iff ..).mpr ⟨hsg, rfl⟩,
        (bind_ok_iff ..).mpr ⟨wr, _, (rawLoadU8_ok_iff ..).mpr ⟨hwr, rfl⟩,
        (bind_ok_iff ..).mpr ⟨ex, _, (rawLoadU8_ok_iff ..).mpr ⟨hex, rfl⟩,
        (bind_ok_iff ..).mpr ⟨(), _, g4, (bind_ok_iff ..).mpr ⟨(), _, g5, (bind_ok_iff ..).mpr ⟨(), _, g6,
        (bind_ok_iff ..).mpr ⟨(), _, g7, (bind_ok_iff ..).mpr ⟨(), _, g8, (bind_ok_iff ..).mpr ⟨(), _, g9,
        (bind_ok_iff ..).mpr ⟨(), _, g10, (bind_ok_iff ..).mpr ⟨(), _, g11, g12⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
        hCp, by rw [hSp]; omega, by rw [hSp]; exact Nat.le_refl _, fun _ hT => absurd trivial hT⟩,
    fun i p m n d l => by unfold CPI.writeInstruction; exact safe_bind0 (hS64S _ _ _) fun _ => safe_bind0 (hS64S _ _ _) fun _ => safe_bind0 (hS64S _ _ _) fun _ => safe_bind0 (hS64S _ _ _) fun _ => hS64S _ _ _⟩

private theorem cpi7_setup_safe_and_infos {buf percProg a0 a1 a2 a3 a4 a5 a6 : AccountView}
    {op : UInt8} {amount : UInt64} {s0 s1 : SvmState} {h2 : VerifyCpiHandler}
    (hB : buf.toNat + 560 ≤ STACK_MEM_HI.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hSpPos : 0 < s0.stackSp.toNat)
    (hAccs : ∀ a ∈ [a0, a1, a2, a3, a4, a5, a6], ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      let metas := buf + 40; let infos := buf + 152; let data := buf + 544
      storeU8 data 0 op; storeU64 data 1 amount
      CPI.writeMeta metas a0 1 0; CPI.writeMeta (metas + 16) a1 1 0; CPI.writeMeta (metas + 32) a2 0 1
      CPI.writeMeta (metas + 48) a3 1 0; CPI.writeMeta (metas + 64) a4 0 0
      CPI.writeMeta (metas + 80) a5 1 0; CPI.writeMeta (metas + 96) a6 0 0
      CPI.writeAccountInfo infos a0; CPI.writeAccountInfo (infos + 56) a1; CPI.writeAccountInfo (infos + 112) a2
      CPI.writeAccountInfo (infos + 168) a3; CPI.writeAccountInfo (infos + 224) a4
      CPI.writeAccountInfo (infos + 280) a5; CPI.writeAccountInfo (infos + 336) a6
      CPI.writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9) s0 = .ok () s1) :
    (do
      let metas := buf + 40; let infos := buf + 152; let data := buf + 544
      storeU8 data 0 op; storeU64 data 1 amount
      CPI.writeMeta metas a0 1 0; CPI.writeMeta (metas + 16) a1 1 0; CPI.writeMeta (metas + 32) a2 0 1
      CPI.writeMeta (metas + 48) a3 1 0; CPI.writeMeta (metas + 64) a4 0 0
      CPI.writeMeta (metas + 80) a5 1 0; CPI.writeMeta (metas + 96) a6 0 0
      CPI.writeAccountInfo infos a0; CPI.writeAccountInfo (infos + 56) a1; CPI.writeAccountInfo (infos + 112) a2
      CPI.writeAccountInfo (infos + 168) a3; CPI.writeAccountInfo (infos + 224) a4
      CPI.writeAccountInfo (infos + 280) a5; CPI.writeAccountInfo (infos + 336) a6
      CPI.writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9) { s0 with cpiHandler := h2 } = .ok () { s1 with cpiHandler := h2 } ∧
    s1.cpiHandler = s0.cpiHandler ∧ s1.stackSp = s0.stackSp ∧
    decodeCpiInfos s1.mem (buf + 152) 7 =
      [expectedCpiInfo s0 (buf + 152) a0, expectedCpiInfo s0 (buf + 208) a1, expectedCpiInfo s0 (buf + 264) a2,
       expectedCpiInfo s0 (buf + 320) a3, expectedCpiInfo s0 (buf + 376) a4, expectedCpiInfo s0 (buf + 432) a5,
       expectedCpiInfo s0 (buf + 488) a6] := by
  have hStkLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAccLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have hAdd : ∀ c : UInt64, c.toNat ≤ 560 → (buf + c).toNat = buf.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have h544 : (buf + 544).toNat = buf.toNat + 544 := hAdd 544 (by decide)
  obtain ⟨hWM, hWI, hWInst⟩ := safe_cpi_writers
  have hSafeT : SafeStep (fun _ => True) 0 (do
      let metas := buf + 40; let infos := buf + 152; let data := buf + 544
      storeU8 data 0 op; storeU64 data 1 amount
      CPI.writeMeta metas a0 1 0; CPI.writeMeta (metas + 16) a1 1 0; CPI.writeMeta (metas + 32) a2 0 1
      CPI.writeMeta (metas + 48) a3 1 0; CPI.writeMeta (metas + 64) a4 0 0
      CPI.writeMeta (metas + 80) a5 1 0; CPI.writeMeta (metas + 96) a6 0 0
      CPI.writeAccountInfo infos a0; CPI.writeAccountInfo (infos + 56) a1; CPI.writeAccountInfo (infos + 112) a2
      CPI.writeAccountInfo (infos + 168) a3; CPI.writeAccountInfo (infos + 224) a4
      CPI.writeAccountInfo (infos + 280) a5; CPI.writeAccountInfo (infos + 336) a6
      CPI.writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9) := by
    apply safe_bind0 (safe_store8_span (len := 9) (by omega) (by decide) (fun _ _ => trivial)); intro _
    apply safe_bind0 (safe_store64_span (len := 9) (by omega) (by decide) (fun _ _ => trivial)); intro _
    apply safe_bind0 (hWM _ _ _ _); intro _; apply safe_bind0 (hWM _ _ _ _); intro _; apply safe_bind0 (hWM _ _ _ _); intro _
    apply safe_bind0 (hWM _ _ _ _); intro _; apply safe_bind0 (hWM _ _ _ _); intro _; apply safe_bind0 (hWM _ _ _ _); intro _; apply safe_bind0 (hWM _ _ _ _); intro _
    apply safe_bind0 (hWI _ _); intro _; apply safe_bind0 (hWI _ _); intro _; apply safe_bind0 (hWI _ _); intro _
    apply safe_bind0 (hWI _ _); intro _; apply safe_bind0 (hWI _ _); intro _; apply safe_bind0 (hWI _ _); intro _; apply safe_bind0 (hWI _ _); intro _
    exact hWInst _ _ _ _ _ _
  have ⟨hTrans, hCp, hSpL, hSpH, _⟩ := hSafeT s0 () s1 h2 hSpPos hSpHi hOk
  refine ⟨hTrans, hCp, UInt64.toNat_inj.mp (by omega), ?_⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD1, hD1, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, sD0, hD2, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, m1, hm1, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, m2, hm2, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, m3, hm3, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, m4, hm4, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, m5, hm5, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, m6, hm6, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sM, hm7, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, i1, hi1, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, i2, hi2, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, i3, hi3, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, i4, hi4, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, i5, hi5, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, i6, hi6, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sI, hi7, hIx⟩
  have hMCons : ∀ (p : Ptr) (a : AccountView) (w sg : UInt8) (tl : List (AccountView × UInt8 × UInt8)) (st st1 st2 : SvmState),
      CPI.writeMeta p a w sg st = .ok () st1 → writeMetasList (p + 16) tl st1 = .ok () st2 →
      writeMetasList p ((a, w, sg) :: tl) st = .ok () st2 := fun _ _ _ _ _ _ _ _ h1 h2 => (bind_ok_iff ..).mpr ⟨(), _, h1, h2⟩
  have hICons : ∀ (p : Ptr) (a : AccountView) (tl : List AccountView) (st st1 st2 : SvmState),
      CPI.writeAccountInfo p a st = .ok () st1 → writeInfosList (p + 56) tl st1 = .ok () st2 →
      writeInfosList p (a :: tl) st = .ok () st2 := fun _ _ _ _ _ _ h1 h2 => (bind_ok_iff ..).mpr ⟨(), _, h1, h2⟩
  have hA16 : ∀ (p c : UInt64), p + c + 16 = p + (c + 16) := fun p c => u64_add_assoc p c 16
  have hA56 : ∀ (p c : UInt64), p + c + 56 = p + (c + 56) := fun p c => u64_add_assoc p c 56
  have hM7 : writeMetasList (buf + 40) [(a0,1,0),(a1,1,0),(a2,0,1),(a3,1,0),(a4,0,0),(a5,1,0),(a6,0,0)] sD0 = .ok () sM :=
    hMCons _ _ _ _ _ _ _ _ hm1 <| hMCons _ _ _ _ _ _ _ _ hm2 <|
    (by rw [hA16]; exact hMCons _ _ _ _ _ _ _ _ hm3 <|
    (by rw [hA16]; exact hMCons _ _ _ _ _ _ _ _ hm4 <|
    (by rw [hA16]; exact hMCons _ _ _ _ _ _ _ _ hm5 <|
    (by rw [hA16]; exact hMCons _ _ _ _ _ _ _ _ hm6 <|
    (by rw [hA16]; exact hMCons _ _ _ _ _ _ _ _ hm7 rfl)))))
  have hI7 : writeInfosList (buf + 152) [a0, a1, a2, a3, a4, a5, a6] sM = .ok () sI :=
    hICons _ _ _ _ _ _ hi1 <| hICons _ _ _ _ _ _ hi2 <|
    (by rw [hA56]; exact hICons _ _ _ _ _ _ hi3 <|
    (by rw [hA56]; exact hICons _ _ _ _ _ _ hi4 <|
    (by rw [hA56]; exact hICons _ _ _ _ _ _ hi5 <|
    (by rw [hA56]; exact hICons _ _ _ _ _ _ hi6 <|
    (by rw [hA56]; exact hICons _ _ _ _ _ _ hi7 rfl)))))
  have hSDOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sD0.mem x = s0.mem x := fun x hx => by
    rw [storeU8_ok_iff] at hD1; rw [storeU64_ok_iff] at hD2
    have hP1 : (buf + 544 + 0).toNat = buf.toNat + 544 := by rw [u64_add_toNat_noWrap (by have : (0 : UInt64).toNat = 0 := rfl; omega), h544]; rfl
    have hP2 : (buf + 544 + 1).toNat = buf.toNat + 545 := by rw [u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega), h544]; rfl
    rw [hD2, mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega),
        hD1, mem_writeU8_ne _ _ x _ (fun he => by have := congrArg UInt64.toNat he; omega)]
  have h40 : (buf + 40).toNat = buf.toNat + 40 := hAdd 40 (by decide)
  have h152 : (buf + 152).toNat = buf.toNat + 152 := hAdd 152 (by decide)
  have hmM := writeMetasList_ok_spec [(a0,1,0),(a1,1,0),(a2,0,1),(a3,1,0),(a4,0,0),(a5,1,0),(a6,0,0)] (buf + 40) sD0 sM (by simp; omega) hM7
  have hmI := writeInfosList_ok_spec [a0, a1, a2, a3, a4, a5, a6] (buf + 152) sM sI (by simp; omega) hAccs hI7
  have hmIx := writeInstruction_ok_spec buf (AccountView.keyPtr percProg) (buf + 40) 7 (buf + 544) 9 sI s1 (by omega) hIx
  have hSMOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sM.mem x = s0.mem x := fun x hx =>
    (hmM.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; simp at hin; omega)).trans (hSDOut x hx)
  have hExpEq : ∀ a : AccountView, ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64 → ∀ p : Ptr, expectedCpiInfo sM p a = expectedCpiInfo s0 p a :=
    fun a ⟨hLo, hNW⟩ p => by
      have h80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; rfl
      have hD := readU64_eq_of_memEqRange (a := a + ABI.accDataLenOffset) (s1 := sM) (s2 := s0) (by omega) fun x hx => hSMOut x (by unfold inSpan at hx; omega)
      have hSg := hSMOut (a + ABI.accIsSignerOffset) (by rw [u64_add_toNat_noWrap (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)]; omega)
      have hWr := hSMOut (a + ABI.accIsWritableOffset) (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; omega)
      simp [expectedCpiInfo, hD, hSg, hWr]
  have hDec : decodeCpiInfos s1.mem (buf + 152) 7 = decodeCpiInfos sI.mem (buf + 152) 7 :=
    decodeCpiInfos_congr (buf + 152) 7 (by omega) fun x hx =>
      hmIx.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega)
  rw [hDec, show (7 : Nat) = [a0, a1, a2, a3, a4, a5, a6].length from rfl, hmI.2.2.2.2.2.1]
  simp only [expectedCpiInfosList, u64_add_assoc, show (152 : UInt64) + 56 = 208 from rfl, show (208 : UInt64) + 56 = 264 from rfl,
    show (264 : UInt64) + 56 = 320 from rfl, show (320 : UInt64) + 56 = 376 from rfl, show (376 : UInt64) + 56 = 432 from rfl,
    show (432 : UInt64) + 56 = 488 from rfl, hExpEq a0 (hAccs a0 (by simp)), hExpEq a1 (hAccs a1 (by simp)), hExpEq a2 (hAccs a2 (by simp)),
    hExpEq a3 (hAccs a3 (by simp)), hExpEq a4 (hAccs a4 (by simp)), hExpEq a5 (hAccs a5 (by simp)), hExpEq a6 (hAccs a6 (by simp))]

private theorem accs7_build_safe {W : UInt64 → Prop} (hStk : ∀ x, x.toNat < STACK_MEM_HI.toNat → W x)
    (a0 a1 a2 a3 a4 a5 a6 : AccountView) :
    SafeStep W 56 (do let a ← stackAlloc 56; storeU64 a 0 a0; storeU64 a 8 a1; storeU64 a 16 a2; storeU64 a 24 a3; storeU64 a 32 a4; storeU64 a 40 a5; storeU64 a 48 a6; pure a) ∧
    (∀ s a s1, 56 < s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (do let a ← stackAlloc 56; storeU64 a 0 a0; storeU64 a 8 a1; storeU64 a 16 a2; storeU64 a 24 a3; storeU64 a 32 a4; storeU64 a 40 a5; storeU64 a 48 a6; pure a) s = .ok a s1 →
      s1.readU64 (a + 0) = a0 ∧ s1.readU64 (a + 8) = a1 ∧ s1.readU64 (a + 16) = a2 ∧
      s1.readU64 (a + 24) = a3 ∧ s1.readU64 (a + 32) = a4 ∧ s1.readU64 (a + 40) = a5 ∧ s1.readU64 (a + 48) = a6) := by
  have h56 : ((56 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 56 := by decide
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  constructor
  · intro s r s' h2 hLo hHi hOk
    rcases (bind_ok_iff ..).mp hOk with ⟨a, s0, hAl, hOk⟩; rcases (stackAlloc_ok_iff 56 a s s0).mp hAl with ⟨hEqA, hs0⟩
    rw [h56] at hEqA; subst hs0
    have hANat : a.toNat = s.stackSp.toNat - 56 := by rw [hEqA, u64_sub_toNat_noWrap (by have : (56 : UInt64).toNat = 56 := rfl; omega)]; rfl
    have hIn : ∀ x, inSpanNat a 56 x → W x := fun x hx => hStk x (by unfold inSpanNat at hx; omega)
    have hSt7 : SafeStep W 0 (do storeU64 a 0 a0; storeU64 a 8 a1; storeU64 a 16 a2; storeU64 a 24 a3; storeU64 a 32 a4; storeU64 a 40 a5; storeU64 a 48 a6; pure a) := by
      apply safe_bind0 (safe_store64_span (by omega) (by decide) hIn); intro _
      apply safe_bind0 (safe_store64_span (by omega) (by decide) hIn); intro _
      apply safe_bind0 (safe_store64_span (by omega) (by decide) hIn); intro _
      apply safe_bind0 (safe_store64_span (by omega) (by decide) hIn); intro _
      apply safe_bind0 (safe_store64_span (by omega) (by decide) hIn); intro _
      apply safe_bind0 (safe_store64_span (by omega) (by decide) hIn); intro _
      apply safe_bind0 (safe_store64_span (by omega) (by decide) hIn); intro _
      exact (safe_prims W).1 a
    have ⟨hC, hCp, hSpL, hSpH, hM⟩ := hSt7 { s with stackSp := a } r s' h2 (by show 0 < a.toNat; omega) (by show a.toNat ≤ STACK_MEM_HI.toNat; omega) hOk
    exact ⟨(bind_ok_iff ..).mpr ⟨a, _, (stackAlloc_ok_iff 56 a { s with cpiHandler := h2 } { s with stackSp := a, cpiHandler := h2 }).mpr ⟨by rw [h56]; exact hEqA, rfl⟩, hC⟩, hCp, by change a.toNat - 0 ≤ s'.stackSp.toNat at hSpL; omega, by change s'.stackSp.toNat ≤ a.toNat at hSpH; omega, hM⟩
  · intro s r s1 hLo hHi hOk
    rcases (bind_ok_iff ..).mp hOk with ⟨a, s0, hAl, hOk⟩; rcases (stackAlloc_ok_iff 56 a s s0).mp hAl with ⟨hEqA, hs0⟩
    rw [h56] at hEqA; subst hs0
    have hANat : a.toNat = s.stackSp.toNat - 56 := by rw [hEqA, u64_sub_toNat_noWrap (by have : (56 : UInt64).toNat = 56 := rfl; omega)]; rfl
    rcases (bind_ok_iff ..).mp hOk with ⟨_, t1, h0, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, t2, h1, hOk⟩
    rcases (bind_ok_iff ..).mp hOk with ⟨_, t3, h2, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, t4, h3, hOk⟩
    rcases (bind_ok_iff ..).mp hOk with ⟨_, t5, h4, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, t6, h5, hOk⟩
    rcases (bind_ok_iff ..).mp hOk with ⟨_, t7, h6, hP⟩
    have hW4 : (do storeU64 a 0 a0; storeU64 a 8 a1; storeU64 a 16 a2; storeU64 a 24 a3) { s with stackSp := a } = .ok () t4 :=
      (bind_ok_iff ..).mpr ⟨(), t1, h0, (bind_ok_iff ..).mpr ⟨(), t2, h1, (bind_ok_iff ..).mpr ⟨(), t3, h2, h3⟩⟩⟩
    obtain ⟨_, hr0, hr8, hr16, hr24, _⟩ := store4_chain (by omega) hW4
    rw [storeU64_ok_iff] at h4 h5 h6; rcases (pure_ok_iff ..).mp hP with ⟨hr, hs1⟩; rw [hr, hs1]
    have hA : ∀ c : UInt64, c.toNat ≤ 48 → (a + c).toNat = a.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
    have h32n : (a + 32).toNat = a.toNat + 32 := hA 32 (by decide)
    have h40n : (a + 40).toNat = a.toNat + 40 := hA 40 (by decide)
    have h48n : (a + 48).toNat = a.toNat + 48 := hA 48 (by decide)
    have hPre : ∀ c : UInt64, c.toNat ≤ 24 → t7.readU64 (a + c) = t4.readU64 (a + c) := fun c hc => by
      have hcn := hA c (by omega)
      rw [h6, readU64_writeU64_disj (by omega) (by omega) (Or.inr (by omega)), h5, readU64_writeU64_disj (by omega) (by omega) (Or.inr (by omega)), h4, readU64_writeU64_disj (by omega) (by omega) (Or.inr (by omega))]
    exact ⟨(hPre 0 (by decide)).trans hr0, (hPre 8 (by decide)).trans hr8, (hPre 16 (by decide)).trans hr16, (hPre 24 (by decide)).trans hr24,
      by rw [h6, readU64_writeU64_disj (by omega) (by omega) (Or.inr (by omega)), h5, readU64_writeU64_disj (by omega) (by omega) (Or.inr (by omega)), h4, SvmState.readU64_writeU64_same],
      by rw [h6, readU64_writeU64_disj (by omega) (by omega) (Or.inr (by omega)), h5, SvmState.readU64_writeU64_same],
      by rw [h6, SvmState.readU64_writeU64_same]⟩

private theorem cpiDepositInsurance_transport {percProg : AccountView} {accs7 amount : UInt64}
    {a0 a1 a2 a3 a4 a5 a6 : AccountView} {s0 s1 : SvmState} {percProgId : Pubkey}
    (hSpLo : 560 < s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : s0.cpiHandler = coreLinkedCpiHandler percProgId)
    (hReads : s0.readU64 (accs7 + 0) = a0 ∧ s0.readU64 (accs7 + 8) = a1 ∧ s0.readU64 (accs7 + 16) = a2 ∧
      s0.readU64 (accs7 + 24) = a3 ∧ s0.readU64 (accs7 + 32) = a4 ∧ s0.readU64 (accs7 + 40) = a5 ∧ s0.readU64 (accs7 + 48) = a6)
    (hAccs : ∀ a ∈ [a0, a1, a2, a3, a4, a5, a6], ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64)
    (hMktNW : a1.toNat + 88 + (s0.readU64 (a1 + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hDisj : ∀ a ∈ [a2, a3, a4, a5, a6], accSlotDisjointFrom s0 a (AccountView.dataPtr a1) (s0.readU64 (a1 + ABI.accDataLenOffset)).toNat)
    (hOk : InsuranceModule.cpiDepositInsurance percProg accs7 amount s0 = .ok () s1) :
    InsuranceModule.cpiDepositInsurance percProg accs7 amount { s0 with cpiHandler := agaveGuardedCpiHandler percProgId } =
      .ok () { s1 with cpiHandler := agaveGuardedCpiHandler percProgId } := by
  unfold InsuranceModule.cpiDepositInsurance at hOk ⊢
  replace hOk := peel_loadU64 hOk; replace hOk := peel_loadU64 hOk; replace hOk := peel_loadU64 hOk
  replace hOk := peel_loadU64 hOk; replace hOk := peel_loadU64 hOk; replace hOk := peel_loadU64 hOk; replace hOk := peel_loadU64 hOk
  rw [hReads.1, hReads.2.1, hReads.2.2.1, hReads.2.2.2.1, hReads.2.2.2.2.1, hReads.2.2.2.2.2.1, hReads.2.2.2.2.2.2] at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨buf, sA, hAl, hOk⟩; rcases (stackAlloc_ok_iff 560 buf s0 sA).mp hAl with ⟨hBEq, hsA⟩
  have h560 : ((560 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 560 := by decide
  rw [h560] at hBEq; subst hsA
  have hBNat : buf.toNat = s0.stackSp.toNat - 560 := by rw [hBEq, u64_sub_toNat_noWrap (by have : (560 : UInt64).toNat = 560 := rfl; omega)]; rfl
  -- Peel the 17 setup steps directly (zero `simpa [bind_assoc]`!)
  rcases (bind_ok_iff ..).mp hOk with ⟨_, q1, hq1, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, q2, hq2, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, q3, hq3, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, q4, hq4, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, q5, hq5, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, q6, hq6, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, q7, hq7, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, q8, hq8, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, q9, hq9, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, q10, hq10, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, q11, hq11, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, q12, hq12, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, q13, hq13, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, q14, hq14, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, q15, hq15, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, q16, hq16, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sPre, hq17, hInvReq⟩
  rcases (bind_ok_iff ..).mp hInvReq with ⟨rc, sInv, hInv, hReq⟩
  rcases (require_ok_iff ..).mp hReq with ⟨hRc0, hs1⟩; have hrcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hrcEq; subst hs1
  have hSetup : (do
      let metas := buf + 40; let infos := buf + 152; let data := buf + 544
      storeU8 data 0 IxOp.depositInsurance; storeU64 data 1 amount
      CPI.writeMeta metas a0 1 0; CPI.writeMeta (metas + 16) a1 1 0; CPI.writeMeta (metas + 32) a2 0 1
      CPI.writeMeta (metas + 48) a3 1 0; CPI.writeMeta (metas + 64) a4 0 0; CPI.writeMeta (metas + 80) a5 1 0; CPI.writeMeta (metas + 96) a6 0 0
      CPI.writeAccountInfo infos a0; CPI.writeAccountInfo (infos + 56) a1; CPI.writeAccountInfo (infos + 112) a2
      CPI.writeAccountInfo (infos + 168) a3; CPI.writeAccountInfo (infos + 224) a4; CPI.writeAccountInfo (infos + 280) a5; CPI.writeAccountInfo (infos + 336) a6
      CPI.writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9) { s0 with stackSp := buf } = .ok () sPre :=
    (bind_ok_iff ..).mpr ⟨(), q1, hq1, (bind_ok_iff ..).mpr ⟨(), q2, hq2, (bind_ok_iff ..).mpr ⟨(), q3, hq3,
      (bind_ok_iff ..).mpr ⟨(), q4, hq4, (bind_ok_iff ..).mpr ⟨(), q5, hq5, (bind_ok_iff ..).mpr ⟨(), q6, hq6,
      (bind_ok_iff ..).mpr ⟨(), q7, hq7, (bind_ok_iff ..).mpr ⟨(), q8, hq8, (bind_ok_iff ..).mpr ⟨(), q9, hq9,
      (bind_ok_iff ..).mpr ⟨(), q10, hq10, (bind_ok_iff ..).mpr ⟨(), q11, hq11, (bind_ok_iff ..).mpr ⟨(), q12, hq12,
      (bind_ok_iff ..).mpr ⟨(), q13, hq13, (bind_ok_iff ..).mpr ⟨(), q14, hq14, (bind_ok_iff ..).mpr ⟨(), q15, hq15,
      (bind_ok_iff ..).mpr ⟨(), q16, hq16, hq17⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have ⟨hSetup2, hCpPre, _, hInfos⟩ := cpi7_setup_safe_and_infos (h2 := agaveGuardedCpiHandler percProgId) (by omega) (by show buf.toNat ≤ STACK_MEM_HI.toNat; omega) (by show 0 < buf.toNat; omega) hAccs hSetup
  have hNonOv : cpiMkt1NonOverlapping sPre.mem (decodeCpiInvocation sPre.mem buf (buf + 152) 7 0 0 sPre.callerProgramId sPre.txDataAllocated) :=
    cpiMkt1NonOverlapping_of_disj (s0 := s0) hInfos hMktNW hDisj
  have hInv2 := sysInvokeSignedC_withCpi (h2 := agaveGuardedCpiHandler percProgId) hInv (by unfold agaveGuardedCpiHandler; simp only [hNonOv, ↓reduceIte, hCpPre, hCpi])
  have hCat : ∀ {m : SolanaM Unit} {f : Unit → SolanaM Unit} {st st1 st2 : SvmState},
      m st = .ok () st1 → f () st1 = .ok () st2 → (m >>= f) st = .ok () st2 := fun hm hf => (bind_ok_iff ..).mpr ⟨(), _, hm, hf⟩
  refine (bind_ok_iff ..).mpr ⟨a0, _, (loadU64_ok_iff ..).mpr ⟨hReads.1.symm, rfl⟩,
    (bind_ok_iff ..).mpr ⟨a1, _, (loadU64_ok_iff ..).mpr ⟨hReads.2.1.symm, rfl⟩,
    (bind_ok_iff ..).mpr ⟨a2, _, (loadU64_ok_iff ..).mpr ⟨hReads.2.2.1.symm, rfl⟩,
    (bind_ok_iff ..).mpr ⟨a3, _, (loadU64_ok_iff ..).mpr ⟨hReads.2.2.2.1.symm, rfl⟩,
    (bind_ok_iff ..).mpr ⟨a4, _, (loadU64_ok_iff ..).mpr ⟨hReads.2.2.2.2.1.symm, rfl⟩,
    (bind_ok_iff ..).mpr ⟨a5, _, (loadU64_ok_iff ..).mpr ⟨hReads.2.2.2.2.2.1.symm, rfl⟩,
    (bind_ok_iff ..).mpr ⟨a6, _, (loadU64_ok_iff ..).mpr ⟨hReads.2.2.2.2.2.2.symm, rfl⟩,
    (bind_ok_iff ..).mpr ⟨buf, _, (stackAlloc_ok_iff 560 buf { s0 with cpiHandler := agaveGuardedCpiHandler percProgId } { s0 with stackSp := buf, cpiHandler := agaveGuardedCpiHandler percProgId }).mpr ⟨by rw [h560]; exact hBEq, rfl⟩, ?_⟩⟩⟩⟩⟩⟩⟩⟩
  rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r1, hr1, hSetup2⟩; rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r2, hr2, hSetup2⟩
  rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r3, hr3, hSetup2⟩; rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r4, hr4, hSetup2⟩
  rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r5, hr5, hSetup2⟩; rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r6, hr6, hSetup2⟩
  rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r7, hr7, hSetup2⟩; rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r8, hr8, hSetup2⟩
  rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r9, hr9, hSetup2⟩; rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r10, hr10, hSetup2⟩
  rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r11, hr11, hSetup2⟩; rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r12, hr12, hSetup2⟩
  rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r13, hr13, hSetup2⟩; rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r14, hr14, hSetup2⟩
  rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r15, hr15, hSetup2⟩; rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r16, hr16, hr17⟩
  exact hCat hr1 <| hCat hr2 <| hCat hr3 <| hCat hr4 <| hCat hr5 <| hCat hr6 <| hCat hr7 <| hCat hr8 <| hCat hr9 <|
    hCat hr10 <| hCat hr11 <| hCat hr12 <| hCat hr13 <| hCat hr14 <| hCat hr15 <| hCat hr16 <| hCat hr17 <|
    (bind_ok_iff ..).mpr ⟨0, _, hInv2, (require_ok_iff ..).mpr ⟨rfl, rfl⟩⟩

private theorem cpiWithdrawInsurance_transport {percProg : AccountView} {accs7 amount mktKeyPtr cooldownPtr : UInt64} {bump : UInt8}
    {a0 a1 a2 a3 a4 a5 a6 : AccountView} {s0 s1 : SvmState} {percProgId : Pubkey}
    (hSpLo : 656 < s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : s0.cpiHandler = coreLinkedCpiHandler percProgId)
    (hReads : s0.readU64 (accs7 + 0) = a0 ∧ s0.readU64 (accs7 + 8) = a1 ∧ s0.readU64 (accs7 + 16) = a2 ∧
      s0.readU64 (accs7 + 24) = a3 ∧ s0.readU64 (accs7 + 32) = a4 ∧ s0.readU64 (accs7 + 40) = a5 ∧ s0.readU64 (accs7 + 48) = a6)
    (hAccs : ∀ a ∈ [a0, a1, a2, a3, a4, a5, a6], ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64)
    (hMktNW : a1.toNat + 88 + (s0.readU64 (a1 + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hDisj : ∀ a ∈ [a2, a3, a4, a5, a6], accSlotDisjointFrom s0 a (AccountView.dataPtr a1) (s0.readU64 (a1 + ABI.accDataLenOffset)).toNat)
    (hOk : InsuranceModule.cpiWithdrawInsurance percProg accs7 amount mktKeyPtr cooldownPtr bump s0 = .ok () s1) :
    InsuranceModule.cpiWithdrawInsurance percProg accs7 amount mktKeyPtr cooldownPtr bump { s0 with cpiHandler := agaveGuardedCpiHandler percProgId } =
      .ok () { s1 with cpiHandler := agaveGuardedCpiHandler percProgId } := by
  unfold InsuranceModule.cpiWithdrawInsurance at hOk ⊢
  replace hOk := peel_loadU64 hOk; replace hOk := peel_loadU64 hOk; replace hOk := peel_loadU64 hOk
  replace hOk := peel_loadU64 hOk; replace hOk := peel_loadU64 hOk; replace hOk := peel_loadU64 hOk; replace hOk := peel_loadU64 hOk
  rw [hReads.1, hReads.2.1, hReads.2.2.1, hReads.2.2.2.1, hReads.2.2.2.2.1, hReads.2.2.2.2.2.1, hReads.2.2.2.2.2.2] at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨buf, sA, hAl, hOk⟩; rcases (stackAlloc_ok_iff 656 buf s0 sA).mp hAl with ⟨hBEq, hsA⟩
  have h656 : ((656 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 656 := by decide
  rw [h656] at hBEq; subst hsA
  have hBNat : buf.toNat = s0.stackSp.toNat - 656 := by rw [hBEq, u64_sub_toNat_noWrap (by have : (656 : UInt64).toNat = 656 := rfl; omega)]; rfl
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h560 : (buf + 560).toNat = buf.toNat + 560 := u64_add_toNat_noWrap (by have : (560 : UInt64).toNat = 560 := rfl; omega)
  rcases (bind_ok_iff ..).mp hOk with ⟨_, q1, hq1, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, q2, hq2, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, q3, hq3, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, q4, hq4, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, q5, hq5, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, q6, hq6, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, q7, hq7, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, q8, hq8, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, q9, hq9, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, q10, hq10, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, q11, hq11, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, q12, hq12, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, q13, hq13, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, q14, hq14, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, q15, hq15, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, q16, hq16, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sPre, hq17, hTail⟩
  rcases (bind_ok_iff ..).mp hTail with ⟨sArr, sSeed, hSeeds, hInvReq⟩
  rcases (bind_ok_iff ..).mp hInvReq with ⟨rc, sInv, hInv, hReq⟩
  rcases (require_ok_iff ..).mp hReq with ⟨hRc0, hs1⟩; have hrcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hrcEq; subst hs1
  have hSetup : (do
      let metas := buf + 40; let infos := buf + 152; let data := buf + 544
      storeU8 data 0 IxOp.withdrawInsurance; storeU64 data 1 amount
      CPI.writeMeta metas a0 1 0; CPI.writeMeta (metas + 16) a1 1 0; CPI.writeMeta (metas + 32) a2 0 1
      CPI.writeMeta (metas + 48) a3 1 0; CPI.writeMeta (metas + 64) a4 0 0; CPI.writeMeta (metas + 80) a5 1 0; CPI.writeMeta (metas + 96) a6 0 0
      CPI.writeAccountInfo infos a0; CPI.writeAccountInfo (infos + 56) a1; CPI.writeAccountInfo (infos + 112) a2
      CPI.writeAccountInfo (infos + 168) a3; CPI.writeAccountInfo (infos + 224) a4; CPI.writeAccountInfo (infos + 280) a5; CPI.writeAccountInfo (infos + 336) a6
      CPI.writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9) { s0 with stackSp := buf } = .ok () sPre :=
    (bind_ok_iff ..).mpr ⟨(), q1, hq1, (bind_ok_iff ..).mpr ⟨(), q2, hq2, (bind_ok_iff ..).mpr ⟨(), q3, hq3,
      (bind_ok_iff ..).mpr ⟨(), q4, hq4, (bind_ok_iff ..).mpr ⟨(), q5, hq5, (bind_ok_iff ..).mpr ⟨(), q6, hq6,
      (bind_ok_iff ..).mpr ⟨(), q7, hq7, (bind_ok_iff ..).mpr ⟨(), q8, hq8, (bind_ok_iff ..).mpr ⟨(), q9, hq9,
      (bind_ok_iff ..).mpr ⟨(), q10, hq10, (bind_ok_iff ..).mpr ⟨(), q11, hq11, (bind_ok_iff ..).mpr ⟨(), q12, hq12,
      (bind_ok_iff ..).mpr ⟨(), q13, hq13, (bind_ok_iff ..).mpr ⟨(), q14, hq14, (bind_ok_iff ..).mpr ⟨(), q15, hq15,
      (bind_ok_iff ..).mpr ⟨(), q16, hq16, hq17⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have ⟨hSetup2, hCpPre, hSpPre, hInfos⟩ := cpi7_setup_safe_and_infos (h2 := agaveGuardedCpiHandler percProgId) (by omega) (by show buf.toNat ≤ STACK_MEM_HI.toNat; omega) (by show 0 < buf.toNat; omega) hAccs hSetup
  have hSeedSafe : SafeStep (inSpanNat (buf + 560) 96) 0 (writeInsPoolPdaSeeds (buf + 560) mktKeyPtr cooldownPtr bump) := by
    unfold writeInsPoolPdaSeeds
    have hA16 : (buf + 560 + 16).toNat = buf.toNat + 576 := by rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega), h560]; rfl
    have hA80 : (buf + 560 + 80).toNat = buf.toNat + 640 := by rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega), h560]; rfl
    have hI16 : ∀ x, inSpanNat (buf + 560 + 16) 64 x → inSpanNat (buf + 560) 96 x := fun x hx => by unfold inSpanNat at hx ⊢; omega
    have hI80 : ∀ x, inSpanNat (buf + 560 + 80) 16 x → inSpanNat (buf + 560) 96 x := fun x hx => by unfold inSpanNat at hx ⊢; omega
    apply safe_bind0 (safe_store64_span (by omega) (by decide) (fun _ h => h)); intro _
    apply safe_bind0 (safe_store8_span (by omega) (by decide) (fun _ h => h)); intro _
    apply safe_bind0 (safe_store64_span (by omega) (by decide) hI16); intro _
    apply safe_bind0 (safe_store64_span (by omega) (by decide) hI16); intro _
    apply safe_bind0 (safe_store64_span (by omega) (by decide) hI16); intro _
    apply safe_bind0 (safe_store64_span (by omega) (by decide) hI16); intro _
    apply safe_bind0 (safe_store64_span (by omega) (by decide) hI16); intro _
    apply safe_bind0 (safe_store64_span (by omega) (by decide) hI16); intro _
    apply safe_bind0 (safe_store64_span (by omega) (by decide) hI16); intro _
    apply safe_bind0 (safe_store64_span (by omega) (by decide) hI16); intro _
    apply safe_bind0 (safe_store64_span (by omega) (by decide) hI80); intro _
    apply safe_bind0 (safe_store64_span (by omega) (by decide) hI80); intro _
    exact (safe_prims _).1 _
  have ⟨hSeeds2, hCpSeed, _, _, hSeedMem⟩ := hSeedSafe sPre sArr sSeed (agaveGuardedCpiHandler percProgId) (by rw [hSpPre]; show 0 < buf.toNat; omega) (by rw [hSpPre]; show buf.toNat ≤ STACK_MEM_HI.toNat; omega) hSeeds
  have h152 : (buf + 152).toNat = buf.toNat + 152 := u64_add_toNat_noWrap (by have : (152 : UInt64).toNat = 152 := rfl; omega)
  have hInfosSeed : decodeCpiInfos sSeed.mem (buf + 152) 7 = decodeCpiInfos sPre.mem (buf + 152) 7 :=
    decodeCpiInfos_congr (buf + 152) 7 (by omega) fun x hx => hSeedMem x (fun hin => by unfold inSpanNat at hx hin; omega)
  have hNonOv : cpiMkt1NonOverlapping sSeed.mem (decodeCpiInvocation sSeed.mem buf (buf + 152) 7 sArr 1 sSeed.callerProgramId sSeed.txDataAllocated) :=
    cpiMkt1NonOverlapping_of_disj (s0 := s0) (hInfosSeed.trans hInfos) hMktNW hDisj
  have hInv2 := sysInvokeSignedC_withCpi (h2 := agaveGuardedCpiHandler percProgId) hInv (by unfold agaveGuardedCpiHandler; simp only [hNonOv, ↓reduceIte, hCpSeed, hCpPre, hCpi])
  have hCat : ∀ {m : SolanaM Unit} {f : Unit → SolanaM Unit} {st st1 st2 : SvmState},
      m st = .ok () st1 → f () st1 = .ok () st2 → (m >>= f) st = .ok () st2 := fun hm hf => (bind_ok_iff ..).mpr ⟨(), _, hm, hf⟩
  refine (bind_ok_iff ..).mpr ⟨a0, _, (loadU64_ok_iff ..).mpr ⟨hReads.1.symm, rfl⟩,
    (bind_ok_iff ..).mpr ⟨a1, _, (loadU64_ok_iff ..).mpr ⟨hReads.2.1.symm, rfl⟩,
    (bind_ok_iff ..).mpr ⟨a2, _, (loadU64_ok_iff ..).mpr ⟨hReads.2.2.1.symm, rfl⟩,
    (bind_ok_iff ..).mpr ⟨a3, _, (loadU64_ok_iff ..).mpr ⟨hReads.2.2.2.1.symm, rfl⟩,
    (bind_ok_iff ..).mpr ⟨a4, _, (loadU64_ok_iff ..).mpr ⟨hReads.2.2.2.2.1.symm, rfl⟩,
    (bind_ok_iff ..).mpr ⟨a5, _, (loadU64_ok_iff ..).mpr ⟨hReads.2.2.2.2.2.1.symm, rfl⟩,
    (bind_ok_iff ..).mpr ⟨a6, _, (loadU64_ok_iff ..).mpr ⟨hReads.2.2.2.2.2.2.symm, rfl⟩,
    (bind_ok_iff ..).mpr ⟨buf, _, (stackAlloc_ok_iff 656 buf { s0 with cpiHandler := agaveGuardedCpiHandler percProgId } { s0 with stackSp := buf, cpiHandler := agaveGuardedCpiHandler percProgId }).mpr ⟨by rw [h656]; exact hBEq, rfl⟩, ?_⟩⟩⟩⟩⟩⟩⟩⟩
  rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r1, hr1, hSetup2⟩; rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r2, hr2, hSetup2⟩
  rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r3, hr3, hSetup2⟩; rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r4, hr4, hSetup2⟩
  rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r5, hr5, hSetup2⟩; rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r6, hr6, hSetup2⟩
  rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r7, hr7, hSetup2⟩; rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r8, hr8, hSetup2⟩
  rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r9, hr9, hSetup2⟩; rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r10, hr10, hSetup2⟩
  rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r11, hr11, hSetup2⟩; rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r12, hr12, hSetup2⟩
  rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r13, hr13, hSetup2⟩; rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r14, hr14, hSetup2⟩
  rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r15, hr15, hSetup2⟩; rcases (bind_ok_iff ..).mp hSetup2 with ⟨_, r16, hr16, hr17⟩
  exact hCat hr1 <| hCat hr2 <| hCat hr3 <| hCat hr4 <| hCat hr5 <| hCat hr6 <| hCat hr7 <| hCat hr8 <| hCat hr9 <|
    hCat hr10 <| hCat hr11 <| hCat hr12 <| hCat hr13 <| hCat hr14 <| hCat hr15 <| hCat hr16 <| hCat hr17 <|
    (bind_ok_iff ..).mpr ⟨sArr, _, hSeeds2, (bind_ok_iff ..).mpr ⟨0, _, hInv2, (require_ok_iff ..).mpr ⟨rfl, rfl⟩⟩⟩

private theorem safe_bind_transport {W : UInt64 → Prop} {d : Nat} {α : Type} {m : SolanaM α} {f : α → SolanaM Unit}
    {s s' : SvmState} {h2 : VerifyCpiHandler}
    (hS : SafeStep W d m) (hLo : d < s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : (m >>= f) s = .ok () s')
    (hK : ∀ a s1, m s = .ok a s1 → s1.cpiHandler = s.cpiHandler →
      s.stackSp.toNat - d ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ s.stackSp.toNat →
      (∀ x, ¬ W x → s1.mem x = s.mem x) → f a s1 = .ok () s' →
      f a { s1 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) :
    (m >>= f) { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } := by
  rcases (bind_ok_iff ..).mp hOk with ⟨a, s1, hm, hf⟩
  have ⟨hm2, hCp, hL, hH, hM⟩ := hS s a s1 h2 hLo hHi hm
  exact (bind_ok_iff ..).mpr ⟨a, _, hm2, hK a s1 hm hCp hL hH hM hf⟩

private theorem peel_step0_transport {W : UInt64 → Prop} {α : Type} {m : SolanaM α} {f : α → SolanaM Unit}
    {s s' : SvmState} {h2 : VerifyCpiHandler} (hS : SafeStep W 0 m) (hLo : 0 < s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : (m >>= f) s = .ok () s')
    (hK : ∀ a s1, s1.cpiHandler = s.cpiHandler → s1.stackSp = s.stackSp →
      (∀ x, ¬ W x → s1.mem x = s.mem x) → f a s1 = .ok () s' →
      f a { s1 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) :
    (m >>= f) { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } :=
  safe_bind_transport hS hLo hHi hOk fun a s1 _ hCp hL hH hM hf => hK a s1 hCp (UInt64.toNat_inj.mp (by omega)) hM hf

private theorem log64_withCpi (a b c d e : UInt64) {s s' : SvmState} {h2 : VerifyCpiHandler}
    (h : log64 a b c d e s = .ok () s') : log64 a b c d e { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } := by
  unfold log64 sysLog64 at h ⊢; cases h; rfl

private theorem handleDeposit_transport {input : Ptr} {s s' : SvmState}
    {n : UInt64} {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hP0 : parseIxOnly input s = .ok (n, pool, ix, progId) s)
    (hC1 : AccountView.nextCursor pool s = .ok receipt s) (hC2 : AccountView.nextCursor receipt s = .ok owner s)
    (hC3 : AccountView.nextCursor owner s = .ok dex s) (hC4 : AccountView.nextCursor dex s = .ok mkt s)
    (hC5 : AccountView.nextCursor mkt s = .ok srcTok s) (hC6 : AccountView.nextCursor srcTok s = .ok mint s)
    (hC7 : AccountView.nextCursor mint s = .ok vaultPda s) (hC8 : AccountView.nextCursor vaultPda s = .ok tokProg s)
    (hC9 : AccountView.nextCursor tokProg s = .ok percProg s)
    (hCpi : s.cpiHandler = coreLinkedCpiHandler (accKey s percProg))
    (hLay : InsDepositCalleeLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg)
    (hOk : InsuranceModule.handleDeposit input s = .ok () s') :
    InsuranceModule.handleDeposit input { s with cpiHandler := agaveGuardedCpiHandler (accKey s percProg) } =
      .ok () { s' with cpiHandler := agaveGuardedCpiHandler (accKey s percProg) } := by
  let h2 := agaveGuardedCpiHandler (accKey s percProg)
  let W : UInt64 → Prop := fun x => x.toNat < STACK_MEM_HI.toNat ∨
    inSpanNat (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x ∨
    inSpanNat (AccountView.dataPtr receipt) InsRecOff.size.toNat x
  have hStkW : ∀ x, x.toNat < STACK_MEM_HI.toNat → W x := fun _ h => Or.inl h
  obtain ⟨hP, hRq, _, _, hL8, hL32, hL64, hPkEq, hAdd, hNext, hPIx, hLog⟩ := safe_prims W
  obtain ⟨hND, hIsW, hIsS, hDL, hChkP, hChkT⟩ := safe_common_checks W
  have hPData : (AccountView.dataPtr pool).toNat = pool.toNat + 88 := by have := hLay.1.poolMem.2; change (pool + 88).toNat = _; rw [u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
  have hRData : (AccountView.dataPtr receipt).toNat = receipt.toNat + 88 := by have := hLay.1.recMem.2; change (receipt + 88).toNat = _; rw [u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
  have hPSz : InsPoolOff.size.toNat = 152 := rfl; have hPTot : InsPoolOff.totalShares.toNat = 16 := rfl
  have hRSz : InsRecOff.size.toNat = 88 := rfl
  have hPoolTotNW : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ 2 ^ 64 := by
    have := hLay.1.poolMem.2; rw [u64_add_toNat_noWrap (by omega)]; omega
  have hRecNW : (AccountView.dataPtr receipt).toNat + InsRecOff.size.toNat ≤ 2 ^ 64 := by have := hLay.1.recMem.2; omega
  have hInRec : ∀ x, inSpanNat (AccountView.dataPtr receipt) InsRecOff.size.toNat x → W x := fun _ h => Or.inr (Or.inr h)
  have hInPoolTot : ∀ x, inSpanNat (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x → W x := fun _ h => Or.inr (Or.inl h)
  have hCur : ∀ {a b : AccountView} {f : AccountView → SolanaM Unit},
      AccountView.nextCursor a s = .ok b s → (AccountView.nextCursor a >>= f) s = .ok () s' →
      (f b s = .ok () s' → f b { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) →
      (AccountView.nextCursor a >>= f) { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } :=
    fun hC hB hK => by
      rcases (bind_ok_iff ..).mp hB with ⟨_, _, h1, hf⟩; rw [hC] at h1; cases h1
      exact (bind_ok_iff ..).mpr ⟨_, _, (hNext _ s _ s h2 (by omega) hSpHi hC).1, hK hf⟩
  unfold InsuranceModule.handleDeposit at hOk ⊢
  rcases (bind_ok_iff ..).mp hOk with ⟨⟨_, _, _, _⟩, _, hP0', hOk⟩; rw [hP0] at hP0'; cases hP0'
  refine (bind_ok_iff ..).mpr ⟨(n, pool, ix, progId), _, (hPIx input s (n, pool, ix, progId) s h2 (by omega) hSpHi hP0).1, ?_⟩
  have ⟨hNIx, hOk⟩ := peel_req hOk
  refine (bind_ok_iff ..).mpr ⟨(), _, (require_ok_iff ..).mpr ⟨hNIx, rfl⟩, ?_⟩
  apply hCur hC1 hOk; intro hOk; apply hCur hC2 hOk; intro hOk; apply hCur hC3 hOk; intro hOk
  apply hCur hC4 hOk; intro hOk; apply hCur hC5 hOk; intro hOk; apply hCur hC6 hOk; intro hOk
  apply hCur hC7 hOk; intro hOk; apply hCur hC8 hOk; intro hOk; apply hCur hC9 hOk; intro hOk
  -- Now everything down to `let accs7 ← stackAlloc 56; ...; cpiDepositInsurance` is a chain of `SafeStep W`!
  -- Step A: pure validation & reads (`drop = 0`)
  have hStep : ∀ {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {st : SvmState},
      SafeStep W 0 m → st.cpiHandler = s.cpiHandler → st.stackSp = s.stackSp → (∀ x, ¬ W x → st.mem x = s.mem x) →
      (m >>= f) st = .ok () s' →
      (∀ a st1, st1.cpiHandler = s.cpiHandler → st1.stackSp = s.stackSp → (∀ x, ¬ W x → st1.mem x = s.mem x) →
        f a st1 = .ok () s' → f a { st1 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) →
      (m >>= f) { st with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } :=
    fun hS hCp hSp hMem hm hK => peel_step0_transport hS (by rw [hSp]; omega) (by rw [hSp]; omega) hm
      fun a st1 hCp1 hSp1 hM1 hf => hK a st1 (hCp1.trans hCp) (hSp1.trans hSp) (fun x hw => (hM1 x hw).trans (hMem x hw)) hf
  have hDrop : ∀ {d : Nat} {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {st : SvmState} {lo : Nat},
      SafeStep W d m → lo < st.stackSp.toNat → d ≤ lo → st.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      st.cpiHandler = s.cpiHandler → (∀ x, ¬ W x → st.mem x = s.mem x) → (m >>= f) st = .ok () s' →
      (∀ a st1, m st = .ok a st1 → st1.cpiHandler = s.cpiHandler → lo - d < st1.stackSp.toNat → st1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        (∀ x, ¬ W x → st1.mem x = s.mem x) → f a st1 = .ok () s' → f a { st1 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) →
      (m >>= f) { st with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } :=
    fun hS hLo hD hHi hCp hMem hm hK => safe_bind_transport hS (by omega) hHi hm
      fun a st1 hm1 hCp1 hL1 hH1 hM1 hf => hK a st1 hm1 (hCp1.trans hCp) (by omega) (by omega) (fun x hw => (hM1 x hw).trans (hMem x hw)) hf
  have hS0 : s.cpiHandler = s.cpiHandler := rfl; have hSp0 : s.stackSp = s.stackSp := rfl; have hM0 : ∀ x, ¬ W x → s.mem x = s.mem x := fun _ _ => rfl
  -- Peel step-by-step using `hStep` / `hDrop` (fast & linear!)
  apply hStep (hND _) hS0 hSp0 hM0 hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hIsW _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hIsW _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hIsS _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hIsW _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hIsW _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hIsW _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hIsW _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hChkP _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hChkT _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hL64 _ _) hCp hSp hMem hOk; intro amount _ hCp hSp hMem hOk
  apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hPkEq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hPkEq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hPkEq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hPkEq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hPkEq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hDL _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hL32 _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hL8 _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hL64 _ _) hCp hSp hMem hOk; intro ins _ hCp hSp hMem hOk
  apply hStep (hL64 _ _) hCp hSp hMem hOk; intro fronted _ hCp hSp hMem hOk
  apply hStep (hAdd _ _) hCp hSp hMem hOk; intro nav _ hCp hSp hMem hOk
  have hL16 : ∀ p o, SafeStep W 0 (loadU16 p o) := fun p o =>
    safe_of_pure (fun _ _ _ h => ((loadU16_ok_iff ..).mp h).2)
      (fun _ _ _ _ h => by rcases (loadU16_ok_iff ..).mp h with ⟨rfl, rfl⟩; rfl)
  apply hStep (hL16 _ _) hCp hSp hMem hOk; intro maxFrontBps _ hCp hSp hMem hOk
  apply hDrop (safe_mulDiv64 hStkW _ _ _) (lo := 672) (by rw [hSp]; omega) (by decide) (by rw [hSp]; omega) hCp hMem hOk
  intro maxF _ _ hCp hLo hHi hMem hOk
  apply hDrop (hRq _ _) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ _ _ hCp hLo hHi hMem hOk
  apply hDrop (hPkEq _ _) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ _ _ hCp hLo hHi hMem hOk
  apply hDrop (hRq _ _) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ _ _ hCp hLo hHi hMem hOk
  apply hDrop (hDL _) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ _ _ hCp hLo hHi hMem hOk
  apply hDrop (hRq _ _) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ _ _ hCp hLo hHi hMem hOk
  apply hDrop (hL32 _ _) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro rMagic stR _ hCp hLo hHi hMem hOk
  let kAfterRec : SolanaM Unit := do
    let totSh ← loadU64 (AccountView.dataPtr pool) InsPoolOff.totalShares
    let (minted, newTotSh) ←
      if totSh == 0 then do
        SolanaM.require (amount > DEAD_INS_SHARES) PErr.invalidParams; let nTot ← checkedAdd64 nav amount; pure (amount - DEAD_INS_SHARES, nTot)
      else do
        SolanaM.require (nav > 0) IErr.poolWipedOut; let m ← Math.mulDiv64 amount totSh nav; SolanaM.require (m > 0) PErr.invalidParams
        let nTot ← checkedAdd64 totSh m; pure (m, nTot)
    let newRecSh ← checkedAdd64 (← loadU64 (AccountView.dataPtr receipt) InsRecOff.shares) minted
    let curSlot ← InsuranceModule.getClockSlot
    let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
    storeU64 (AccountView.dataPtr pool) InsPoolOff.totalShares newTotSh
    storeU64 (AccountView.dataPtr receipt) InsRecOff.shares newRecSh
    storeU32 (AccountView.dataPtr receipt) InsRecOff.lastDepositBucket curBucket.toUInt32
    let accs7 ← stackAlloc 56
    storeU64 accs7 0 dex; storeU64 accs7 8 mkt; storeU64 accs7 16 owner; storeU64 accs7 24 srcTok
    storeU64 accs7 32 mint; storeU64 accs7 40 vaultPda; storeU64 accs7 48 tokProg
    InsuranceModule.cpiDepositInsurance percProg accs7 amount
    log64 EVT_INS_DEPOSIT amount minted newTotSh nav
  suffices hAfterRec : ∀ st : SvmState, st.cpiHandler = s.cpiHandler → 664 < st.stackSp.toNat → st.stackSp.toNat ≤ STACK_MEM_HI.toNat → (∀ x, ¬ W x → st.mem x = s.mem x) →
      kAfterRec st = .ok () s' → kAfterRec { st with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } by
    dsimp only at hOk ⊢
    by_cases hrm : (rMagic == 0) = true
    · simp only [hrm, ↓reduceIte] at hOk ⊢
      have h0 : AccountView.dataPtr receipt + 0 = AccountView.dataPtr receipt := u64_add_0 _
      have hNW11 : (InsRecOff.size >>> 3).toNat = 11 := by decide
      have hP16 : (AccountView.dataPtr receipt + InsRecOff.pool).toNat = (AccountView.dataPtr receipt).toNat + 16 := by rw [u64_add_toNat_noWrap (by have : InsRecOff.pool.toNat = 16 := rfl; omega)]; rfl
      have hO48 : (AccountView.dataPtr receipt + InsRecOff.owner).toNat = (AccountView.dataPtr receipt).toNat + 48 := by rw [u64_add_toNat_noWrap (by have : InsRecOff.owner.toNat = 48 := rfl; omega)]; rfl
      apply hDrop (hIsS _) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ _ _ hCp hLo hHi hMem hOk
      apply hDrop (hRq _ _) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ _ _ hCp hLo hHi hMem hOk
      apply hDrop (safe_zeroWords_in (by rw [h0, hNW11]; omega) (by rw [hNW11]; decide) fun x hx => hInRec x (by unfold inSpanNat at hx ⊢; rw [h0, hNW11] at hx; omega)) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ _ _ hCp hLo hHi hMem hOk
      apply hDrop (safe_store32_span hRecNW (by decide) hInRec) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ _ _ hCp hLo hHi hMem hOk
      apply hDrop (safe_pubkeyCopy_in (by omega) fun x hx => hInRec x (by unfold inSpanNat at hx ⊢; omega)) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ _ _ hCp hLo hHi hMem hOk
      apply hDrop (safe_pubkeyCopy_in (by omega) fun x hx => hInRec x (by unfold inSpanNat at hx ⊢; omega)) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ stJ _ hCp hLo hHi hMem hOk
      exact hAfterRec stJ hCp hLo hHi hMem hOk
    · simp only [hrm, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      apply hDrop (hRq _ _) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ _ _ hCp hLo hHi hMem hOk
      apply hDrop (hPkEq _ _) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ _ _ hCp hLo hHi hMem hOk
      apply hDrop (hRq _ _) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ _ _ hCp hLo hHi hMem hOk
      apply hDrop (hPkEq _ _) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ _ _ hCp hLo hHi hMem hOk
      apply hDrop (hRq _ _) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ stJ _ hCp hLo hHi hMem hOk
      exact hAfterRec stJ hCp hLo hHi hMem hOk
  intro st hCp hLo hHi hMem hOk; dsimp only [kAfterRec] at hOk ⊢
  apply hDrop (hL64 _ _) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro totSh stM _ hCp hLo hHi hMem hOk
  let kAfterMint (minted newTotSh : UInt64) : SolanaM Unit := do
    let newRecSh ← checkedAdd64 (← loadU64 (AccountView.dataPtr receipt) InsRecOff.shares) minted
    let curSlot ← InsuranceModule.getClockSlot
    let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
    storeU64 (AccountView.dataPtr pool) InsPoolOff.totalShares newTotSh
    storeU64 (AccountView.dataPtr receipt) InsRecOff.shares newRecSh
    storeU32 (AccountView.dataPtr receipt) InsRecOff.lastDepositBucket curBucket.toUInt32
    let accs7 ← stackAlloc 56
    storeU64 accs7 0 dex; storeU64 accs7 8 mkt; storeU64 accs7 16 owner; storeU64 accs7 24 srcTok
    storeU64 accs7 32 mint; storeU64 accs7 40 vaultPda; storeU64 accs7 48 tokProg
    InsuranceModule.cpiDepositInsurance percProg accs7 amount
    log64 EVT_INS_DEPOSIT amount minted newTotSh nav
  suffices hAfterMint : ∀ (minted newTotSh : UInt64) (st1 : SvmState),
      st1.cpiHandler = s.cpiHandler → 656 < st1.stackSp.toNat → st1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (∀ x, ¬ W x → st1.mem x = s.mem x) →
      kAfterMint minted newTotSh st1 = .ok () s' → kAfterMint minted newTotSh { st1 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } by
    by_cases hts0 : (totSh == 0) = true
    · simp only [hts0, ↓reduceIte] at hOk ⊢
      apply hDrop (hRq _ _) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ _ _ hCp hLo hHi hMem hOk
      apply hDrop (hAdd _ _) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro nTot st1 _ hCp hLo hHi hMem hOk
      exact hAfterMint (amount - DEAD_INS_SHARES) nTot st1 hCp (by omega) hHi hMem hOk
    · simp only [hts0, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      apply hDrop (hRq _ _) (lo := 664) hLo (by decide) hHi hCp hMem hOk; intro _ _ _ hCp hLo hHi hMem hOk
      apply hDrop (safe_mulDiv64 hStkW _ _ _) (lo := 664) hLo (by decide) hHi hCp hMem hOk
      intro m st1 _ hCp hLo1 hHi1 hMem hOk
      apply hDrop (hRq _ _) (lo := 656) hLo1 (by decide) hHi1 hCp hMem hOk; intro _ st1' _ hCp hLo1 hHi1 hMem hOk
      apply hDrop (hAdd _ _) (lo := 656) hLo1 (by decide) hHi1 hCp hMem hOk; intro nTot st1'' _ hCp hLo1 hHi1 hMem hOk
      exact hAfterMint m nTot st1'' hCp hLo1 hHi1 hMem hOk
  intro minted newTotSh st1 hCp hLo1 hHi1 hMem hOk; dsimp only [kAfterMint] at hOk ⊢
  apply hDrop (hL64 _ _) (lo := 656) hLo1 (by decide) hHi1 hCp hMem hOk; intro _ st1' _ hCp hLo1 hHi1 hMem hOk
  apply hDrop (hAdd _ _) (lo := 656) hLo1 (by decide) hHi1 hCp hMem hOk
  intro newRecSh st2 _ hCp hLo2 hHi2 hMem hOk
  apply hDrop (safe_getClockSlot hStkW) (lo := 656) hLo2 (by decide) hHi2 hCp hMem hOk
  intro curSlot st3 _ hCp hLo3 hHi3 hMem hOk
  have hS_PT : SafeStep W 0 (storeU64 (AccountView.dataPtr pool) InsPoolOff.totalShares newTotSh) := fun st _ st' h2' _ _ ho => by
    rw [storeU64_ok_iff] at ho; subst ho
    exact ⟨by rw [storeU64_ok_iff, writeU64_withCpi], rfl, by change st.stackSp.toNat - 0 ≤ st.stackSp.toNat; omega, Nat.le_refl _,
      fun x hW => mem_writeU64_outside_span _ _ x _ hPoolTotNW fun hin => hW (hInPoolTot x ⟨hin.1, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)⟩
  apply hDrop hS_PT (lo := 616) hLo3 (by decide) hHi3 hCp hMem hOk; intro _ st4 _ hCp hLo4 hHi4 hMem hOk
  apply hDrop (safe_store64_span hRecNW (by decide) hInRec) (lo := 616) hLo4 (by decide) hHi4 hCp hMem hOk; intro _ st5 _ hCp hLo5 hHi5 hMem hOk
  apply hDrop (safe_store32_span hRecNW (by decide) hInRec) (lo := 616) hLo5 (by decide) hHi5 hCp hMem hOk; intro _ st6 _ hCp hLo6 hHi6 hMem hOk
  -- Build `accs7` (56B stack) and invoke `cpiDepositInsurance` + `log64`!
  have ⟨hAccs7Safe, hAccs7Read⟩ := accs7_build_safe hStkW dex mkt owner srcTok mint vaultPda tokProg
  have hSplitA : ((do let a ← stackAlloc 56; storeU64 a 0 dex; storeU64 a 8 mkt; storeU64 a 16 owner; storeU64 a 24 srcTok; storeU64 a 32 mint; storeU64 a 40 vaultPda; storeU64 a 48 tokProg; pure a) >>= fun accs7 => do
      InsuranceModule.cpiDepositInsurance percProg accs7 amount; log64 EVT_INS_DEPOSIT amount minted newTotSh nav) st6 = .ok () s' := by
    rcases (bind_ok_iff ..).mp hOk with ⟨a, t0, hAl, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, t1, h1, hOk⟩
    rcases (bind_ok_iff ..).mp hOk with ⟨_, t2, h2, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, t3, h3, hOk⟩
    rcases (bind_ok_iff ..).mp hOk with ⟨_, t4, h4, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, t5, h5, hOk⟩
    rcases (bind_ok_iff ..).mp hOk with ⟨_, t6, h6, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, t7, h7, hTail⟩
    exact (bind_ok_iff ..).mpr ⟨a, t7, (bind_ok_iff ..).mpr ⟨a, t0, hAl, (bind_ok_iff ..).mpr ⟨(), t1, h1, (bind_ok_iff ..).mpr ⟨(), t2, h2,
      (bind_ok_iff ..).mpr ⟨(), t3, h3, (bind_ok_iff ..).mpr ⟨(), t4, h4, (bind_ok_iff ..).mpr ⟨(), t5, h5, (bind_ok_iff ..).mpr ⟨(), t6, h6,
      (bind_ok_iff ..).mpr ⟨(), t7, h7, rfl⟩⟩⟩⟩⟩⟩⟩⟩, hTail⟩
  have hGoalA : ((do let a ← stackAlloc 56; storeU64 a 0 dex; storeU64 a 8 mkt; storeU64 a 16 owner; storeU64 a 24 srcTok; storeU64 a 32 mint; storeU64 a 40 vaultPda; storeU64 a 48 tokProg; pure a) >>= fun accs7 => do
      InsuranceModule.cpiDepositInsurance percProg accs7 amount; log64 EVT_INS_DEPOSIT amount minted newTotSh nav) { st6 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } := by
    apply hDrop hAccs7Safe (lo := 616) hLo6 (by decide) hHi6 hCp hMem hSplitA
    intro accs7 st7 hBuild hCp7 hLo7 hHi7 hMem7 hTail
    have hReads := hAccs7Read st6 accs7 st7 (by omega) hHi6 hBuild
    rcases (bind_ok_iff ..).mp hTail with ⟨⟨⟩, st8, hCpiCall, hLogOk⟩
    have hAccDlEq : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg],
        st7.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := fun a ha => by
      have hP := hLay.1.cpiDisjPool a ha; have hR := hLay.1.cpiDisjRec a ha
      have h80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; have := hP.2.2.1; omega)]; rfl
      exact readU64_eq_of_memEqRange (by have := hP.2.2.1; omega) fun x hx => hMem7 x fun hw => by
        unfold inSpan at hx; have h8 : (8 : UInt64).toNat = 8 := rfl
        rcases hw with hStk | hPl | hRc
        · have := hP.1; omega
        · unfold inSpanNat at hPl; rcases hP.2.2.2 with h | h <;> omega
        · unfold inSpanNat at hRc; rcases hR.2.2.2 with h | h <;> omega
    have hCpi2 := cpiDepositInsurance_transport (percProgId := accKey s percProg) (a0 := dex) (a1 := mkt) (a2 := owner) (a3 := srcTok) (a4 := mint) (a5 := vaultPda) (a6 := tokProg)
      hLo7 hHi7 (hCp7.trans hCpi) hReads
      (fun a ha => ⟨hLay.2.1 a ha, by have := (hLay.1.cpiDisjPool a ha).2.2.1; omega⟩)
      (by rw [hAccDlEq mkt (by simp)]; have := (hLay.1.cpiDisjPool mkt (by simp)).2.2.1; omega)
      (fun a ha => by
        have hM : a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp
        have hD := hLay.2.2 a ha; unfold accSlotDisjointFrom at hD ⊢; rw [hAccDlEq a hM, hAccDlEq mkt (by simp)]; exact hD) hCpiCall
    exact (bind_ok_iff ..).mpr ⟨(), _, hCpi2, log64_withCpi _ _ _ _ _ hLogOk⟩
  rcases (bind_ok_iff ..).mp hGoalA with ⟨a, t7, hB, hTail⟩
  rcases (bind_ok_iff ..).mp hB with ⟨a', t0, hAl, hB⟩; rcases (bind_ok_iff ..).mp hB with ⟨_, t1, h1, hB⟩
  rcases (bind_ok_iff ..).mp hB with ⟨_, t2, h2', hB⟩; rcases (bind_ok_iff ..).mp hB with ⟨_, t3, h3, hB⟩
  rcases (bind_ok_iff ..).mp hB with ⟨_, t4, h4, hB⟩; rcases (bind_ok_iff ..).mp hB with ⟨_, t5, h5, hB⟩
  rcases (bind_ok_iff ..).mp hB with ⟨_, t6, h6, hB⟩; rcases (bind_ok_iff ..).mp hB with ⟨_, t7', h7, hPu⟩
  rcases (pure_ok_iff ..).mp hPu with ⟨haEq, htEq⟩; rw [haEq, htEq] at hTail
  exact (bind_ok_iff ..).mpr ⟨a', t0, hAl, (bind_ok_iff ..).mpr ⟨(), t1, h1, (bind_ok_iff ..).mpr ⟨(), t2, h2',
    (bind_ok_iff ..).mpr ⟨(), t3, h3, (bind_ok_iff ..).mpr ⟨(), t4, h4, (bind_ok_iff ..).mpr ⟨(), t5, h5,
    (bind_ok_iff ..).mpr ⟨(), t6, h6, (bind_ok_iff ..).mpr ⟨(), t7', h7, hTail⟩⟩⟩⟩⟩⟩⟩⟩

private theorem handleWithdraw_transport {input : Ptr} {s s' : SvmState}
    {n : UInt64} {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hSpLo : 760 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hP0 : parseIxOnly input s = .ok (n, pool, ix, progId) s)
    (hC1 : AccountView.nextCursor pool s = .ok receipt s) (hC2 : AccountView.nextCursor receipt s = .ok owner s)
    (hC3 : AccountView.nextCursor owner s = .ok dex s) (hC4 : AccountView.nextCursor dex s = .ok mkt s)
    (hC5 : AccountView.nextCursor mkt s = .ok destTok s) (hC6 : AccountView.nextCursor destTok s = .ok mint s)
    (hC7 : AccountView.nextCursor mint s = .ok vaultPda s) (hC8 : AccountView.nextCursor vaultPda s = .ok tokProg s)
    (hC9 : AccountView.nextCursor tokProg s = .ok percProg s)
    (hCpi : s.cpiHandler = coreLinkedCpiHandler (accKey s percProg))
    (hLay : InsWithdrawCalleeLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
    (hOk : InsuranceModule.handleWithdraw input s = .ok () s') :
    InsuranceModule.handleWithdraw input { s with cpiHandler := agaveGuardedCpiHandler (accKey s percProg) } =
      .ok () { s' with cpiHandler := agaveGuardedCpiHandler (accKey s percProg) } := by
  let h2 := agaveGuardedCpiHandler (accKey s percProg)
  let W : UInt64 → Prop := fun x => x.toNat < STACK_MEM_HI.toNat ∨
    inSpanNat (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x ∨
    inSpanNat (AccountView.dataPtr receipt + InsRecOff.shares) 8 x
  have hStkW : ∀ x, x.toNat < STACK_MEM_HI.toNat → W x := fun _ h => Or.inl h
  obtain ⟨hP, hRq, _, _, hL8, hL32, hL64, hPkEq, hAdd, hNext, hPIx, hLog⟩ := safe_prims W
  obtain ⟨hND, hIsW, hIsS, hDL, hChkP, hChkT⟩ := safe_common_checks W
  have hPData : (AccountView.dataPtr pool).toNat = pool.toNat + 88 := by have := hLay.1.poolMem.2; change (pool + 88).toNat = _; rw [u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
  have hRData : (AccountView.dataPtr receipt).toNat = receipt.toNat + 88 := by have := hLay.1.recMem.2; change (receipt + 88).toNat = _; rw [u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
  have hPSz : InsPoolOff.size.toNat = 152 := rfl; have hPTot : InsPoolOff.totalShares.toNat = 16 := rfl
  have hRSz : InsRecOff.size.toNat = 88 := rfl; have hRSh : InsRecOff.shares.toNat = 8 := rfl
  have hPoolTotNW : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ 2 ^ 64 := by
    have := hLay.1.poolMem.2; rw [u64_add_toNat_noWrap (by omega)]; omega
  have hRecShNW : (AccountView.dataPtr receipt + InsRecOff.shares).toNat + 8 ≤ 2 ^ 64 := by
    have := hLay.1.recMem.2; rw [u64_add_toNat_noWrap (by omega)]; omega
  have hCur : ∀ {a b : AccountView} {f : AccountView → SolanaM Unit},
      AccountView.nextCursor a s = .ok b s → (AccountView.nextCursor a >>= f) s = .ok () s' →
      (f b s = .ok () s' → f b { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) →
      (AccountView.nextCursor a >>= f) { s with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } :=
    fun hC hB hK => by
      rcases (bind_ok_iff ..).mp hB with ⟨_, _, h1, hf⟩; rw [hC] at h1; cases h1
      exact (bind_ok_iff ..).mpr ⟨_, _, (hNext _ s _ s h2 (by omega) hSpHi hC).1, hK hf⟩
  unfold InsuranceModule.handleWithdraw at hOk ⊢
  rcases (bind_ok_iff ..).mp hOk with ⟨⟨_, _, _, _⟩, _, hP0', hOk⟩; rw [hP0] at hP0'; cases hP0'
  refine (bind_ok_iff ..).mpr ⟨(n, pool, ix, progId), _, (hPIx input s (n, pool, ix, progId) s h2 (by omega) hSpHi hP0).1, ?_⟩
  have ⟨hNIx, hOk⟩ := peel_req hOk
  refine (bind_ok_iff ..).mpr ⟨(), _, (require_ok_iff ..).mpr ⟨hNIx, rfl⟩, ?_⟩
  apply hCur hC1 hOk; intro hOk; apply hCur hC2 hOk; intro hOk; apply hCur hC3 hOk; intro hOk
  apply hCur hC4 hOk; intro hOk; apply hCur hC5 hOk; intro hOk; apply hCur hC6 hOk; intro hOk
  apply hCur hC7 hOk; intro hOk; apply hCur hC8 hOk; intro hOk; apply hCur hC9 hOk; intro hOk
  have hStep : ∀ {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {st : SvmState},
      SafeStep W 0 m → st.cpiHandler = s.cpiHandler → st.stackSp = s.stackSp → (∀ x, ¬ W x → st.mem x = s.mem x) →
      (m >>= f) st = .ok () s' →
      (∀ a st1, st1.cpiHandler = s.cpiHandler → st1.stackSp = s.stackSp → (∀ x, ¬ W x → st1.mem x = s.mem x) →
        f a st1 = .ok () s' → f a { st1 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) →
      (m >>= f) { st with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } :=
    fun hS hCp hSp hMem hm hK => peel_step0_transport hS (by rw [hSp]; omega) (by rw [hSp]; omega) hm
      fun a st1 hCp1 hSp1 hM1 hf => hK a st1 (hCp1.trans hCp) (hSp1.trans hSp) (fun x hw => (hM1 x hw).trans (hMem x hw)) hf
  have hDrop : ∀ {d : Nat} {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {st : SvmState} {lo : Nat},
      SafeStep W d m → lo < st.stackSp.toNat → d ≤ lo → st.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      st.cpiHandler = s.cpiHandler → (∀ x, ¬ W x → st.mem x = s.mem x) → (m >>= f) st = .ok () s' →
      (∀ a st1, m st = .ok a st1 → st1.cpiHandler = s.cpiHandler → lo - d < st1.stackSp.toNat → st1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        (∀ x, ¬ W x → st1.mem x = s.mem x) → f a st1 = .ok () s' → f a { st1 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 }) →
      (m >>= f) { st with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } :=
    fun hS hLo hD hHi hCp hMem hm hK => safe_bind_transport hS (by omega) hHi hm
      fun a st1 hm1 hCp1 hL1 hH1 hM1 hf => hK a st1 hm1 (hCp1.trans hCp) (by omega) (by omega) (fun x hw => (hM1 x hw).trans (hMem x hw)) hf
  have hS0 : s.cpiHandler = s.cpiHandler := rfl; have hSp0 : s.stackSp = s.stackSp := rfl; have hM0 : ∀ x, ¬ W x → s.mem x = s.mem x := fun _ _ => rfl
  apply hStep (hND _) hS0 hSp0 hM0 hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hND _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hIsW _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hIsW _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hIsS _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hChkP _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hPkEq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hPkEq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hPkEq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hPkEq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hPkEq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hDL _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hL32 _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hPkEq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hPkEq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk; apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hL64 _ _) hCp hSp hMem hOk; intro burnShares _ hCp hSp hMem hOk
  apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hL64 _ _) hCp hSp hMem hOk; intro curSh _ hCp hSp hMem hOk
  apply hStep (hL64 _ _) hCp hSp hMem hOk; intro totSh _ hCp hSp hMem hOk
  apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hRq _ _) hCp hSp hMem hOk; intro _ _ hCp hSp hMem hOk
  apply hStep (hL64 _ _) hCp hSp hMem hOk; intro cd stCd hCp hSp hMem hOk
  let kAfterCd : SolanaM Unit := do
    let ins ←
      if (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) &&
         (← AccountView.dataLen mkt) >= MktOff.size &&
         (← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET then
        loadU64 (AccountView.dataPtr mkt) MktOff.insurance
      else pure 0
    let payout ← Math.mulDiv64 burnShares ins totSh
    storeU64 (AccountView.dataPtr receipt) InsRecOff.shares (curSh - burnShares)
    storeU64 (AccountView.dataPtr pool) InsPoolOff.totalShares (totSh - burnShares)
    if payout > 0 then
      SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable destTok) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable vaultPda) Err.invalidAccountData
      CPI.checkTokenProg tokProg
      let accs7 ← stackAlloc 56
      storeU64 accs7 0 dex; storeU64 accs7 8 mkt; storeU64 accs7 16 pool; storeU64 accs7 24 destTok
      storeU64 accs7 32 mint; storeU64 accs7 40 vaultPda; storeU64 accs7 48 tokProg
      let bump ← loadU8 (AccountView.dataPtr pool) InsPoolOff.bump
      InsuranceModule.cpiWithdrawInsurance percProg accs7 payout (AccountView.keyPtr mkt) (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) bump
    log64 EVT_INS_WITHDRAW burnShares payout (totSh - burnShares) ins
  suffices hAfterCd : ∀ st1 : SvmState, st1.cpiHandler = s.cpiHandler → 720 < st1.stackSp.toNat → st1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (∀ x, ¬ W x → st1.mem x = s.mem x) →
      kAfterCd st1 = .ok () s' → kAfterCd { st1 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } by
    dsimp only at hOk ⊢
    by_cases hcd : cd > 0
    · simp only [hcd, ↓reduceIte] at hOk ⊢
      apply hDrop (safe_getClockSlot hStkW) (lo := 760) (by rw [hSp]; omega) (by decide) (by rw [hSp]; omega) hCp hMem hOk
      intro curSlot st1 _ hCp hLo1 hHi1 hMem hOk
      apply hDrop (hL32 _ _) (lo := 720) hLo1 (by decide) hHi1 hCp hMem hOk; intro _ st1' _ hCp hLo1 hHi1 hMem hOk
      apply hDrop (hAdd _ _) (lo := 720) hLo1 (by decide) hHi1 hCp hMem hOk; intro _ st1'' _ hCp hLo1 hHi1 hMem hOk
      apply hDrop (hRq _ _) (lo := 720) hLo1 (by decide) hHi1 hCp hMem hOk; intro _ st1''' _ hCp hLo1 hHi1 hMem hOk
      exact hAfterCd st1''' hCp hLo1 hHi1 hMem hOk
    · simp only [hcd, ↓reduceIte] at hOk ⊢
      exact hAfterCd stCd hCp (by rw [hSp]; omega) (by rw [hSp]; omega) hMem hOk
  intro st1 hCp hLo1 hHi1 hMem hOk; dsimp only [kAfterCd] at hOk ⊢
  apply hDrop (hPkEq _ _) (lo := 720) hLo1 (by decide) hHi1 hCp hMem hOk; intro c1 st1a _ hCp hLo1 hHi1 hMem hOk
  apply hDrop (hDL _) (lo := 720) hLo1 (by decide) hHi1 hCp hMem hOk; intro c2 st1b _ hCp hLo1 hHi1 hMem hOk
  apply hDrop (hL32 _ _) (lo := 720) hLo1 (by decide) hHi1 hCp hMem hOk; intro c3 st1c _ hCp hLo1 hHi1 hMem hOk
  let kAfterIns (ins : UInt64) : SolanaM Unit := do
    let payout ← Math.mulDiv64 burnShares ins totSh
    storeU64 (AccountView.dataPtr receipt) InsRecOff.shares (curSh - burnShares)
    storeU64 (AccountView.dataPtr pool) InsPoolOff.totalShares (totSh - burnShares)
    if payout > 0 then
      SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable destTok) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable vaultPda) Err.invalidAccountData
      CPI.checkTokenProg tokProg
      let accs7 ← stackAlloc 56
      storeU64 accs7 0 dex; storeU64 accs7 8 mkt; storeU64 accs7 16 pool; storeU64 accs7 24 destTok
      storeU64 accs7 32 mint; storeU64 accs7 40 vaultPda; storeU64 accs7 48 tokProg
      let bump ← loadU8 (AccountView.dataPtr pool) InsPoolOff.bump
      InsuranceModule.cpiWithdrawInsurance percProg accs7 payout (AccountView.keyPtr mkt) (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) bump
    log64 EVT_INS_WITHDRAW burnShares payout (totSh - burnShares) ins
  suffices hAfterIns : ∀ (ins : UInt64) (st2 : SvmState), st2.cpiHandler = s.cpiHandler → 720 < st2.stackSp.toNat → st2.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (∀ x, ¬ W x → st2.mem x = s.mem x) →
      kAfterIns ins st2 = .ok () s' → kAfterIns ins { st2 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } by
    by_cases hLive : ((c1 && decide (c2 ≥ MktOff.size)) && (c3 == MAGIC_MARKET)) = true
    · simp only [hLive, ↓reduceIte] at hOk ⊢
      apply hDrop (hL64 _ _) (lo := 720) hLo1 (by decide) hHi1 hCp hMem hOk; intro ins st2 _ hCp hLo2 hHi2 hMem hOk
      exact hAfterIns ins st2 hCp hLo2 hHi2 hMem hOk
    · simp only [hLive, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      exact hAfterIns 0 st1c hCp hLo1 hHi1 hMem hOk
  intro ins st2 hCp hLo2 hHi2 hMem hOk; dsimp only [kAfterIns] at hOk ⊢
  apply hDrop (safe_mulDiv64 hStkW _ _ _) (lo := 720) hLo2 (by decide) hHi2 hCp hMem hOk
  intro payout st3 _ hCp hLo3 hHi3 hMem hOk
  have hS_RS : SafeStep W 0 (storeU64 (AccountView.dataPtr receipt) InsRecOff.shares (curSh - burnShares)) := fun st _ st' _ _ _ ho => by
    rw [storeU64_ok_iff] at ho; subst ho
    exact ⟨by rw [storeU64_ok_iff, writeU64_withCpi], rfl, by change st.stackSp.toNat - 0 ≤ st.stackSp.toNat; omega, Nat.le_refl _,
      fun x hW => mem_writeU64_outside_span _ _ x _ hRecShNW fun hin => hW (Or.inr (Or.inr ⟨hin.1, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩))⟩
  have hS_PT : SafeStep W 0 (storeU64 (AccountView.dataPtr pool) InsPoolOff.totalShares (totSh - burnShares)) := fun st _ st' _ _ _ ho => by
    rw [storeU64_ok_iff] at ho; subst ho
    exact ⟨by rw [storeU64_ok_iff, writeU64_withCpi], rfl, by change st.stackSp.toNat - 0 ≤ st.stackSp.toNat; omega, Nat.le_refl _,
      fun x hW => mem_writeU64_outside_span _ _ x _ hPoolTotNW fun hin => hW (Or.inr (Or.inl ⟨hin.1, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩))⟩
  apply hDrop hS_RS (lo := 712) hLo3 (by decide) hHi3 hCp hMem hOk; intro _ st4 _ hCp hLo4 hHi4 hMem hOk
  apply hDrop hS_PT (lo := 712) hLo4 (by decide) hHi4 hCp hMem hOk; intro _ st5 _ hCp hLo5 hHi5 hMem hOk
  by_cases hPos : payout > 0
  · simp only [hPos, ↓reduceIte] at hOk ⊢
    apply hDrop (hIsW _) (lo := 712) hLo5 (by decide) hHi5 hCp hMem hOk; intro _ _ _ hCp hLo5 hHi5 hMem hOk
    apply hDrop (hRq _ _) (lo := 712) hLo5 (by decide) hHi5 hCp hMem hOk; intro _ _ _ hCp hLo5 hHi5 hMem hOk
    apply hDrop (hIsW _) (lo := 712) hLo5 (by decide) hHi5 hCp hMem hOk; intro _ _ _ hCp hLo5 hHi5 hMem hOk
    apply hDrop (hRq _ _) (lo := 712) hLo5 (by decide) hHi5 hCp hMem hOk; intro _ _ _ hCp hLo5 hHi5 hMem hOk
    apply hDrop (hIsW _) (lo := 712) hLo5 (by decide) hHi5 hCp hMem hOk; intro _ _ _ hCp hLo5 hHi5 hMem hOk
    apply hDrop (hRq _ _) (lo := 712) hLo5 (by decide) hHi5 hCp hMem hOk; intro _ _ _ hCp hLo5 hHi5 hMem hOk
    apply hDrop (hIsW _) (lo := 712) hLo5 (by decide) hHi5 hCp hMem hOk; intro _ _ _ hCp hLo5 hHi5 hMem hOk
    apply hDrop (hRq _ _) (lo := 712) hLo5 (by decide) hHi5 hCp hMem hOk; intro _ _ _ hCp hLo5 hHi5 hMem hOk
    apply hDrop (hChkT _) (lo := 712) hLo5 (by decide) hHi5 hCp hMem hOk; intro _ st6 _ hCp hLo6 hHi6 hMem hOk
    have ⟨hAccs7Safe, hAccs7Read⟩ := accs7_build_safe hStkW dex mkt pool destTok mint vaultPda tokProg
    have hSplitA : ((do let a ← stackAlloc 56; storeU64 a 0 dex; storeU64 a 8 mkt; storeU64 a 16 pool; storeU64 a 24 destTok; storeU64 a 32 mint; storeU64 a 40 vaultPda; storeU64 a 48 tokProg; pure a) >>= fun accs7 => do
        let bump ← loadU8 (AccountView.dataPtr pool) InsPoolOff.bump
        InsuranceModule.cpiWithdrawInsurance percProg accs7 payout (AccountView.keyPtr mkt) (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) bump
        log64 EVT_INS_WITHDRAW burnShares payout (totSh - burnShares) ins) st6 = .ok () s' := by
      rcases (bind_ok_iff ..).mp hOk with ⟨a, t0, hAl, hB⟩; rcases (bind_ok_iff ..).mp hB with ⟨_, t1, h1, hB⟩
      rcases (bind_ok_iff ..).mp hB with ⟨_, t2, h2', hB⟩; rcases (bind_ok_iff ..).mp hB with ⟨_, t3, h3, hB⟩
      rcases (bind_ok_iff ..).mp hB with ⟨_, t4, h4, hB⟩; rcases (bind_ok_iff ..).mp hB with ⟨_, t5, h5, hB⟩
      rcases (bind_ok_iff ..).mp hB with ⟨_, t6, h6, hB⟩; rcases (bind_ok_iff ..).mp hB with ⟨_, t7, h7, hTail⟩
      exact (bind_ok_iff ..).mpr ⟨a, t7, (bind_ok_iff ..).mpr ⟨a, t0, hAl, (bind_ok_iff ..).mpr ⟨(), t1, h1, (bind_ok_iff ..).mpr ⟨(), t2, h2',
        (bind_ok_iff ..).mpr ⟨(), t3, h3, (bind_ok_iff ..).mpr ⟨(), t4, h4, (bind_ok_iff ..).mpr ⟨(), t5, h5, (bind_ok_iff ..).mpr ⟨(), t6, h6,
        (bind_ok_iff ..).mpr ⟨(), t7, h7, rfl⟩⟩⟩⟩⟩⟩⟩⟩, hTail⟩
    have hGoalA : ((do let a ← stackAlloc 56; storeU64 a 0 dex; storeU64 a 8 mkt; storeU64 a 16 pool; storeU64 a 24 destTok; storeU64 a 32 mint; storeU64 a 40 vaultPda; storeU64 a 48 tokProg; pure a) >>= fun accs7 => do
        let bump ← loadU8 (AccountView.dataPtr pool) InsPoolOff.bump
        InsuranceModule.cpiWithdrawInsurance percProg accs7 payout (AccountView.keyPtr mkt) (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) bump
        log64 EVT_INS_WITHDRAW burnShares payout (totSh - burnShares) ins) { st6 with cpiHandler := h2 } = .ok () { s' with cpiHandler := h2 } := by
      apply hDrop hAccs7Safe (lo := 712) hLo6 (by decide) hHi6 hCp hMem hSplitA
      intro accs7 st7 hBuild hCp7 hLo7 hHi7 hMem7 hTail
      have hReads := hAccs7Read st6 accs7 st7 (by omega) hHi6 hBuild
      apply hDrop (hL8 _ _) (lo := 656) hLo7 (by decide) hHi7 hCp7 hMem7 hTail
      intro bump st8 hL8Ok hCp8 hLo8 hHi8 hMem8 hCpiLog
      rcases (loadU8_ok_iff ..).mp hL8Ok with ⟨_, hst8⟩; rw [hst8] at hCpiLog ⊢
      rcases (bind_ok_iff ..).mp hCpiLog with ⟨⟨⟩, st9, hCpiCall, hLogOk⟩
      have hAccDlEq : ∀ a ∈ [dex, mkt, pool, destTok, mint, vaultPda, tokProg],
          st7.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := fun a ha => by
        have hR := hLay.1.cpiDisjRec a ha
        have h80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; have := hR.2.2.1; omega)]; rfl
        exact readU64_eq_of_memEqRange (a := a + ABI.accDataLenOffset) (by have := hR.2.2.1; omega) fun x hx => hMem7 x fun hw => by
          unfold inSpan at hx; have h8 : (8 : UInt64).toNat = 8 := rfl
          rcases hw with hStk | hPl | hRc
          · have := hR.1; omega
          · unfold inSpanNat at hPl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with h | h | h | h | h | h | h
            · rw [h] at hx h80; rcases (hLay.1.cpiDisjPool dex (by simp)).2.2.2 with h0 | h0 <;> omega
            · rw [h] at hx h80; rcases (hLay.1.cpiDisjPool mkt (by simp)).2.2.2 with h0 | h0 <;> omega
            · rw [h] at hx h80; have := hLay.1.poolMem.2; have hPT : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat = pool.toNat + 88 + 16 := by rw [u64_add_toNat_noWrap (by omega), hPData, hPTot]
              omega
            · rw [h] at hx h80; rcases (hLay.1.cpiDisjPool destTok (by simp)).2.2.2 with h0 | h0 <;> omega
            · rw [h] at hx h80; rcases (hLay.1.cpiDisjPool mint (by simp)).2.2.2 with h0 | h0 <;> omega
            · rw [h] at hx h80; rcases (hLay.1.cpiDisjPool vaultPda (by simp)).2.2.2 with h0 | h0 <;> omega
            · rw [h] at hx h80; rcases (hLay.1.cpiDisjPool tokProg (by simp)).2.2.2 with h0 | h0 <;> omega
          · unfold inSpanNat at hRc; rcases hR.2.2.2 with h0 | h0 <;> omega
      have hCpi2 := cpiWithdrawInsurance_transport (percProgId := accKey s percProg) (a0 := dex) (a1 := mkt) (a2 := pool) (a3 := destTok) (a4 := mint) (a5 := vaultPda) (a6 := tokProg)
        hLo7 hHi7 (hCp7.trans hCpi) hReads
        (fun a ha => ⟨hLay.2.1 a ha, by have := (hLay.1.cpiDisjRec a ha).2.2.1; omega⟩)
        (by rw [hAccDlEq mkt (by simp)]; have := (hLay.1.cpiDisjRec mkt (by simp)).2.2.1; omega)
        (fun a ha => by
          have hM : a ∈ [dex, mkt, pool, destTok, mint, vaultPda, tokProg] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp
          have hD := hLay.2.2 a ha; unfold accSlotDisjointFrom at hD ⊢; rw [hAccDlEq a hM, hAccDlEq mkt (by simp)]; exact hD) hCpiCall
      exact (bind_ok_iff ..).mpr ⟨(), _, hCpi2, log64_withCpi _ _ _ _ _ hLogOk⟩
    rcases (bind_ok_iff ..).mp hGoalA with ⟨a, t7, hB, hTail⟩
    rcases (bind_ok_iff ..).mp hB with ⟨a', t0, hAl, hB⟩; rcases (bind_ok_iff ..).mp hB with ⟨_, t1, h1, hB⟩
    rcases (bind_ok_iff ..).mp hB with ⟨_, t2, h2', hB⟩; rcases (bind_ok_iff ..).mp hB with ⟨_, t3, h3, hB⟩
    rcases (bind_ok_iff ..).mp hB with ⟨_, t4, h4, hB⟩; rcases (bind_ok_iff ..).mp hB with ⟨_, t5, h5, hB⟩
    rcases (bind_ok_iff ..).mp hB with ⟨_, t6, h6, hB⟩; rcases (bind_ok_iff ..).mp hB with ⟨_, t7', h7, hPu⟩
    rcases (pure_ok_iff ..).mp hPu with ⟨haEq, htEq⟩; rw [haEq, htEq] at hTail
    exact (bind_ok_iff ..).mpr ⟨a', t0, hAl, (bind_ok_iff ..).mpr ⟨(), t1, h1, (bind_ok_iff ..).mpr ⟨(), t2, h2',
      (bind_ok_iff ..).mpr ⟨(), t3, h3, (bind_ok_iff ..).mpr ⟨(), t4, h4, (bind_ok_iff ..).mpr ⟨(), t5, h5,
      (bind_ok_iff ..).mpr ⟨(), t6, h6, (bind_ok_iff ..).mpr ⟨(), t7', h7, hTail⟩⟩⟩⟩⟩⟩⟩⟩
  · simp only [hPos, ↓reduceIte] at hOk ⊢
    exact log64_withCpi _ _ _ _ _ hOk

/-- **Proof D Theorem 3 (`proofD_calleeLinked_insDeposit_exact`)**:
    End-to-end exact specification of compiled `InsuranceModule.handleDeposit` wired directly to
    `coreLinkedCpiHandler (accKey s percProg)` (= compiled `Percolator.Program.dispatch`), with
    **ZERO assumed `CoreInsDepositCpiContract` hypothesis**! -/
theorem proofD_calleeLinked_insDeposit_exact {input : Ptr} {s s' : SvmState}
    (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok srcTok s ∧ AccountView.nextCursor srcTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s pool = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
      accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      accOwner s mkt = accKey s percProg ∧
      s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      (s.cpiHandler = coreLinkedCpiHandler (accKey s percProg) →
       InsDepositCalleeLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
       ∃ (minted newTotSh : UInt64),
         let amt  := (s.readU64 (ix.ptr + 1)).toNat
         let I    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
         let F    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
         let S    := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
         let res  := decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
         let I'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
         let F'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
         let S'   := (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
         let res' := decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
         0 < amt ∧ I' = I + amt ∧ F' = F ∧ res' = res ∧ S' = newTotSh.toNat ∧
         (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat =
           (if s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 then 0
            else (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat) + minted.toNat ∧
         ((S = 0 ∧ DEAD_INS_SHARES.toNat < amt ∧ minted.toNat = amt - DEAD_INS_SHARES.toNat ∧
            S' = I + F + amt ∧ DEAD_INS_SHARES.toNat + minted.toNat ≤ S' ∧ 0 < S') ∨
          (0 < S ∧ 0 < I + F ∧ 0 < minted.toNat ∧
            minted.toNat = (amt * S) / (I + F) ∧ S' = S + minted.toNat ∧
            (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
            (I + F) * S' ≤ (I' + F') * S ∧ I * S' ≤ I' * S))) := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, _, _,
    hP0, h10, h9, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hSig, hPOwn, hPMag, hPProg, hPMkt, hMOwn, hMMag, _⟩ :=
    compiled_insDeposit_refines_insPoolStep hSpLo hSpHi h
  refine ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId,
    hP0, h10, h9, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hSig, hPOwn, hPMag, hPProg, hPMkt, hMOwn, hMMag, ?_⟩
  intro hCpi hLay
  let h2 := agaveGuardedCpiHandler (accKey s percProg)
  have hT := handleDeposit_transport hSpLo hSpHi hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hCpi hLay h
  obtain ⟨n', pool', receipt', owner', dex', mkt', srcTok', mint', vaultPda', tokProg', percProg', ix', progId', minted, newTotSh,
    hP0', _, _, hC1', hC2', hC3', hC4', hC5', hC6', hC7', hC8', hC9', _, _, _, _, _, _, _, hPost⟩ :=
    compiled_insDeposit_refines_insPoolStep (s := { s with cpiHandler := h2 }) (s' := { s' with cpiHandler := h2 }) hSpLo hSpHi hT
  have hP0_2 := ((safe_prims (fun _ => True)).2.2.2.2.2.2.2.2.2.2.1 input s (n, pool, ix, progId) s h2 (by omega) hSpHi hP0).1
  rw [hP0_2] at hP0'; cases hP0'
  have hNx := (safe_prims (fun _ => True)).2.2.2.2.2.2.2.2.2.1
  have hc1 : receipt' = receipt := by have := (hNx pool s receipt s h2 (by omega) hSpHi hC1).1; rw [this] at hC1'; symm; injection hC1'
  subst receipt'
  have hc2 : owner' = owner := by have := (hNx receipt s owner s h2 (by omega) hSpHi hC2).1; rw [this] at hC2'; symm; injection hC2'
  subst owner'
  have hc3 : dex' = dex := by have := (hNx owner s dex s h2 (by omega) hSpHi hC3).1; rw [this] at hC3'; symm; injection hC3'
  subst dex'
  have hc4 : mkt' = mkt := by have := (hNx dex s mkt s h2 (by omega) hSpHi hC4).1; rw [this] at hC4'; symm; injection hC4'
  subst mkt'
  have hc5 : srcTok' = srcTok := by have := (hNx mkt s srcTok s h2 (by omega) hSpHi hC5).1; rw [this] at hC5'; symm; injection hC5'
  subst srcTok'
  have hc6 : mint' = mint := by have := (hNx srcTok s mint s h2 (by omega) hSpHi hC6).1; rw [this] at hC6'; symm; injection hC6'
  subst mint'
  have hc7 : vaultPda' = vaultPda := by have := (hNx mint s vaultPda s h2 (by omega) hSpHi hC7).1; rw [this] at hC7'; symm; injection hC7'
  subst vaultPda'
  have hc8 : tokProg' = tokProg := by have := (hNx vaultPda s tokProg s h2 (by omega) hSpHi hC8).1; rw [this] at hC8'; symm; injection hC8'
  subst tokProg'
  have hc9 : percProg' = percProg := by have := (hNx tokProg s percProg s h2 (by omega) hSpHi hC9).1; rw [this] at hC9'; symm; injection hC9'
  subst percProg'
  have hLay2 : InsDepositLayoutOk { s with cpiHandler := h2 } pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg :=
    ⟨hLay.1.1, hLay.1.2, hLay.1.3, hLay.1.4, hLay.1.5, hLay.1.6, hLay.1.7, hLay.1.8, hLay.1.9, hLay.1.10, hLay.1.11, hLay.1.12⟩
  exact ⟨minted, newTotSh, hPost hLay2 (agaveGuardedCpiHandler_CoreInsDeposit (accKey s percProg))⟩

/-- **Proof D Theorem 4 (`proofD_calleeLinked_insWithdraw_exact`)**:
    End-to-end exact specification of compiled `InsuranceModule.handleWithdraw` wired directly to
    `coreLinkedCpiHandler (accKey s percProg)` (= compiled `Percolator.Program.dispatch`), with
    **ZERO assumed `CoreInsWithdrawCpiContract` hypothesis**! -/
theorem proofD_calleeLinked_insWithdraw_exact {input : Ptr} {s s' : SvmState}
    (hSpLo : 760 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s pool = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
      accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      accOwner s receipt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (accOwner s mkt = accKey s percProg →
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       s.cpiHandler = coreLinkedCpiHandler (accKey s percProg) →
       InsWithdrawCalleeLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       ∃ (payout : UInt64),
         let burn := (s.readU64 (ix.ptr + 1)).toNat
         let rSh  := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat
         let cd   := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat
         let I    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
         let F    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
         let S    := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
         let res  := decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
         let I'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
         let F'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
         let S'   := (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
         let res' := decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
         0 < burn ∧ burn ≤ rSh ∧ rSh ≤ S ∧ 0 < S ∧
         (0 < cd → ((s.readU32 (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket)).toUInt64 <<< 4).toNat + cd ≤ s.slot.toNat) ∧
         payout.toNat = mulDivNat burn I S ∧ payout.toNat ≤ I ∧
         I' = I - payout.toNat ∧ F' = F ∧ S' = S - burn ∧ res' = res ∧
         (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat = rSh - burn ∧
         (0 < payout.toNat →
           ∃ (sCpi : SvmState) (inv : CpiInvocation),
             isProgInv (accKey s percProg) sCpi.mem inv ∧
             inv.dataLen = 9 ∧ sCpi.mem inv.dataPtr = IxOp.withdrawInsurance ∧
             memReadU64 sCpi.mem (inv.dataPtr + 1) = payout ∧
             inv.seedsLen = 1 ∧
             decodeSignerSeedGroup sCpi.mem (memReadU64 sCpi.mem inv.seedsPtr)
               (memReadU64 sCpi.mem (inv.seedsPtr + 8)).toNat =
               some (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (accKey s mkt) ++
                 u64ToLeBytes (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)) ++
                 [s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)])) ∧
         (burn < S →
           (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
           I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F') * S)) := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, _,
    hP0, h10, h9, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hSig, hPOwn, hPMag, hPProg, hPMkt, hROwn, hRMag, hRPool, hROwnK, _⟩ :=
    compiled_insWithdraw_refines_insPoolStep hSpLo hSpHi h
  refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId,
    hP0, h10, h9, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hSig, hPOwn, hPMag, hPProg, hPMkt, hROwn, hRMag, hRPool, hROwnK, ?_⟩
  intro hMOwn hMLen hMMag hCpi hLay
  let h2 := agaveGuardedCpiHandler (accKey s percProg)
  have hT := handleWithdraw_transport hSpLo hSpHi hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hCpi hLay h
  obtain ⟨n', pool', receipt', owner', dex', mkt', destTok', mint', vaultPda', tokProg', percProg', ix', progId', payout,
    hP0', _, _, hC1', hC2', hC3', hC4', hC5', hC6', hC7', hC8', hC9', _, _, _, _, _, _, _, _, _, hPost⟩ :=
    compiled_insWithdraw_refines_insPoolStep (s := { s with cpiHandler := h2 }) (s' := { s' with cpiHandler := h2 }) hSpLo hSpHi hT
  have hP0_2 := ((safe_prims (fun _ => True)).2.2.2.2.2.2.2.2.2.2.1 input s (n, pool, ix, progId) s h2 (by omega) hSpHi hP0).1
  rw [hP0_2] at hP0'; cases hP0'
  have hNx := (safe_prims (fun _ => True)).2.2.2.2.2.2.2.2.2.1
  have hc1 : receipt' = receipt := by have := (hNx pool s receipt s h2 (by omega) hSpHi hC1).1; rw [this] at hC1'; symm; injection hC1'
  subst receipt'
  have hc2 : owner' = owner := by have := (hNx receipt s owner s h2 (by omega) hSpHi hC2).1; rw [this] at hC2'; symm; injection hC2'
  subst owner'
  have hc3 : dex' = dex := by have := (hNx owner s dex s h2 (by omega) hSpHi hC3).1; rw [this] at hC3'; symm; injection hC3'
  subst dex'
  have hc4 : mkt' = mkt := by have := (hNx dex s mkt s h2 (by omega) hSpHi hC4).1; rw [this] at hC4'; symm; injection hC4'
  subst mkt'
  have hc5 : destTok' = destTok := by have := (hNx mkt s destTok s h2 (by omega) hSpHi hC5).1; rw [this] at hC5'; symm; injection hC5'
  subst destTok'
  have hc6 : mint' = mint := by have := (hNx destTok s mint s h2 (by omega) hSpHi hC6).1; rw [this] at hC6'; symm; injection hC6'
  subst mint'
  have hc7 : vaultPda' = vaultPda := by have := (hNx mint s vaultPda s h2 (by omega) hSpHi hC7).1; rw [this] at hC7'; symm; injection hC7'
  subst vaultPda'
  have hc8 : tokProg' = tokProg := by have := (hNx vaultPda s tokProg s h2 (by omega) hSpHi hC8).1; rw [this] at hC8'; symm; injection hC8'
  subst tokProg'
  have hc9 : percProg' = percProg := by have := (hNx tokProg s percProg s h2 (by omega) hSpHi hC9).1; rw [this] at hC9'; symm; injection hC9'
  subst percProg'
  have hLay2 : InsWithdrawLayoutOk { s with cpiHandler := h2 } pool receipt owner dex mkt destTok mint vaultPda tokProg percProg :=
    ⟨hLay.1.1, hLay.1.2, hLay.1.3, hLay.1.4, hLay.1.5, hLay.1.6, hLay.1.7, hLay.1.8, hLay.1.9, hLay.1.10, hLay.1.11, hLay.1.12, hLay.1.13⟩
  exact ⟨payout, hPost hMOwn hMLen hMMag hLay2 (agaveGuardedCpiHandler_CoreInsWithdraw (accKey s percProg))⟩

/-! ===========================================================================
    SECTION 4: END-TO-END CALLEE-LINKED CORE + `InsuranceModule` JOINT TRACE
    =========================================================================== -/

/-- Core Percolator market step (unchanged `S`, authenticated `poolKey ∉ signers`). -/
inductive CoreMktStep (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | step {signers : List Pubkey} {m1 m2 : ChainAcct} {S : Nat}
      (hLaw : Spec.MktInsStepLaw percProgId signers m1 m2)
      (hL1 : Spec.isLiveMktAcct percProgId m1) (hL2 : Spec.isLiveMktAcct percProgId m2)
      (hAuthEq : Spec.acctMktInsuranceAuth m1 = poolKey) (hPoolNZ : poolKey ≠ Pubkey.zero)
      (hNoSig : poolKey ∉ signers) (hMaxBps : (Spec.acctMktMaxFrontBps m1).toNat = maxFrontBps) :
      CoreMktStep percProgId poolKey maxFrontBps
        ((Spec.acctMktInsurance m1).toNat, (Spec.acctMktInsFronted m1).toNat, S,
          decide (Spec.acctMktStatus m1 = STATUS_RESOLVED))
        ((Spec.acctMktInsurance m2).toNat, (Spec.acctMktInsFronted m2).toNat, S,
          decide (Spec.acctMktStatus m2 = STATUS_RESOLVED))

/-- Callee-linked `InsuranceModule` step wired directly to `coreLinkedCpiHandler percProgId`
    (= compiled `Percolator.Program.dispatch`) — **ZERO assumed `CoreIns*CpiContract`!** -/
inductive LinkedModStep (percProgId poolKey : Pubkey) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | deposit {input : Ptr} {s s' : SvmState}
      {n : UInt64} {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView}
      {ix : LeanSVM.ByteSlice} {progId : Ptr}
      (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (hExec : InsuranceModule.handleDeposit input s = .ok () s')
      (hP0 : parseIxOnly input s = .ok (n, pool, ix, progId) s)
      (hC1 : AccountView.nextCursor pool s = .ok receipt s) (hC2 : AccountView.nextCursor receipt s = .ok owner s)
      (hC3 : AccountView.nextCursor owner s = .ok dex s) (hC4 : AccountView.nextCursor dex s = .ok mkt s)
      (hC5 : AccountView.nextCursor mkt s = .ok srcTok s) (hC6 : AccountView.nextCursor srcTok s = .ok mint s)
      (hC7 : AccountView.nextCursor mint s = .ok vaultPda s) (hC8 : AccountView.nextCursor vaultPda s = .ok tokProg s)
      (hC9 : AccountView.nextCursor tokProg s = .ok percProg s)
      (hPoolKey : accKey s pool = poolKey) (hPercKey : accKey s percProg = percProgId)
      (hInit : 0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat)
      (hCpi : s.cpiHandler = coreLinkedCpiHandler percProgId)
      (hLayout : InsDepositCalleeLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg) :
      LinkedModStep percProgId poolKey
        ((s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
        ((s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
  | withdraw {input : Ptr} {s s' : SvmState}
      {n : UInt64} {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView}
      {ix : LeanSVM.ByteSlice} {progId : Ptr}
      (hSpLo : 760 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (hExec : InsuranceModule.handleWithdraw input s = .ok () s')
      (hP0 : parseIxOnly input s = .ok (n, pool, ix, progId) s)
      (hC1 : AccountView.nextCursor pool s = .ok receipt s) (hC2 : AccountView.nextCursor receipt s = .ok owner s)
      (hC3 : AccountView.nextCursor owner s = .ok dex s) (hC4 : AccountView.nextCursor dex s = .ok mkt s)
      (hC5 : AccountView.nextCursor mkt s = .ok destTok s) (hC6 : AccountView.nextCursor destTok s = .ok mint s)
      (hC7 : AccountView.nextCursor mint s = .ok vaultPda s) (hC8 : AccountView.nextCursor vaultPda s = .ok tokProg s)
      (hC9 : AccountView.nextCursor tokProg s = .ok percProg s)
      (hPoolKey : accKey s pool = poolKey) (hPercKey : accKey s percProg = percProgId)
      (hMktOwn : accOwner s mkt = percProgId)
      (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
      (hMktMag : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET)
      (hBurnLt : (s.readU64 (ix.ptr + 1)).toNat < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat)
      (hCpi : s.cpiHandler = coreLinkedCpiHandler percProgId)
      (hLayout : InsWithdrawCalleeLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg) :
      LinkedModStep percProgId poolKey
        ((s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
        ((s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))

/-- External transaction step leaving the `(mkt, pool)` insurance state unchanged (owner isolation). -/
def ExtNoopStep : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop :=
  fun st1 st2 => st2 = st1

/-- Multi-step joint Core + callee-linked `InsuranceModule` + external trace via `TwoProgStep` / `Star`. -/
abbrev LinkedInsTrace (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :=
  Star (TwoProgStep (CoreMktStep percProgId poolKey maxFrontBps) (LinkedModStep percProgId poolKey) ExtNoopStep)

/-- **Proof D Theorem 5 (`proofD_calleeLinked_core_and_insurance_unconditional_cash_floor`)**:
    End-to-end joint Core + callee-linked `InsuranceModule` unconditional LP cash-floor theorem
    assembled via `LeanSVM.Verify.linked_callee_joint_trace_preserves` with **ZERO assumed
    `CoreInsDepositCpiContract` or `CoreInsWithdrawCpiContract` hypotheses** — wired directly
    to compiled `Percolator.Program.dispatch` (= `Percolator.Program.entrypoint`)! -/
theorem proofD_calleeLinked_core_and_insurance_unconditional_cash_floor
    {percProgId poolKey : Pubkey} {maxFrontBps I0 F0 S0 IN FN SN : Nat} {resN : Bool}
    (hBps : maxFrontBps ≤ 10000) (hS0 : 0 < S0)
    (hCap0 : F0 * 10000 ≤ (I0 + F0) * maxFrontBps)
    (hTr : LinkedInsTrace percProgId poolKey maxFrontBps (I0, F0, S0, false) (IN, FN, SN, resN)) :
    0 < SN ∧
    (resN = false → (I0 + F0) * SN ≤ (IN + FN) * S0) ∧
    (I0 + F0) * (10000 - maxFrontBps) * SN ≤ IN * 10000 * S0 ∧
    (∀ sh : Nat, (sh * (I0 + F0) * (10000 - maxFrontBps)) / (10000 * S0) ≤ (sh * IN) / SN) ∧
    (maxFrontBps = 0 → I0 * SN ≤ IN * S0 ∧ ∀ sh : Nat, (sh * I0) / S0 ≤ (sh * IN) / SN) := by
  have hInsTr : InsPoolTrace maxFrontBps (I0, F0, S0, false) (IN, FN, SN, resN) :=
    linked_callee_joint_trace_preserves
      (CoreMktStep percProgId poolKey maxFrontBps) (LinkedModStep percProgId poolKey) ExtNoopStep
      (fun _ _ => True)
      (fun st => InsPoolTrace maxFrontBps (I0, F0, S0, false) st)
      (fun st1 st2 hCore => ⟨trivial, fun hPre => by
        cases hCore with
        | step hLaw hL1 hL2 hAuthEq hPoolNZ hNoSig hMaxBps =>
          subst hMaxBps
          exact InsPoolTrace.trans hPre (core_mktInsStepLaw_refines_insPoolTrace
            hLaw hL1 hL2 (hAuthEq ▸ hPoolNZ) (hAuthEq ▸ hNoSig)
            (fun hSt1 => insPoolTrace_res_implies_f_zero hPre (fun h => by cases h) (decide_eq_true hSt1)))⟩)
      (fun _ st1 st2 hMod hPre => by
        cases hMod with
        | deposit hSpLo hSpHi hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 _ hPercKey hInit hCpi hLay =>
          obtain ⟨n', pool', receipt', owner', dex', mkt', srcTok', mint', vaultPda', tokProg', percProg', ix', progId',
            hP0', _, _, hC1', hC2', hC3', hC4', hC5', hC6', hC7', hC8', hC9', _, _, _, _, _, _, _, hPost⟩ :=
            proofD_calleeLinked_insDeposit_exact hSpLo hSpHi hExec
          rw [hP0] at hP0'; cases hP0'
          rw [hC1] at hC1'; injection hC1' with hr; subst hr; rw [hC2] at hC2'; injection hC2' with ho; subst ho
          rw [hC3] at hC3'; injection hC3' with hd; subst hd; rw [hC4] at hC4'; injection hC4' with hm; subst hm
          rw [hC5] at hC5'; injection hC5' with hs; subst hs; rw [hC6] at hC6'; injection hC6' with hmi; subst hmi
          rw [hC7] at hC7'; injection hC7' with hv; subst hv; rw [hC8] at hC8'; injection hC8' with ht; subst ht
          rw [hC9] at hC9'; injection hC9' with hpp; subst hpp
          obtain ⟨_, _, _, _, _, _, _, _, hCases⟩ := hPost (by rw [hPercKey]; exact hCpi) hLay
          rcases hCases with ⟨hS0', _⟩ | ⟨_, _, _, _, _, hStep, _, _⟩
          · omega
          · exact InsPoolTrace.trans hPre (InsPoolTrace.single (hStep maxFrontBps))
        | withdraw hSpLo hSpHi hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 _ hPercKey hMOwn hMLen hMMag hBurnLt hCpi hLay =>
          obtain ⟨n', pool', receipt', owner', dex', mkt', destTok', mint', vaultPda', tokProg', percProg', ix', progId',
            hP0', _, _, hC1', hC2', hC3', hC4', hC5', hC6', hC7', hC8', hC9', _, _, _, _, _, _, _, _, _, hPost⟩ :=
            proofD_calleeLinked_insWithdraw_exact hSpLo hSpHi hExec
          rw [hP0] at hP0'; cases hP0'
          rw [hC1] at hC1'; injection hC1' with hr; subst hr; rw [hC2] at hC2'; injection hC2' with ho; subst ho
          rw [hC3] at hC3'; injection hC3' with hd; subst hd; rw [hC4] at hC4'; injection hC4' with hm; subst hm
          rw [hC5] at hC5'; injection hC5' with hs; subst hs; rw [hC6] at hC6'; injection hC6' with hmi; subst hmi
          rw [hC7] at hC7'; injection hC7' with hv; subst hv; rw [hC8] at hC8'; injection hC8' with ht; subst ht
          rw [hC9] at hC9'; injection hC9' with hpp; subst hpp
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hStep⟩ :=
            hPost (by rw [hPercKey]; exact hMOwn) hMLen hMMag (by rw [hPercKey]; exact hCpi) hLay
          exact InsPoolTrace.trans hPre (InsPoolTrace.single ((hStep hBurnLt).1 maxFrontBps)))
      (fun _ _ hExt hPre => by unfold ExtNoopStep at hExt; subst hExt; exact hPre)
      hTr (InsPoolTrace.refl _)
  exact insurance_lp_unconditional_cash_floor hBps hS0 (by rw [Nat.mul_sub, Nat.add_mul]; omega) hInsTr

/-! ===========================================================================
    SECTION 5: REAL-CHAIN BRIDGE (`ChainStepSummary` → `CalleeLinkedJointStep` /
    `CombinedInsStep`) & MULTI-LP `maxFrontBps = 5000` ZERO-LOSS-PER-SHARE
    =========================================================================== -/

section RealChainBridge

open Percolator.Verify.Spec Percolator.Verify.ChainPnlSolvent Percolator.Verify.KeeperTraceAlgebra

/-- Alias for the 3-way callee-linked joint step (`CoreMktStep`, `LinkedModStep`, `ExtNoopStep`). -/
abbrev CalleeLinkedJointStep (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :=
  TwoProgStep (CoreMktStep percProgId poolKey maxFrontBps) (LinkedModStep percProgId poolKey) ExtNoopStep

/-- Alias for `LinkedInsTrace`. -/
abbrev CalleeLinkedJointTrace (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :=
  LinkedInsTrace percProgId poolKey maxFrontBps

/-- Direct bridge from any real `Spec.ChainStepSummary df c1 c2 signers` (produced by compiled
    `Percolator.Program.dispatch`) to `T11.CombinedInsStep.coreMktStep`. -/
theorem combinedInsStep_of_chainStepSummary
    {df : DeploymentFacts} {c1 c2 : Chain} {signers : List Pubkey}
    {mktKey poolKey : Pubkey} {m1 m2 : ChainAcct} {maxFrontBps S : Nat}
    (w : Spec.ChainStepSummary df c1 c2 signers)
    (hM1 : c1.accts mktKey = some m1) (hM2 : c2.accts mktKey = some m2)
    (hL1 : isLiveMktAcct df.percProgId m1) (hL2 : isLiveMktAcct df.percProgId m2)
    (hMaxF : ChainMktMaxFrontValid df.percProgId m1)
    (hAuthEq : acctMktInsuranceAuth m1 = poolKey)
    (hPoolNZ : poolKey ≠ Pubkey.zero)
    (hNoSig : poolKey ∉ signers)
    (hMaxBps : (acctMktMaxFrontBps m1).toNat = maxFrontBps) :
    CombinedInsStep df.percProgId poolKey maxFrontBps
      ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S, decide (acctMktStatus m1 = STATUS_RESOLVED))
      ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S, decide (acctMktStatus m2 = STATUS_RESOLVED)) :=
  CombinedInsStep.coreMktStep
    (w.mktInsStep mktKey m1 m2 hM1 hM2 hMaxF)
    hL1 hL2 hAuthEq hPoolNZ hNoSig hMaxBps

/-- Direct bridge from any real `Spec.ChainStepSummary df c1 c2 signers` (produced by compiled
    `Percolator.Program.dispatch`) to `CalleeLinkedJointStep` (`TwoProgStep.core`). -/
theorem calleeLinkedJointStep_of_chainStepSummary
    {df : DeploymentFacts} {c1 c2 : Chain} {signers : List Pubkey}
    {mktKey poolKey : Pubkey} {m1 m2 : ChainAcct} {maxFrontBps S : Nat}
    (w : Spec.ChainStepSummary df c1 c2 signers)
    (hM1 : c1.accts mktKey = some m1) (hM2 : c2.accts mktKey = some m2)
    (hL1 : isLiveMktAcct df.percProgId m1) (hL2 : isLiveMktAcct df.percProgId m2)
    (hMaxF : ChainMktMaxFrontValid df.percProgId m1)
    (hAuthEq : acctMktInsuranceAuth m1 = poolKey)
    (hPoolNZ : poolKey ≠ Pubkey.zero)
    (hNoSig : poolKey ∉ signers)
    (hMaxBps : (acctMktMaxFrontBps m1).toNat = maxFrontBps) :
    CalleeLinkedJointStep df.percProgId poolKey maxFrontBps
      ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S, decide (acctMktStatus m1 = STATUS_RESOLVED))
      ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S, decide (acctMktStatus m2 = STATUS_RESOLVED)) :=
  TwoProgStep.core
    (CoreMktStep.step
      (w.mktInsStep mktKey m1 m2 hM1 hM2 hMaxF)
      hL1 hL2 hAuthEq hPoolNZ hNoSig hMaxBps)

/-- **Real-Chain Callee-Linked Joint Step (`RealChainCalleeLinkedStep`)**:
    Interleaves:
    (a) compiled `InsuranceModule.handleDeposit` (`coreLinkedCpiHandler df.percProgId` → compiled `Program.dispatch` Op 8),
    (b) compiled `InsuranceModule.handleWithdraw` (`coreLinkedCpiHandler df.percProgId` → compiled `Program.dispatch` Op 9),
    (c) real Core `w : Spec.ChainStepSummary df c1 c2 signers` transitions on actual chain accounts
        `c1.accts mktKey = some m1`, `c2.accts mktKey = some m2`, and
    (d) external transactions preserving `(I, F, S, res)`. -/
inductive RealChainCalleeLinkedStep (df : DeploymentFacts) (mktKey poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | modDeposit {input : Ptr} {s s' : SvmState}
      {n : UInt64} {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView}
      {ix : LeanSVM.ByteSlice} {progId : Ptr}
      (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (hExec : InsuranceModule.handleDeposit input s = .ok () s')
      (hP0 : parseIxOnly input s = .ok (n, pool, ix, progId) s)
      (hC1 : AccountView.nextCursor pool s = .ok receipt s) (hC2 : AccountView.nextCursor receipt s = .ok owner s)
      (hC3 : AccountView.nextCursor owner s = .ok dex s) (hC4 : AccountView.nextCursor dex s = .ok mkt s)
      (hC5 : AccountView.nextCursor mkt s = .ok srcTok s) (hC6 : AccountView.nextCursor srcTok s = .ok mint s)
      (hC7 : AccountView.nextCursor mint s = .ok vaultPda s) (hC8 : AccountView.nextCursor vaultPda s = .ok tokProg s)
      (hC9 : AccountView.nextCursor tokProg s = .ok percProg s)
      (hPoolKey : accKey s pool = poolKey) (hPercKey : accKey s percProg = df.percProgId)
      (hInit : 0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat)
      (hCpi : s.cpiHandler = coreLinkedCpiHandler df.percProgId)
      (hLayout : InsDepositCalleeLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg) :
      RealChainCalleeLinkedStep df mktKey poolKey maxFrontBps
        ((s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
        ((s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
  | modWithdraw {input : Ptr} {s s' : SvmState}
      {n : UInt64} {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView}
      {ix : LeanSVM.ByteSlice} {progId : Ptr}
      (hSpLo : 760 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (hExec : InsuranceModule.handleWithdraw input s = .ok () s')
      (hP0 : parseIxOnly input s = .ok (n, pool, ix, progId) s)
      (hC1 : AccountView.nextCursor pool s = .ok receipt s) (hC2 : AccountView.nextCursor receipt s = .ok owner s)
      (hC3 : AccountView.nextCursor owner s = .ok dex s) (hC4 : AccountView.nextCursor dex s = .ok mkt s)
      (hC5 : AccountView.nextCursor mkt s = .ok destTok s) (hC6 : AccountView.nextCursor destTok s = .ok mint s)
      (hC7 : AccountView.nextCursor mint s = .ok vaultPda s) (hC8 : AccountView.nextCursor vaultPda s = .ok tokProg s)
      (hC9 : AccountView.nextCursor tokProg s = .ok percProg s)
      (hPoolKey : accKey s pool = poolKey) (hPercKey : accKey s percProg = df.percProgId)
      (hMktOwn : accOwner s mkt = df.percProgId)
      (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
      (hMktMag : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET)
      (hBurnLt : (s.readU64 (ix.ptr + 1)).toNat < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat)
      (hCpi : s.cpiHandler = coreLinkedCpiHandler df.percProgId)
      (hLayout : InsWithdrawCalleeLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg) :
      RealChainCalleeLinkedStep df mktKey poolKey maxFrontBps
        ((s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
        ((s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
  | coreChainStep {c1 c2 : Chain} {signers : List Pubkey} {m1 m2 : ChainAcct} {S : Nat}
      (w : Spec.ChainStepSummary df c1 c2 signers)
      (hM1 : c1.accts mktKey = some m1) (hM2 : c2.accts mktKey = some m2)
      (hL1 : isLiveMktAcct df.percProgId m1) (hL2 : isLiveMktAcct df.percProgId m2)
      (hMaxF : ChainMktMaxFrontValid df.percProgId m1)
      (hAuthEq : acctMktInsuranceAuth m1 = poolKey)
      (hPoolNZ : poolKey ≠ Pubkey.zero)
      (hNoSig : poolKey ∉ signers)
      (hMaxBps : (acctMktMaxFrontBps m1).toNat = maxFrontBps) :
      RealChainCalleeLinkedStep df mktKey poolKey maxFrontBps
        ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S, decide (acctMktStatus m1 = STATUS_RESOLVED))
        ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S, decide (acctMktStatus m2 = STATUS_RESOLVED))
  | extNoop {st : Nat × Nat × Nat × Bool} :
      RealChainCalleeLinkedStep df mktKey poolKey maxFrontBps st st

/-- Multi-step interleaved real-chain Core (`Spec.ChainStepSummary`) + callee-linked
    `InsuranceModule` (`handleDeposit` / `handleWithdraw`) + external no-op trace. -/
abbrev RealChainCalleeLinkedTrace (df : DeploymentFacts) (mktKey poolKey : Pubkey) (maxFrontBps : Nat) :=
  Star (RealChainCalleeLinkedStep df mktKey poolKey maxFrontBps)

/-- Every `RealChainCalleeLinkedStep` refines `CalleeLinkedJointStep`. -/
theorem realChainCalleeLinkedStep_to_calleeLinkedJointStep
    {df : DeploymentFacts} {mktKey poolKey : Pubkey} {maxFrontBps : Nat}
    {st1 st2 : Nat × Nat × Nat × Bool}
    (hStep : RealChainCalleeLinkedStep df mktKey poolKey maxFrontBps st1 st2) :
    CalleeLinkedJointStep df.percProgId poolKey maxFrontBps st1 st2 := by
  cases hStep with
  | modDeposit hSpLo hSpHi hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hPoolKey hPercKey hInit hCpi hLay =>
    exact TwoProgStep.mod (LinkedModStep.deposit hSpLo hSpHi hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9
      hPoolKey hPercKey hInit hCpi hLay)
  | modWithdraw hSpLo hSpHi hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hPoolKey hPercKey hMOwn hMLen hMMag hBurnLt hCpi hLay =>
    exact TwoProgStep.mod (LinkedModStep.withdraw hSpLo hSpHi hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9
      hPoolKey hPercKey hMOwn hMLen hMMag hBurnLt hCpi hLay)
  | coreChainStep w hM1 hM2 hL1 hL2 hMaxF hAuthEq hPoolNZ hNoSig hMaxBps =>
    exact calleeLinkedJointStep_of_chainStepSummary w hM1 hM2 hL1 hL2 hMaxF hAuthEq hPoolNZ hNoSig hMaxBps
  | extNoop =>
    exact TwoProgStep.ext rfl

/-- Every `RealChainCalleeLinkedTrace` refines `CalleeLinkedJointTrace` (`LinkedInsTrace`). -/
theorem realChainCalleeLinkedTrace_to_linkedInsTrace
    {df : DeploymentFacts} {mktKey poolKey : Pubkey} {maxFrontBps : Nat}
    {st0 stN : Nat × Nat × Nat × Bool}
    (hTr : RealChainCalleeLinkedTrace df mktKey poolKey maxFrontBps st0 stN) :
    CalleeLinkedJointTrace df.percProgId poolKey maxFrontBps st0 stN := by
  induction hTr with
  | refl => exact Star.refl _
  | snoc _ hStep ih => exact Star.snoc ih (realChainCalleeLinkedStep_to_calleeLinkedJointStep hStep)

private theorem linkedModDeposit_non_dilution
    {percProgId : Pubkey} {input : Ptr} {s s' : SvmState}
    {n : UInt64} {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hExec : InsuranceModule.handleDeposit input s = .ok () s')
    (hP0 : parseIxOnly input s = .ok (n, pool, ix, progId) s)
    (hC1 : AccountView.nextCursor pool s = .ok receipt s) (hC2 : AccountView.nextCursor receipt s = .ok owner s)
    (hC3 : AccountView.nextCursor owner s = .ok dex s) (hC4 : AccountView.nextCursor dex s = .ok mkt s)
    (hC5 : AccountView.nextCursor mkt s = .ok srcTok s) (hC6 : AccountView.nextCursor srcTok s = .ok mint s)
    (hC7 : AccountView.nextCursor mint s = .ok vaultPda s) (hC8 : AccountView.nextCursor vaultPda s = .ok tokProg s)
    (hC9 : AccountView.nextCursor tokProg s = .ok percProg s)
    (hPercKey : accKey s percProg = percProgId)
    (hInit : 0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat)
    (hCpi : s.cpiHandler = coreLinkedCpiHandler percProgId)
    (hLay : InsDepositCalleeLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg) :
    (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat *
      (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat ≤
      (s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat *
        (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat ∧
    ((s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
      (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat) *
      (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat ≤
      ((s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
        (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat) *
        (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat := by
  obtain ⟨n', pool', receipt', owner', dex', mkt', srcTok', mint', vaultPda', tokProg', percProg', ix', progId',
    hP0', _, _, hC1', hC2', hC3', hC4', hC5', hC6', hC7', hC8', hC9', _, _, _, _, _, _, _, hPost⟩ :=
    proofD_calleeLinked_insDeposit_exact hSpLo hSpHi hExec
  rw [hP0] at hP0'; cases hP0'
  rw [hC1] at hC1'; injection hC1' with hr; subst hr; rw [hC2] at hC2'; injection hC2' with ho; subst ho
  rw [hC3] at hC3'; injection hC3' with hd; subst hd; rw [hC4] at hC4'; injection hC4' with hm; subst hm
  rw [hC5] at hC5'; injection hC5' with hs; subst hs; rw [hC6] at hC6'; injection hC6' with hmi; subst hmi
  rw [hC7] at hC7'; injection hC7' with hv; subst hv; rw [hC8] at hC8'; injection hC8' with ht; subst ht
  rw [hC9] at hC9'; injection hC9' with hpp; subst hpp
  obtain ⟨_, _, _, _, _, _, _, _, hCases⟩ := hPost (by rw [hPercKey]; exact hCpi) hLay
  rcases hCases with ⟨hS0', _⟩ | ⟨_, _, _, _, _, _, hComb, hCash⟩
  · omega
  · exact ⟨hCash, hComb⟩

private theorem linkedModWithdraw_non_dilution
    {percProgId : Pubkey} {input : Ptr} {s s' : SvmState}
    {n : UInt64} {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hSpLo : 760 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hExec : InsuranceModule.handleWithdraw input s = .ok () s')
    (hP0 : parseIxOnly input s = .ok (n, pool, ix, progId) s)
    (hC1 : AccountView.nextCursor pool s = .ok receipt s) (hC2 : AccountView.nextCursor receipt s = .ok owner s)
    (hC3 : AccountView.nextCursor owner s = .ok dex s) (hC4 : AccountView.nextCursor dex s = .ok mkt s)
    (hC5 : AccountView.nextCursor mkt s = .ok destTok s) (hC6 : AccountView.nextCursor destTok s = .ok mint s)
    (hC7 : AccountView.nextCursor mint s = .ok vaultPda s) (hC8 : AccountView.nextCursor vaultPda s = .ok tokProg s)
    (hC9 : AccountView.nextCursor tokProg s = .ok percProg s)
    (hPercKey : accKey s percProg = percProgId)
    (hMOwn : accOwner s mkt = percProgId)
    (hMLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hMMag : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET)
    (hBurnLt : (s.readU64 (ix.ptr + 1)).toNat < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat)
    (hCpi : s.cpiHandler = coreLinkedCpiHandler percProgId)
    (hLay : InsWithdrawCalleeLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg) :
    (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat *
      (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat ≤
      (s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat *
        (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat ∧
    ((s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
      (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat) *
      (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat ≤
      ((s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
        (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat) *
        (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat := by
  obtain ⟨n', pool', receipt', owner', dex', mkt', destTok', mint', vaultPda', tokProg', percProg', ix', progId',
    hP0', _, _, hC1', hC2', hC3', hC4', hC5', hC6', hC7', hC8', hC9', _, _, _, _, _, _, _, _, _, hPost⟩ :=
    proofD_calleeLinked_insWithdraw_exact hSpLo hSpHi hExec
  rw [hP0] at hP0'; cases hP0'
  rw [hC1] at hC1'; injection hC1' with hr; subst hr; rw [hC2] at hC2'; injection hC2' with ho; subst ho
  rw [hC3] at hC3'; injection hC3' with hd; subst hd; rw [hC4] at hC4'; injection hC4' with hm; subst hm
  rw [hC5] at hC5'; injection hC5' with hs; subst hs; rw [hC6] at hC6'; injection hC6' with hmi; subst hmi
  rw [hC7] at hC7'; injection hC7' with hv; subst hv; rw [hC8] at hC8'; injection hC8' with ht; subst ht
  rw [hC9] at hC9'; injection hC9' with hpp; subst hpp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hStep⟩ :=
    hPost (by rw [hPercKey]; exact hMOwn) hMLen hMMag (by rw [hPercKey]; exact hCpi) hLay
  have ⟨_, hCash, hComb⟩ := hStep hBurnLt
  exact ⟨hCash, hComb⟩

/-- **Proof D Real-Chain Unconditional Cash Floor (`proofD_realChain_calleeLinked_unconditional_cash_floor`)**:
    Over ANY interleaved `RealChainCalleeLinkedTrace` of compiled `InsuranceModule.handleDeposit`,
    compiled `InsuranceModule.handleWithdraw`, real Core `Spec.ChainStepSummary` steps, and external
    no-ops:
    1. `0 < SN`
    2. `resN = false → (I0 + F0) * SN ≤ (IN + FN) * S0`
    3. Unconditional cash floor `(I0 + F0) * (10_000 - maxFrontBps) * SN ≤ IN * 10_000 * S0`
       (and at `maxFrontBps = 5000`: `(I0 + F0) * SN ≤ 2 * IN * S0`)
    4. Per-LP cash floor `∀ sh, (sh * (I0 + F0) * (10_000 - maxFrontBps)) / (10_000 * S0) ≤ (sh * IN) / SN`
    5. Zero-loss at `maxFrontBps = 0`: `I0 * SN ≤ IN * S0 ∧ ∀ sh, (sh * I0) / S0 ≤ (sh * IN) / SN`
    6. Zero LP-to-LP dilution on EVERY step changing `S` (`S2 ≠ S1`):
       `I1 * S2 ≤ I2 * S1 ∧ (I1 + F1) * S2 ≤ (I2 + F2) * S1`. -/
theorem proofD_realChain_calleeLinked_unconditional_cash_floor
    {df : DeploymentFacts} {mktKey poolKey : Pubkey} {maxFrontBps I0 F0 S0 IN FN SN : Nat} {resN : Bool}
    (hBps : maxFrontBps ≤ 10_000) (hS0 : 0 < S0)
    (hCap0 : F0 * 10_000 ≤ (I0 + F0) * maxFrontBps)
    (hTr : RealChainCalleeLinkedTrace df mktKey poolKey maxFrontBps (I0, F0, S0, false) (IN, FN, SN, resN)) :
    0 < SN ∧
    (resN = false → (I0 + F0) * SN ≤ (IN + FN) * S0) ∧
    (I0 + F0) * (10_000 - maxFrontBps) * SN ≤ IN * 10_000 * S0 ∧
    (maxFrontBps = 5000 → (I0 + F0) * SN ≤ 2 * IN * S0) ∧
    (∀ sh : Nat, (sh * (I0 + F0) * (10_000 - maxFrontBps)) / (10_000 * S0) ≤ (sh * IN) / SN) ∧
    (maxFrontBps = 0 → I0 * SN ≤ IN * S0 ∧ ∀ sh : Nat, (sh * I0) / S0 ≤ (sh * IN) / SN) ∧
    (∀ (I1 F1 S1 I2 F2 S2 : Nat) (res1 res2 : Bool),
      RealChainCalleeLinkedStep df mktKey poolKey maxFrontBps (I1, F1, S1, res1) (I2, F2, S2, res2) →
      S2 ≠ S1 →
      I1 * S2 ≤ I2 * S1 ∧ (I1 + F1) * S2 ≤ (I2 + F2) * S1) := by
  have hMain := proofD_calleeLinked_core_and_insurance_unconditional_cash_floor
    hBps hS0 hCap0 (realChainCalleeLinkedTrace_to_linkedInsTrace hTr)
  have h5000 : maxFrontBps = 5000 → (I0 + F0) * SN ≤ 2 * IN * S0 := by
    intro h5
    have hFl := hMain.2.2.1
    rw [h5] at hFl
    have hMul : ((I0 + F0) * SN) * 5000 ≤ (2 * IN * S0) * 5000 := by
      calc ((I0 + F0) * SN) * 5000
          = (I0 + F0) * (10_000 - 5000) * SN := by
              rw [show (10_000 : Nat) - 5000 = 5000 by rfl]; ac_rfl
        _ ≤ IN * 10_000 * S0 := hFl
        _ = (2 * IN * S0) * 5000 := by
            rw [show (10_000 : Nat) = 2 * 5000 by rfl]; ac_rfl
    exact Nat.le_of_mul_le_mul_right hMul (by decide)
  refine ⟨hMain.1, hMain.2.1, hMain.2.2.1, h5000, hMain.2.2.2.1, hMain.2.2.2.2, ?_⟩
  intro I1 F1 S1 I2 F2 S2 res1 res2 hStep hSNe
  cases hStep with
  | modDeposit hSpLo hSpHi hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 _ hPercKey hInit hCpi hLay =>
    exact linkedModDeposit_non_dilution hSpLo hSpHi hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9
      hPercKey hInit hCpi hLay
  | modWithdraw hSpLo hSpHi hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 _ hPercKey hMOwn hMLen hMMag hBurnLt hCpi hLay =>
    exact linkedModWithdraw_non_dilution hSpLo hSpHi hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9
      hPercKey hMOwn hMLen hMMag hBurnLt hCpi hLay
  | coreChainStep => exact absurd rfl hSNe
  | extNoop => exact absurd rfl hSNe

/-- **Proof D Multi-LP `maxFrontBps = 5000` Zero-Loss-Per-Share Theorem Under
    `ChainMktPnlSolventInv` + `ChainMktPotMutex` + Flat Active Market**:
    Combines `RealChainCalleeLinkedTrace` (`STATUS_ACTIVE`, `F₀ = 0`) with
    `ChainMktPnlSolventInv df cN mktKey pflKeys`, `ChainMktPotMutex df.percProgId mN`,
    and flat market (`rawBasisLong = 0 ∧ rawBasisShort = 0`) to prove:
    1. `0 < SN`
    2. `acctMktInsFronted mN = 0` (100% of fronts repaid!)
    3. `(acctMktTotalPosPnl mN).toNat ≤ (acctMktRealizedPool mN).toNat` (Gap 4: never cut while live!)
    4. `I0 * SN ≤ (acctMktInsurance mN).toNat * S0`
    5. `∀ sh : Nat, (sh * I0) / S0 ≤ (sh * (acctMktInsurance mN).toNat) / SN`
       (**ZERO LOSS PER LP SHARE EVEN AT `maxFrontBps = 5000`!**). -/
theorem proofD_realChain_calleeLinked_ins5000_zero_loss_per_share_when_flat
    {df : DeploymentFacts} {mktKey poolKey : Pubkey} {cN : Chain} {pflKeys : List Pubkey} {mN : ChainAcct}
    {maxFrontBps I0 S0 SN : Nat}
    (hBps : maxFrontBps ≤ 10_000) (hS0 : 0 < S0)
    (hMN : cN.accts mktKey = some mN)
    (hLN : isLiveMktAcct df.percProgId mN)
    (hDexN : acctMktDex mN = df.dexKey)
    (hActN : acctMktStatus mN = STATUS_ACTIVE)
    (hPnlSolvN : ChainMktPnlSolventInv df cN mktKey pflKeys)
    (hFlatL : acctMktRawBasisLong mN = 0)
    (hFlatS : acctMktRawBasisShort mN = 0)
    (hMutexN : ChainMktPotMutex df.percProgId mN)
    (hTr : RealChainCalleeLinkedTrace df mktKey poolKey maxFrontBps
      (I0, 0, S0, false) ((acctMktInsurance mN).toNat, (acctMktInsFronted mN).toNat, SN, false)) :
    0 < SN ∧
    acctMktInsFronted mN = 0 ∧
    (acctMktTotalPosPnl mN).toNat ≤ (acctMktRealizedPool mN).toNat ∧
    I0 * SN ≤ (acctMktInsurance mN).toNat * S0 ∧
    ∀ sh : Nat, (sh * I0) / S0 ≤ (sh * (acctMktInsurance mN).toNat) / SN := by
  obtain ⟨_, hPot⟩ :=
    active_flat_market_pool_ge_totPnl_plus_fronted hPnlSolvN hMN hLN hDexN hActN hFlatL hFlatS
  have hMutNat : (acctMktRealizedPool mN).toNat = 0 ∨ (acctMktInsFronted mN).toNat = 0 := by
    rcases hMutexN hLN with hP | hF
    · exact Or.inl (by rw [hP]; rfl)
    · exact Or.inr (by rw [hF]; rfl)
  have hFrontNat0 : (acctMktInsFronted mN).toNat = 0 := by
    rcases hMutNat with hP0 | hF0'
    · omega
    · exact hF0'
  have hFront0 : acctMktInsFronted mN = 0 := UInt64.toNat_inj.mp hFrontNat0
  obtain ⟨hSN, hNonRes, _⟩ :=
    proofD_realChain_calleeLinked_unconditional_cash_floor hBps hS0 (by simp) hTr
  have hKey : I0 * SN ≤ (acctMktInsurance mN).toNat * S0 := by
    have h1 := hNonRes rfl
    rw [hFrontNat0] at h1
    simpa using h1
  refine ⟨hSN, hFront0, hPot, hKey, ?_⟩
  intro sh
  have hMid : sh * I0 * SN ≤ sh * (acctMktInsurance mN).toNat * S0 := by
    calc sh * I0 * SN = sh * (I0 * SN) := by rw [Nat.mul_assoc]
      _ ≤ sh * ((acctMktInsurance mN).toNat * S0) := Nat.mul_le_mul_left sh hKey
      _ = sh * (acctMktInsurance mN).toNat * S0 := by rw [Nat.mul_assoc]
  calc sh * I0 / S0
      = sh * I0 * SN / (S0 * SN) := (Nat.mul_div_mul_right (sh * I0) S0 hSN).symm
    _ ≤ sh * (acctMktInsurance mN).toNat * S0 / (S0 * SN) := Nat.div_le_div_right hMid
    _ = sh * (acctMktInsurance mN).toNat / SN := by
        rw [Nat.mul_comm (sh * (acctMktInsurance mN).toNat) S0]
        exact Nat.mul_div_mul_left (sh * (acctMktInsurance mN).toNat) SN hS0

/-- Bridge a `KeeperTraceAlgebra.KeeperGuardedStep` directly into `RealChainCalleeLinkedStep`
    (preserving `STATUS_ACTIVE` throughout, with ZERO external `MktInsStepLaw` residual hypotheses). -/
theorem keeperGuardedStep_to_realChainCalleeLinkedStep
    {df : DeploymentFacts} {mktKey poolKey : Pubkey} {c1 c2 : Chain} {signers : List Pubkey}
    {m1 m2 : ChainAcct} {maxFrontBps S : Nat}
    (hK : KeeperGuardedStep df mktKey c1 c2 signers)
    (hM1 : c1.accts mktKey = some m1) (hM2 : c2.accts mktKey = some m2)
    (hL1 : isLiveMktAcct df.percProgId m1)
    (hDex1 : acctMktDex m1 = df.dexKey)
    (hAdl1 : ChainMktAdlProRataInv df.percProgId m1)
    (hMaxF1 : ChainMktMaxFrontValid df.percProgId m1)
    (hSt1 : chainMktStatus c1 mktKey = STATUS_ACTIVE)
    (hAuthEq : acctMktInsuranceAuth m1 = poolKey)
    (hPoolNZ : poolKey ≠ Pubkey.zero)
    (hMaxBps : (acctMktMaxFrontBps m1).toNat = maxFrontBps) :
    RealChainCalleeLinkedStep df mktKey poolKey maxFrontBps
      ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S, false)
      ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S, false) := by
  obtain ⟨w, hKeeper, hNoBuf, hNoIns, hNoStale⟩ := hK
  obtain ⟨⟨m2', hM2', hL2'⟩, _, _, _, _, _, hSt2, _⟩ :=
    step_honestKeeper_preserves_buffer_adl_active w hKeeper hNoBuf
      hM1 hL1 hDex1 hAdl1 hMaxF1 hSt1 hNoStale
  rw [hM2] at hM2'; cases hM2'
  have hM1St : acctMktStatus m1 = STATUS_ACTIVE := by
    unfold chainMktStatus Chain.acctOrEmpty at hSt1; rw [hM1] at hSt1; exact hSt1
  have hM2St : acctMktStatus m2 = STATUS_ACTIVE := by
    unfold chainMktStatus Chain.acctOrEmpty at hSt2; rw [hM2] at hSt2; exact hSt2
  have hNoSig : poolKey ∉ signers := by
    unfold StepNoAuthInsWithdraw chainMktInsuranceAuth Chain.acctOrEmpty at hNoIns
    rw [hM1, hAuthEq] at hNoIns; exact hNoIns
  have hDec1 : decide (acctMktStatus m1 = STATUS_RESOLVED) = false := by rw [hM1St]; decide
  have hDec2 : decide (acctMktStatus m2 = STATUS_RESOLVED) = false := by rw [hM2St]; decide
  have hCore := RealChainCalleeLinkedStep.coreChainStep (S := S) w hM1 hM2 hL1 hL2' hMaxF1 hAuthEq hPoolNZ hNoSig
    hMaxBps
  rwa [hDec1, hDec2] at hCore

/-- Lift an entire real honest-keeper `RelTrace (KeeperGuardedStep df mktKey) c0 cN` into
    `RealChainCalleeLinkedTrace df mktKey (chainMktInsuranceAuth c0 mktKey) (chainMktMaxFrontBps c0 mktKey).toNat`
    (keeping `STATUS_ACTIVE` and pool shares `S` fixed across Core steps, with ZERO residual hypotheses). -/
theorem keeper_relTrace_to_realChainCalleeLinkedTrace
    {df : DeploymentFacts} {mktKey : Pubkey} {c0 cN : Chain} {S : Nat}
    (hTr : RelTrace (KeeperGuardedStep df mktKey) c0 cN)
    (hRules0 : ChainMktCreationRules df c0 mktKey)
    (hSt0 : chainMktStatus c0 mktKey = STATUS_ACTIVE)
    (hDex0 : chainMktDex c0 mktKey = df.dexKey)
    (hAdl0 : ∀ m0 : ChainAcct, c0.accts mktKey = some m0 → ChainMktAdlProRataInv df.percProgId m0)
    (hMaxFr0 : ∀ m0 : ChainAcct, c0.accts mktKey = some m0 → ChainMktMaxFrontValid df.percProgId m0)
    (hAuthNZ0 : chainMktInsuranceAuth c0 mktKey ≠ Pubkey.zero) :
    RealChainCalleeLinkedTrace df mktKey (chainMktInsuranceAuth c0 mktKey) (chainMktMaxFrontBps c0 mktKey).toNat
      ((chainMktInsurance c0 mktKey).toNat, (chainMktInsFronted c0 mktKey).toNat, S, false)
      ((chainMktInsurance cN mktKey).toNat, (chainMktInsFronted cN mktKey).toNat, S, false) := by
  let poolKey := chainMktInsuranceAuth c0 mktKey
  let maxFrontBps := (chainMktMaxFrontBps c0 mktKey).toNat
  have hInv : ChainMktCreationRules df cN mktKey ∧
      chainMktStatus cN mktKey = STATUS_ACTIVE ∧
      (∀ m : ChainAcct, cN.accts mktKey = some m →
        acctMktDex m = df.dexKey ∧
        ChainMktAdlProRataInv df.percProgId m ∧
        ChainMktMaxFrontValid df.percProgId m ∧
        acctMktMaxFrontBps m = chainMktMaxFrontBps c0 mktKey ∧
        acctMktInsuranceAuth m = poolKey) ∧
      RealChainCalleeLinkedTrace df mktKey poolKey maxFrontBps
        ((chainMktInsurance c0 mktKey).toNat, (chainMktInsFronted c0 mktKey).toNat, S, false)
        ((chainMktInsurance cN mktKey).toNat, (chainMktInsFronted cN mktKey).toNat, S, false) := by
    induction hTr with
    | nil =>
      refine ⟨hRules0, hSt0, fun m hm => ?_, Star.refl _⟩
      have hOr : c0.acctOrEmpty mktKey = m := by unfold Chain.acctOrEmpty; rw [hm]
      exact ⟨by unfold chainMktDex at hDex0; rw [hOr] at hDex0; exact hDex0,
        hAdl0 m hm, hMaxFr0 m hm,
        by unfold chainMktMaxFrontBps; rw [hOr],
        by unfold poolKey chainMktInsuranceAuth; rw [hOr]⟩
    | @snoc c1 c2 signers _ hStep ih =>
      rcases ih with ⟨hRules1, hSt1, hMkt1, hTr1⟩
      rcases hRules1 with ⟨m1, h1, hLive1, h5, hGap, hCap⟩
      have hRules1' : ChainMktCreationRules df c1 mktKey := ⟨m1, h1, hLive1, h5, hGap, hCap⟩
      rcases hMkt1 m1 h1 with ⟨hDex1, hAdl1, hMaxFr1, hMaxFrBps1, hInsAuth1⟩
      rcases hStep with ⟨w, hKeeper, hNoBuf, hNoIns, hNoStale⟩
      obtain ⟨⟨m2, h2, hLive2⟩, _, _, _, _, _, hSt2, _⟩ :=
        step_honestKeeper_preserves_buffer_adl_active w hKeeper hNoBuf
          h1 hLive1 hDex1 hAdl1 hMaxFr1 hSt1 hNoStale
      have hRules2 := creationRules_preserved_by_step w hRules1' h2 hLive2
      rcases mktBirthFrozen_preserves_fields (w.mktBirthFrozen mktKey m1 m2 h1 h2 hLive1 hLive2) with
        ⟨_, _, hFrzDex, _, _, _, _, _, _, _, _, _, _, _, _, hFrzMaxFr, hFrzInsAuth, _⟩
      have hStepRC := keeperGuardedStep_to_realChainCalleeLinkedStep (S := S)
        ⟨w, hKeeper, hNoBuf, hNoIns, hNoStale⟩
        h1 h2 hLive1 hDex1 hAdl1 hMaxFr1 hSt1 hInsAuth1 hAuthNZ0
        (by rw [hMaxFrBps1])
      have hOr1 : c1.acctOrEmpty mktKey = m1 := by unfold Chain.acctOrEmpty; rw [h1]
      have hOr2 : c2.acctOrEmpty mktKey = m2 := by unfold Chain.acctOrEmpty; rw [h2]
      have hStepRC' : RealChainCalleeLinkedStep df mktKey poolKey maxFrontBps
          ((chainMktInsurance c1 mktKey).toNat, (chainMktInsFronted c1 mktKey).toNat, S, false)
          ((chainMktInsurance c2 mktKey).toNat, (chainMktInsFronted c2 mktKey).toNat, S, false) := by
        unfold chainMktInsurance chainMktInsFronted
        rw [hOr1, hOr2]
        exact hStepRC
      refine ⟨hRules2, hSt2, fun m2' h2' => ?_, Star.snoc hTr1 hStepRC'⟩
      rw [h2] at h2'; cases h2'
      exact ⟨hFrzDex.trans hDex1,
        w.mktAdlProRataPres mktKey m1 m2 h1 h2 hAdl1,
        w.mktMaxFrontPres mktKey m1 m2 h1 h2 hMaxFr1,
        hFrzMaxFr.trans hMaxFrBps1,
        hFrzInsAuth.trans hInsAuth1⟩
  exact hInv.2.2.2

/-- **Gap C Non-Flat Multi-LP Zero-Loss-Per-Share at Arbitrary Standing `OI > 0`
    (`proofD_realChain_calleeLinked_ins5000_zero_loss_per_share_when_refreshed`)**:
    NO flat (`oi = 0`) hypothesis needed! Whenever all live legs on `mktKey` are refreshed
    (`entryK = kSide`) at `cN`, `insFronted = 0`, `totalPosPnl ≤ realizedPool`, and every LP share
    has non-decreasing redemption value `(sh * I0) / S0 ≤ (sh * IN) / SN`! -/
theorem proofD_realChain_calleeLinked_ins5000_zero_loss_per_share_when_refreshed
    {df : DeploymentFacts} {mktKey poolKey : Pubkey} {cN : Chain} {pflKeys : List Pubkey} {mN : ChainAcct}
    {maxFrontBps I0 S0 SN : Nat}
    (hBps : maxFrontBps ≤ 10_000) (hS0 : 0 < S0)
    (hMN : cN.accts mktKey = some mN)
    (hLN : isLiveMktAcct df.percProgId mN)
    (hDexN : acctMktDex mN = df.dexKey)
    (hActN : acctMktStatus mN = STATUS_ACTIVE)
    (hPnlSolvN : ChainMktPnlSolventInv df cN mktKey pflKeys)
    (hRefL : ∀ pKey ∈ pflKeys, ∀ p, cN.accts pKey = some p →
      isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      ∀ i < MAX_LEGS.toNat,
        acctLegActive p i ≠ 0 → acctLegMarket p i = mktKey → acctLegSide p i = SIDE_LONG →
        (acctLegEntryK p i).toNat = (acctMktKLong mN).toNat)
    (hRefS : ∀ pKey ∈ pflKeys, ∀ p, cN.accts pKey = some p →
      isLivePflAcct df.percProgId p → acctPflDex p = df.dexKey →
      ∀ i < MAX_LEGS.toNat,
        acctLegActive p i ≠ 0 → acctLegMarket p i = mktKey → acctLegSide p i = SIDE_SHORT →
        (acctLegEntryK p i).toNat = (acctMktKShort mN).toNat)
    (hMutexN : ChainMktPotMutex df.percProgId mN)
    (hTr : RealChainCalleeLinkedTrace df mktKey poolKey maxFrontBps
      (I0, 0, S0, false) ((acctMktInsurance mN).toNat, (acctMktInsFronted mN).toNat, SN, false)) :
    0 < SN ∧
    acctMktInsFronted mN = 0 ∧
    (acctMktTotalPosPnl mN).toNat ≤ (acctMktRealizedPool mN).toNat ∧
    I0 * SN ≤ (acctMktInsurance mN).toNat * S0 ∧
    ∀ sh : Nat, (sh * I0) / S0 ≤ (sh * (acctMktInsurance mN).toNat) / SN := by
  obtain ⟨hSN, hNonRes, _⟩ :=
    proofD_realChain_calleeLinked_unconditional_cash_floor hBps hS0 (by simp) hTr
  have hNav : I0 * SN ≤ ((acctMktInsurance mN).toNat + (acctMktInsFronted mN).toNat) * S0 := hNonRes rfl
  obtain ⟨hF0, hPot, hKey, hSh⟩ :=
    active_refreshed_multi_lp_zero_loss_per_share hS0 hSN hPnlSolvN hMN hLN hDexN hActN
      hRefL hRefS hMutexN hNav
  exact ⟨hSN, hF0, hPot, hKey, hSh⟩

/-- **Gap C Universal Any-State `maxFrontBps ≤ 5000` Cash Floor & Repaid Zero-Loss**:
    Holds at ANY active state (even unrefreshed with `OI > 0` and `F_N > 0`):
    1. `0 < SN`,
    2. `I0 * SN ≤ (IN + FN) * S0` (exact NAV per share non-decreasing),
    3. `I0 * SN ≤ 2 * IN * S0` (at least 50% liquid per-share cash floor when `F_N` within cap),
    4. `FN = 0 → I0 * SN ≤ IN * S0 ∧ ∀ sh, (sh * I0) / S0 ≤ (sh * IN) / SN`. -/
theorem proofD_realChain_calleeLinked_ins5000_any_state_floor
    {df : DeploymentFacts} {mktKey poolKey : Pubkey}
    {maxFrontBps I0 S0 IN FN SN : Nat}
    (hBps : maxFrontBps ≤ 5000) (hS0 : 0 < S0)
    (hCapN : FN * 10_000 ≤ (IN + FN) * maxFrontBps)
    (hTr : RealChainCalleeLinkedTrace df mktKey poolKey maxFrontBps (I0, 0, S0, false) (IN, FN, SN, false)) :
    0 < SN ∧
    I0 * SN ≤ (IN + FN) * S0 ∧
    I0 * SN ≤ 2 * IN * S0 ∧
    (FN = 0 → I0 * SN ≤ IN * S0 ∧ ∀ sh : Nat, (sh * I0) / S0 ≤ (sh * IN) / SN) := by
  obtain ⟨hSN, hNonRes, _⟩ :=
    proofD_realChain_calleeLinked_unconditional_cash_floor (by omega) hS0 (by simp) hTr
  have hNav : I0 * SN ≤ (IN + FN) * S0 := hNonRes rfl
  obtain ⟨hFloor50, hRepaid⟩ := maxFront5000_bounty_not_claimable_arith hBps hS0 hSN hNav hCapN
  exact ⟨hSN, hNav, hFloor50, hRepaid⟩

end RealChainBridge

end Percolator.Verify.ProofD
