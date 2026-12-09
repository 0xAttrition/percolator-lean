/-
  Percolator.Verify.TypedLiqMeta

  Runtime-metadata preservation (`cpiHandler`, `callerProgramId`, clock, rent: lean-svm's `SvmMetaPres`) of the
  compiled kernels that run in `handleLiquidate` *before* the vault-signed fee CPI, and of the fee CPI itself
  (`CPI.tokenTransferCheckedSigned`, through a public mirror of the outlined executor).  This is what discharges the
  `hHand : sD.cpiHandler = hCpi` / `hCaller` premises of the fee-transfer bridge.

  Pure Lean 4 kernel ONLY, 0 `sorry`, no heartbeat bumps.
-/
import Percolator.Verify.TypedTradeWire1
import LeanSVM.Verify.MonadPres

namespace Percolator.Verify.TypedLiqMeta

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps

theorem mp_addErr (b o d e : UInt64) : SvmMetaPres (addU64AtErr b o d e) := by
  intro s r s' h
  obtain ⟨-, -, -, rfl⟩ := (addU64AtErr_ok_iff _ _ _ _ _ _ _).mp h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option hygiene false in
macro "mps" : tactic => `(tactic| first
  | with_reducible apply SvmMetaPres.bind
  | with_reducible apply SvmMetaPres.ite
  | with_reducible apply SvmMetaPres.cond
  | with_reducible apply SvmMetaPres.dite
  | with_reducible exact SvmMetaPres.pure _
  | with_reducible exact SvmMetaPres.ld64 _ _ | with_reducible exact SvmMetaPres.ld8 _ _
  | with_reducible exact SvmMetaPres.ld32 _ _ | with_reducible exact SvmMetaPres.ld16 _ _
  | with_reducible exact SvmMetaPres.st64 _ _ _ | with_reducible exact SvmMetaPres.st8 _ _ _
  | with_reducible exact SvmMetaPres.st32 _ _ _
  | with_reducible exact SvmMetaPres.rawLoadU64 _ | with_reducible exact SvmMetaPres.rawLoadU8 _
  | with_reducible exact SvmMetaPres.dlen _ | with_reducible exact SvmMetaPres.req _ _ | with_reducible exact SvmMetaPres.ca _ _
  | with_reducible exact SvmMetaPres.cs _ _ _ | with_reducible exact SvmMetaPres.add64 _ _ _
  | with_reducible exact SvmMetaPres.sub64 _ _ _ _
  | with_reducible exact mp_addErr _ _ _ _
  | with_reducible exact SvmMetaPres.md _ _ _ | with_reducible exact SvmMetaPres.mdc _ _ _
  | with_reducible exact SvmMetaPres.fail _
  | with_reducible exact SvmMetaPres.stackAlloc _
  | with_reducible exact mp_mdSat _ _ _ | with_reducible exact mp_mdcSat _ _ _
  | with_reducible exact mp_csg _ _ _ | with_reducible exact mp_cml _ _ _
  | with_reducible exact mp_wos _ _ _ _ | with_reducible exact mp_sfl _ _ _ _ _ _ _
  | with_reducible exact mp_rfp _ _ _ _ _ _ _ | with_reducible exact mp_rwp _ _ _ _
  | with_reducible exact mp_eqc _ _ _ | with_reducible exact mp_aeq _ _ _ _
  | with_reducible exact mp_cmr _ _ _ | with_reducible exact mp_cmf _ _ _ _ | with_reducible exact mp_cmaf _ _ _ _ _ _
  | with_reducible exact mp_sEff _ _ _ | with_reducible exact mp_lEff _ _
  | with_reducible exact mp_sync _ _ _ _
  | with_reducible exact SvmMetaPres.of_pureM (PureM.nextCursor _)
  | with_reducible exact mp_clock
  | with_reducible exact mp_wm _ _ _ _
  | with_reducible exact mp_wai _ _
  | with_reducible exact mp_wins _ _ _ _ _ _
  | with_reducible exact sysInvokeSignedC_preservesMeta _ _ _ _ _
  | with_reducible exact mp_mirror _ _ _ _ _
  | with_reducible exact hrec
  | with_reducible exact mp_rke _ _ _
  | with_reducible exact mp_lcc _ _ _
  | with_reducible exact mp_findArr _ _ _ _ _ rfl
  | with_reducible exact mp_findTrail _ _ _ _ rfl
  | with_reducible exact mp_vlfa _ _ _ _ _ _
  | with_reducible exact mp_vlmf _ _ _ _ _
  | with_reducible exact mp_pubkeyEq _ _
  | with_reducible intro _)

macro "mpk" : tactic => `(tactic| (ikunf; repeat' mps))

theorem mp_mdSat (a b d : UInt64) : SvmMetaPres (mulDiv64Sat a b d) := by unfold mulDiv64Sat; mpk
theorem mp_mdcSat (a b d : UInt64) : SvmMetaPres (mulDiv64CeilSat a b d) := by unfold mulDiv64CeilSat; mpk
theorem mp_csg (m p g : UInt64) : SvmMetaPres (creditSatGain m p g) := by unfold creditSatGain; mpk
theorem mp_cml (d m c : UInt64) : SvmMetaPres (creditMarketFromLoser d m c) := by unfold creditMarketFromLoser; mpk
theorem mp_wos (d m s : UInt64) (ab : Bool) : SvmMetaPres (writeOffShortfall d m s ab) := by
  unfold writeOffShortfall; mpk
theorem mp_sfl (d m p lp pp l : UInt64) (ab : Bool) : SvmMetaPres (settleFirewallLoss d m p lp pp l ab) := by
  unfold settleFirewallLoss; mpk
theorem mp_rfp (d m f a b c e : UInt64) : SvmMetaPres (realizeFrontedPnl d m f a b c e) := by
  unfold realizeFrontedPnl; mpk
theorem mp_rwp (d m f a : UInt64) : SvmMetaPres (realizeWinnerPnl d m f a) := by
  unfold realizeWinnerPnl; mpk
theorem mp_eqc (a b c : UInt64) : SvmMetaPres (effQtyCeil a b c) := by unfold effQtyCeil; mpk
theorem mp_aeq (p : Bool) (a b c : UInt64) : SvmMetaPres (activeEffQty p a b c) := by unfold activeEffQty; mpk
theorem mp_sEff (m : UInt64) (s : UInt8) (r : UInt64) : SvmMetaPres (sideEffQty m s r) := by unfold sideEffQty; mpk
theorem mp_lEff (a b : UInt64) : SvmMetaPres (legEffectiveQty a b) := by unfold legEffectiveQty; mpk
theorem mp_cmr (a b c : UInt64) : SvmMetaPres (computeMarginReq a b c) := by unfold computeMarginReq; mpk
theorem mp_cmf (a b c d : UInt64) : SvmMetaPres (computeMarginWithFloor a b c d) := by
  unfold computeMarginWithFloor; mpk
theorem mp_cmaf (a b c d e f : UInt64) : SvmMetaPres (computeMarginWithAdlFloor a b c d e f) := by
  unfold computeMarginWithAdlFloor; mpk
theorem mp_sync (m p i c : UInt64) : SvmMetaPres (syncLegMargins m p i c) := by unfold syncLegMargins; mpk

theorem mp_clock : SvmMetaPres Core.Kernels.getClockSlot := by
  unfold Core.Kernels.getClockSlot
  exact SvmMetaPres.bind (SvmMetaPres.stackAlloc 40) fun _ => SvmMetaPres.bind (SvmMetaPres.getClock _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.req _ _) fun _ => SvmMetaPres.ld64 _ _

theorem mp_settle (d m p i c : UInt64) (ab : Bool) : SvmMetaPres (settleAndRefreshLeg d m p i c ab) := by
  unfold settleAndRefreshLeg; mpk

theorem mp_lcc (a b c : UInt64) : SvmMetaPres (legCloseCap a b c) := by unfold legCloseCap; mpk
theorem mp_pubkeyEq (a b : UInt64) : SvmMetaPres (pubkeyEq a b) := by
  unfold pubkeyEq; repeat' mps

theorem mp_rke (a b e : UInt64) : SvmMetaPres (requireKeyEq a b e) := by
  unfold requireKeyEq
  exact SvmMetaPres.bind (mp_pubkeyEq a b) fun _ => SvmMetaPres.req _ _

theorem mp_findArr (mktArr lpKey count : UInt64) :
    ∀ (n : Nat) (i : UInt64), count.toNat - i.toNat = n → SvmMetaPres (findMktInArrLoop mktArr lpKey i count) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro i hn
  rw [findMktInArrLoop]
  split
  · rename_i hlt
    have hlt' := UInt64.lt_iff_toNat_lt.mp hlt
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hadd : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
    refine SvmMetaPres.bind (SvmMetaPres.ld64 _ _) fun m => SvmMetaPres.bind (mp_pubkeyEq _ _) fun b => ?_
    by_cases hb : b = true
    · simp only [hb, ↓reduceIte]; exact SvmMetaPres.pure _
    · simp only [hb]
      exact ih (count.toNat - (i + 1).toNat) (by omega) (i + 1) rfl
  · exact SvmMetaPres.pure _

theorem mp_findTrail (lpKey : UInt64) :
    ∀ (n : Nat) (cur rem : UInt64), rem.toNat = n → SvmMetaPres (findMktInTrailLoop cur lpKey rem) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro cur rem hn
  rw [findMktInTrailLoop]
  split
  · rename_i hpos
    have hpos' : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp hpos
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hsub : (rem - 1).toNat = rem.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
    have hrec : SvmMetaPres (AccountView.nextCursor cur >>= fun nxt => findMktInTrailLoop nxt lpKey (rem - 1)) :=
      SvmMetaPres.bind (SvmMetaPres.of_pureM (PureM.nextCursor _)) fun nxt =>
        ih (rem.toNat - 1) (by omega) nxt (rem - 1) hsub
    dsimp only
    refine SvmMetaPres.bind (SvmMetaPres.rawLoadU8 _) fun u => ?_
    by_cases hc : (u == ABI.nonDupMarker) = true
    · simp only [hc, ↓reduceIte]
      refine SvmMetaPres.bind (mp_pubkeyEq _ _) fun b => ?_
      by_cases hb : b = true
      · simp only [hb, ↓reduceIte]; exact SvmMetaPres.pure _
      · simp only [hb]; exact hrec
    · simp only [hc]; exact hrec
  · exact SvmMetaPres.pure _

theorem mp_vlfa (a b c d e : UInt64) (f : Bool) : SvmMetaPres (verifyLegFreshAgainstMkt a b c d e f) := by
  unfold verifyLegFreshAgainstMkt; mpk

theorem mp_vlmf (a b c d : UInt64) (f : Bool) : SvmMetaPres (verifyLegMktFresh a b c d f) := by
  unfold verifyLegMktFresh FreshCtx.get_progId FreshCtx.get_mktArr FreshCtx.get_nArr FreshCtx.get_trailStart FreshCtx.get_trailCnt
  ikunf; repeat' mps


theorem mp_scc (m : UInt64) (s : UInt8) (r : UInt64) : SvmMetaPres (sideCloseCap m s r) := by unfold sideCloseCap; mpk

theorem mp_cafl (p c cs : UInt64) (rl : Bool) :
    ∀ (n : Nat) (idx : UInt64), (MAX_LEGS - idx).toNat = n → SvmMetaPres (checkAllLegsFreshLoop p c cs idx rl) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro idx hn
  rw [checkAllLegsFreshLoop]
  split
  · exact SvmMetaPres.pure _
  · rename_i hlt
    have hlt' : idx.toNat < 8 := by
      have : ¬ (idx ≥ MAX_LEGS) := hlt
      have h8 : MAX_LEGS.toNat = 8 := rfl
      exact by have := mt UInt64.le_iff_toNat_le.mpr (by simpa using this); omega
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have hadd : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
    have hrec : SvmMetaPres (checkAllLegsFreshLoop p c cs (idx + 1) rl) := by
      refine ih (MAX_LEGS - (idx + 1)).toNat ?_ (idx + 1) rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))] at hn ⊢
      omega
    ikunf
    repeat' mps

/-- Public mirror of the (private) outlined `cpiExecTransferChecked`. -/
def mirrorExecTC (tokProg : AccountView) (accs4Ptr : Ptr)
    (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  let source ← loadU64 accs4Ptr 0; let mint ← loadU64 accs4Ptr 8
  let dest ← loadU64 accs4Ptr 16; let authority ← loadU64 accs4Ptr 24
  let buf ← stackAlloc 344; let metas := buf + 40; let infos := buf + 104; let data := buf + 328
  storeU8 data 0 12; storeU64 data 1 amount; storeU8 data 9 decimals
  CPI.writeMeta metas source 1 0; CPI.writeMeta (metas + 16) mint 0 0
  CPI.writeMeta (metas + 32) dest 1 0; CPI.writeMeta (metas + 48) authority 0 1
  CPI.writeAccountInfo infos source; CPI.writeAccountInfo (infos + 56) mint
  CPI.writeAccountInfo (infos + 112) dest; CPI.writeAccountInfo (infos + 168) authority
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos 4 signersPtr signersLen
  SolanaM.require (rc == 0) rc

theorem mp_wm (m a : UInt64) (w sg : UInt8) : SvmMetaPres (CPI.writeMeta m a w sg) := by
  unfold CPI.writeMeta; repeat' mps
theorem mp_wai (p a : UInt64) : SvmMetaPres (CPI.writeAccountInfo p a) := by
  unfold CPI.writeAccountInfo; repeat' mps
theorem mp_wins (a b c d e f : UInt64) : SvmMetaPres (CPI.writeInstruction a b c d e f) := by
  unfold CPI.writeInstruction; repeat' mps

theorem mp_mirror (tokProg : AccountView) (accs4Ptr : Ptr) (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) :
    SvmMetaPres (mirrorExecTC tokProg accs4Ptr amount decimals signersPtr) := by
  unfold mirrorExecTC; repeat' mps

theorem mp_cpi (tokProg source mint dest auth : AccountView) (amount : UInt64) (dec : UInt8)
    (tag : UInt32) (seed : Ptr) (bump : UInt8) :
    SvmMetaPres (CPI.tokenTransferCheckedSigned tokProg source mint dest auth amount dec tag seed bump) := by
  have hDef : CPI.tokenTransferCheckedSigned tokProg source mint dest auth amount dec tag seed bump =
      (do let sbuf ← stackAlloc 104; storeU64 sbuf 0 source; storeU64 sbuf 8 mint; storeU64 sbuf 16 dest; storeU64 sbuf 24 auth
          storeU32 (sbuf + 32) 0 tag; storeU8 (sbuf + 32) 4 bump
          storeU64 (sbuf + 40) 0 (sbuf + 32); storeU64 (sbuf + 40) 8 4; storeU64 (sbuf + 40) 16 seed
          storeU64 (sbuf + 40) 24 32; storeU64 (sbuf + 40) 32 (sbuf + 32 + 4); storeU64 (sbuf + 40) 40 1
          storeU64 (sbuf + 88) 0 (sbuf + 40); storeU64 (sbuf + 88) 8 3
          mirrorExecTC tokProg sbuf amount dec (sbuf + 88)) := rfl
  rw [hDef]
  repeat' mps

/-- Preservation of the runtime fields that matter for CPIs (`cpiHandler`, `callerProgramId`) between two states. -/
def MPq (s s' : SvmState) : Prop := s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId

theorem MPq.refl (s : SvmState) : MPq s s := ⟨rfl, rfl⟩

theorem MPq.trans {s1 s2 s3 : SvmState} (h1 : MPq s1 s2) (h2 : MPq s2 s3) : MPq s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem MPq.of_pres {α : Type} {m : SolanaM α} (hp : SvmMetaPres m) {s s' : SvmState} {a : α}
    (h : m s = .ok a s') : MPq s s' :=
  ⟨(hp s a s' h).2.2.2.2.2.2.2, (hp s a s' h).2.2.2.2.2.2.1⟩

theorem MPq.of_pure {α : Type} {m : SolanaM α} (hp : PureM m) {s s' : SvmState} {a : α}
    (h : m s = .ok a s') : MPq s s' := by
  have := hp s a s' h; subst this; exact MPq.refl _

end Percolator.Verify.TypedLiqMeta
