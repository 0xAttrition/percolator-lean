import Percolator.Verify.TypedWindDownZeroPnlSweep
import Percolator.Verify.TypedWindDownLosingComplete

/-!
# Zero-PnL `ResolveMarket` Constructive Step (Issue #135 Follow-Up)

Proves that `Core.dispatch` executes `ResolveMarket` (`IxOp.resolveMarket = 14`) cleanly when
`totalPosPnl = 0` (covering both empty wind-down markets with `realizedPool = insurance = buffer = 0`
and nonzero-dust zero-PnL markets whose dust sweeps to insurance), yielding `Done (resolvedM M) D 0`
with zero `ClaimResolved` transactions required.
-/

namespace Percolator.Verify.TypedWindDownZeroPnlResolve

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto
open ChainLiveness TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete
open TypedWindDownMulti TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete
open TypedWindDownZeroPnlSweep

private theorem read_pre_z {c metas sg ix pid n} {α : Type} (codec : TypedStructCodec α)
    (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} (nd : b.nonDup i = true) {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) (le : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.readBytes a.data = codec.read b.sPre (b.dataPtr i.val) := by
  simpa only [slot_acct b ha, TxSlotBundle.dataPtr] using ((slotFacts b i.isLt nd).readStruct codec le).symm

private theorem slot_prep_z {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) (i : Fin n)
    {a : ChainAcct} {sz : UInt64} {magic : UInt32} (nd : b.nonDup i = true) (ha : c.accts (b.key i) = some a)
    (ho : a.owner = pid) (hs : a.data.size = sz.toNat) (fit : 4 ≤ sz.toNat) (hm : byteArrayReadU32 a.data 0 = magic) :
    checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic PErr.invalidMagic b.sPre = .ok () b.sPre ∧
      SpanValid (b.dataPtr i.val) sz ∧ sz.toNat ≤ (b.acct i).data.size := by
  have om := owned_magic b nd ha ho hs fit hm (err := PErr.invalidMagic)
  obtain ⟨-, -, -, -, -, -, hsp⟩ := b.lift_checkOwnedMagic nd fit om
  exact ⟨om, hsp, slot_acct b ha ▸ Nat.le_of_eq hs.symm⟩

/-- Constructive `Core.dispatch` proof of `ResolveMarket` when `totalPosPnl = 0`. -/
theorem op16_resolveMarket_zero_pnl_constructive (c : Chain) (pid dexKey mktKey : Pubkey)
    (d m : ChainAcct) (distinct : dexKey ≠ mktKey) (hd : c.accts dexKey = some d)
    (hm : c.accts mktKey = some m) (do' : d.owner = pid) (mo : m.owner = pid)
    (ds : d.data.size = Dex.size.toNat) (ms : m.data.size = Market.size.toNat)
    (dm : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (mm : (Market.readBytes m.data).magic = MAGIC_MARKET)
    (linked : (Market.readBytes m.data).dex = dexKey)
    (wind : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (ol : (Market.readBytes m.data).oiLong = 0) (os : (Market.readBytes m.data).oiShort = 0)
    (rl : (Market.readBytes m.data).rawBasisLong = 0)
    (rs : (Market.readBytes m.data).rawBasisShort = 0)
    (flat : (Market.readBytes m.data).activeLegs = 0)
    (pnl0 : (Market.readBytes m.data).totalPosPnl = 0)
    (hok : ZeroPnlResolveOk (Dex.readBytes d.data) (Market.readBytes m.data))
    (bounds : AgaveTxBounds c (resolveMetas dexKey mktKey) [] resolveIx) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (resolveMetas dexKey mktKey) [] resolveIx pid) = .ok () t ∧
      let post := commitTx c (resolveMetas dexKey mktKey) [] t
      ∃ d' m', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ d'.owner = pid ∧ m'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        Dex.readBytes d'.data =
          { Dex.readBytes d.data with
            totalResidual := (Dex.readBytes d.data).totalResidual - (Market.readBytes m.data).realizedPool
            totalInsurance := (Dex.readBytes d.data).totalInsurance + (Market.readBytes m.data).realizedPool } ∧
        Market.readBytes m'.data =
          { Market.readBytes m.data with
            status := STATUS_RESOLVED, resolvedNum := 0, resolvedDen := 0, realizedPool := 0
            insurance := (Market.readBytes m.data).insurance + (Market.readBytes m.data).realizedPool
            insFronted := 0 } := by
  let b : TxSlotBundle c (resolveMetas dexKey mktKey) [] resolveIx pid 2 :=
    AgaveConstructiveStep.ofBounds bounds (by simp [resolveMetas, distinct])
  have wk (i : Fin 2) : metaIsWritable (resolveMetas dexKey mktKey) (b.key i) = true :=
    ChainLiveness.metaIsWritable_of_getElem (resolveMetas dexKey mktKey) i.isLt
      (match i with | ⟨0, _⟩ | ⟨1, _⟩ => rfl)
  obtain ⟨ownD, dspan, dsLe⟩ := slot_prep_z b 0 rfl hd do' ds (by decide) dm
  obtain ⟨ownM, mspan, msLe⟩ := slot_prep_z b 1 rfl hm mo ms (by decide) mm
  have preD : Dex.readBytes d.data = Dex.read b.sPre (b.dataPtr 0) :=
    read_pre_z (svm_codec Dex) b (i := 0) rfl hd dsLe
  have preM : Market.readBytes m.data = Market.read b.sPre (b.dataPtr 1) :=
    read_pre_z (svm_codec Market) b (i := 1) rfl hm msLe
  let D := Dex.readBytes d.data
  let M := Market.readBytes m.data
  have hNum : (if M.realizedPool < M.totalPosPnl then M.realizedPool else M.totalPosPnl) = 0 := by
    rw [pnl0]
    simp
  let s1 := b.sPre.writeU64 (b.dataPtr 1 + Market.resolvedNumOff) 0
  let s2 := s1.writeU64 (b.dataPtr 1 + Market.resolvedDenOff) 0
  let s3 := s2.writeU8 (b.dataPtr 1 + Market.statusOff) STATUS_RESOLVED
  let s4 := s3.writeU64 (b.dataPtr 1 + Market.insFrontedOff) 0
  obtain ⟨rd1, w1⟩ := Market.read_after_set_resolvedNum (b.dataPtr 1) 0 b.sPre s1 mspan rfl
  obtain ⟨rd2, w2⟩ := Market.read_after_set_resolvedDen (b.dataPtr 1) 0 s1 s2 mspan rfl
  obtain ⟨rd3, w3⟩ := Market.read_after_set_status (b.dataPtr 1) STATUS_RESOLVED s2 s3 mspan rfl
  obtain ⟨rd4, w4⟩ := Market.read_after_set_insFronted (b.dataPtr 1) 0 s3 s4 mspan rfl
  have rM4 : Market.read s4 (b.dataPtr 1) =
      { M with status := STATUS_RESOLVED, resolvedNum := 0, resolvedDen := 0, insFronted := 0 } := by
    rw [rd4, rd3, rd2, rd1, ← preM]
  have disjDM : ∀ x, inSpan (b.dataPtr 0) Dex.size x → inSpan (b.dataPtr 1) Market.size x → False := by
    have hAv := Avoids.clean_slot (b := b) (i := (0 : Fin 2)) (dirty := [(1 : Fin 2)])
      (slot_data_span (i := (0 : Fin 2)) rfl (Nat.le_trans dsLe (Nat.le_add_right ..))) rfl (by decide)
    intro x h0 h1
    exact hAv x h0 (in_dirtyData_base (b := b) (dirty := [(1 : Fin 2)]) (i := (1 : Fin 2)) (by simp) rfl
      (Nat.le_trans msLe (Nat.le_add_right ..)) h1)
  have mf4M : MemStackOr b.sPre s4 (inSpan (b.dataPtr 1) Market.size) :=
    ((struct_frame_span mspan (by decide) w1 fun _ h => h).trans_same
      (struct_frame_span mspan (by decide) w2 fun _ h => h)).trans_same
      ((struct_frame_span mspan (by decide) w3 fun _ h => h).trans_same
        (struct_frame_span mspan (by decide) w4 fun _ h => h))
  have rD4 : Dex.read s4 (b.dataPtr 0) = D :=
    (Dex.read_eq_of_memStackOr dspan mf4M (fun _ hx hy => disjDM _ hx hy)).trans preD.symm
  have hSweep : ∃ s5, Core.Kernels.sweepResolvedDust (b.dataPtr 0) (b.dataPtr 1) s4 = .ok () s5 ∧
      Dex.read s5 (b.dataPtr 0) =
        { D with
          totalResidual := D.totalResidual - M.realizedPool
          totalInsurance := D.totalInsurance + M.realizedPool } ∧
      Market.read s5 (b.dataPtr 1) =
        { M with
          status := STATUS_RESOLVED, resolvedNum := 0, resolvedDen := 0, realizedPool := 0
          insurance := M.insurance + M.realizedPool, insFronted := 0 } ∧
      MemStackOr s4 s5 (fun x => inSpan (b.dataPtr 0) Dex.size x ∨ inSpan (b.dataPtr 1) Market.size x) := by
    rcases hok with ⟨hIA, hBA, hRes, hIns, hTI⟩ | ⟨hPool, hIns, hBuf⟩
    · exact sweep_zero_pnl_auth dspan mspan disjDM rD4 rM4 pnl0 rfl hIA hBA hRes hIns hTI
    · obtain ⟨s5, hs5, hd5, hm5, mf5⟩ := sweep_zero_pnl_empty (d := b.dataPtr 0) (m := b.dataPtr 1)
        dspan mspan disjDM rD4 rM4 pnl0 rfl hPool hIns hBuf
      refine ⟨s5, hs5, ?_, ?_, mf5.weaken fun _ hx => Or.inr hx⟩
      · rw [hd5, hPool]
        simp
      · rw [hm5, hPool]
        cases M
        simp
  obtain ⟨s5, hs5, rD5, rM5, mf5⟩ := hSweep
  have dirtyF : MemStackOr b.sPre s5 (dirtyData b [(0 : Fin 2), (1 : Fin 2)]) :=
    ((mf4M.weaken fun _ hx => Or.inr hx).trans_same mf5).weaken fun _ hx => by
      rcases hx with hx | hx
      · exact in_dirtyData_base (b := b) (dirty := [(0 : Fin 2), (1 : Fin 2)]) (i := (0 : Fin 2)) (by simp) rfl
          (Nat.le_trans dsLe (Nat.le_add_right ..)) hx
      · exact in_dirtyData_base (b := b) (dirty := [(0 : Fin 2), (1 : Fin 2)]) (i := (1 : Fin 2)) (by simp) rfl
          (Nat.le_trans msLe (Nat.le_add_right ..)) hx
  have hRun : Core.SimpleOps.handleResolveMarket ACC_MEM_LO b.sPre = .ok () s5 := by
    unfold Core.SimpleOps.handleResolveMarket
    refine bind_step (bind_step (fwd_unpack2 b _ (by decide) (fun _ _ => rfl)).run <|
      bind_step (writable b (i := 0) rfl (wk 0)) (bind_step (writable b (i := 1) rfl (wk 1)) rfl)) <|
      bind_step ownD <| bind_step ownM <| bind_step ((Market.require_dex_ok_iff ..).mpr
        ⟨(congrArg Market.dex preM).symm.trans (linked.trans (b.lift_read_keyPtr (i := 0) rfl).symm), rfl⟩) <|
      bind_step (fieldRun Market.status preM.symm) <| bind_step (guard (beq_iff_eq.mpr wind)) <|
      bind_step (fieldRun Market.oiLong preM.symm) <| bind_step (fieldRun Market.oiShort preM.symm) <|
      bind_step (fieldRun Market.rawBasisLong preM.symm) <|
      bind_step (fieldRun Market.rawBasisShort preM.symm) <|
      bind_step (fieldRun Market.activeLegs preM.symm) <|
      bind_step (guard (by simp [ol, os, rl, rs, flat])) <|
      bind_step (fieldRun Market.realizedPool preM.symm) <|
      bind_step (fieldRun Market.totalPosPnl preM.symm) ?_
    rw [hNum, pnl0]
    exact bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl hs5)))
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ :=
    Dex.readBytes_commitTx b rfl dirtyF (rfl : b.nonDup 0 = true) hd (Nat.le_of_eq ds.symm) (wk 0)
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ :=
    Market.readBytes_commitTx b rfl dirtyF (rfl : b.nonDup 1 = true) hm (Nat.le_of_eq ms.symm) (wk 1)
  exact ⟨s5, (route_serialized bounds (by decide)).trans hRun, d', m', hd', hm', dOwn.trans do', mOwn.trans mo,
    slot_acct b (i := 0) hd ▸ dSz, slot_acct b (i := 1) hm ▸ mSz, dRead.trans rD5, mRead.trans rM5⟩

/-- Chain step for zero-PnL `ResolveMarket`, producing `Env` and `Done (resolvedM M) D 0`
    with zero `ClaimResolved` transactions required. -/
theorem resolve_step_zero_pnl (E : Pr) {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct}
    (en : WdEnv E.pid dexKey mktKey c d m) (ne : dexKey ≠ mktKey)
    (ol : (Market.readBytes m.data).oiLong = 0) (os : (Market.readBytes m.data).oiShort = 0)
    (rl : (Market.readBytes m.data).rawBasisLong = 0) (rs : (Market.readBytes m.data).rawBasisShort = 0)
    (flat : (Market.readBytes m.data).activeLegs = 0) (pnl0 : (Market.readBytes m.data).totalPosPnl = 0)
    (hok : ZeroPnlResolveOk (Dex.readBytes d.data) (Market.readBytes m.data)) :
    ∃ c' d' m', StpOp E IxOp.resolveMarket c c' ∧
      Env E.pid dexKey mktKey (Market.readBytes m'.data) c' d' m' ∧
      Done (resolvedM (Market.readBytes m.data)) (Dex.readBytes d.data) 0
        (Market.readBytes m'.data) (Dex.readBytes d'.data) ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → c'.accts k = c.accts k := by
  have bd : AgaveTxBounds c (resolveMetas dexKey mktKey) [] resolveIx :=
    bounds_of_cdb _ _ _ en.cdb (by simp [resolveMetas]) (by decide)
  obtain ⟨t, ok, d', m', hd', hm', od', om', sd', sm', rd', rm'⟩ :=
    op16_resolveMarket_zero_pnl_constructive c E.pid dexKey mktKey d m ne en.hd en.hm en.od en.om
      en.sd en.sm en.dmagic en.mmagic en.mdex en.winddown ol os rl rs flat pnl0 hok bd
  have fr : ∀ k, k ≠ dexKey → k ≠ mktKey →
      (commitTx c (resolveMetas dexKey mktKey) [] t).accts k = c.accts k := fun k h1 h2 =>
    commitTx_not_writable_eq _ _ _ _ (by
      simp [resolveMetas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)])
  have hRes : (Market.readBytes m.data).realizedPool.toNat ≤ (Dex.readBytes d.data).totalResidual.toNat := by
    rcases hok with ⟨_, _, hr, _, _⟩ | ⟨hp, _, _⟩
    · exact hr
    · rw [hp]
      exact Nat.zero_le _
  have hrm0 : resolvedM (Market.readBytes m.data) =
      { Market.readBytes m.data with
        status := STATUS_RESOLVED, totalPosPnl := 0, resolvedNum := 0, resolvedDen := 0, insFronted := 0 } := by
    unfold resolvedM
    rw [pnl0]
    have hmin : min (Market.readBytes m.data).realizedPool 0 = 0 := by
      simp [UInt64.min_def]
    rw [hmin]
  refine ⟨commitTx c (resolveMetas dexKey mktKey) [] t, d', m',
    ⟨agaveStep_of_dispatch_ok bd ok (by simp), _, _, t, bd, by decide, by decide, ok, rfl⟩,
    ⟨cdb_update3 en.cdb en.hd en.hm en.hm hd' hm' hm' sd' sm' sm' (fun k h1 h2 _ => fr k h1 h2),
      hd', hm', od', om', sd'.trans en.sd, sm'.trans en.sm, rd' ▸ en.dmagic,
      rm' ▸ en.mmagic, same_refl _⟩, ?_, fr⟩
  refine ⟨(Market.readBytes m.data).realizedPool, ?_, ?_,
    (Dex.readBytes d.data).totalResidual - (Market.readBytes m.data).realizedPool,
    (Dex.readBytes d.data).totalCapital, rd', ?_, by simp⟩
  · rw [hrm0]
    simp
  · rw [rm', hrm0]
    generalize Market.readBytes m.data = M at pnl0 ⊢
    cases M
    dsimp only at pnl0 ⊢
    subst pnl0
    rfl
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hRes)]
    omega

#print axioms op16_resolveMarket_zero_pnl_constructive
#print axioms resolve_step_zero_pnl

end Percolator.Verify.TypedWindDownZeroPnlResolve

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownZeroPnlResolve."
