import Percolator.Verify.TypedAuthenticModuleCpiCalls

/-!
`CpiCallsWithin WellFormedCorePoolCpi` derivation for `InsuranceModule.cpiWithdrawInsurance`
on any 10 non-dup `ValidSerializedInput` slots.
-/
namespace Percolator.Verify.TypedAuthenticModuleCpiWithdraw

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.TypedAuthenticCorePoolCpi Percolator.Verify.TypedAuthenticModuleCpiStage
open Percolator.Verify.TypedAuthenticModuleCpiCalls Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedGovernanceSpecs
open WireAuto.CpiBufAuto (inAccMem)

private def cpiWithdrawStage (percProg : AccountView) (accs7Ptr : Ptr) (amount : UInt64)
    (mk cd dl : Ptr) (bump : UInt8) (op : UInt8) (tag : UInt64) : SolanaM (Ptr × Ptr × Ptr) := do
  let dex ← loadU64 accs7Ptr 0
  let mkt ← loadU64 accs7Ptr 8
  let pool ← loadU64 accs7Ptr 16
  let destTok ← loadU64 accs7Ptr 24
  let mint ← loadU64 accs7Ptr 32
  let vaultPda ← loadU64 accs7Ptr 40
  let tokProg ← loadU64 accs7Ptr 48
  let buf ← stackAlloc 736
  let metas := buf + 40
  let infos := buf + 152
  let data := buf + 544
  let sbuf := buf + 560
  storeU8 data 0 op
  storeU64 data 1 amount
  CPI.writeMeta metas dex 1 0
  CPI.writeMeta (metas + 16) mkt 1 0
  CPI.writeMeta (metas + 32) pool 0 1
  CPI.writeMeta (metas + 48) destTok 1 0
  CPI.writeMeta (metas + 64) mint 0 0
  CPI.writeMeta (metas + 80) vaultPda 1 0
  CPI.writeMeta (metas + 96) tokProg 0 0
  CPI.writeAccountInfo infos dex
  CPI.writeAccountInfo (infos + 56) mkt
  CPI.writeAccountInfo (infos + 112) pool
  CPI.writeAccountInfo (infos + 168) destTok
  CPI.writeAccountInfo (infos + 224) mint
  CPI.writeAccountInfo (infos + 280) vaultPda
  CPI.writeAccountInfo (infos + 336) tokProg
  CPI.writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  writeInsPoolPdaSeedsD sbuf mk cd dl bump tag
  pure (buf, infos, sbuf + 80)

private theorem cpiWithdrawInsurance_eq_stage (percProg : AccountView) (accs7Ptr : Ptr)
    (amount : UInt64) (mk cd dl : Ptr) (bump : UInt8) (op : UInt8) (tag : UInt64) :
    cpiWithdrawInsurance percProg accs7Ptr amount mk cd dl bump op tag =
      (cpiWithdrawStage percProg accs7Ptr amount mk cd dl bump op tag >>= fun p =>
        sysInvokeSignedC p.1 p.2.1 7 p.2.2 1 >>= fun rc => SolanaM.require (rc == 0) rc) := by
  simp only [cpiWithdrawInsurance, cpiWithdrawStage, bind_assoc, pure_bind]

private theorem writeU8_outside (st : SvmState) (p : UInt64) (v : UInt8) (x : Ptr) (hNe : x ≠ p) :
    (st.writeU8 p v).mem x = st.mem x := by
  unfold SvmState.writeU8
  simp only [ite_eq_right_iff]
  intro hEq
  exact absurd (eq_of_beq hEq) hNe

private theorem writeInsPoolPdaSeedsD_frame {s u : SvmState} {sbuf mk cd dl : Ptr} {bump : UInt8}
    {tag : UInt64} (hHi : sbuf.toNat + 176 ≤ STACK_MEM_HI.toNat)
    (hRun : writeInsPoolPdaSeedsD sbuf mk cd dl bump tag s = .ok () u) :
    u.stackSp = s.stackSp ∧ u.cpiHandler = s.cpiHandler ∧ u.callerProgramId = s.callerProgramId ∧
    u.txDataAllocated = s.txDataAllocated ∧ u.slot = s.slot ∧ u.cpiTrace = s.cpiTrace ∧
    u.callerSlotPrivileges = s.callerSlotPrivileges ∧
    (∀ x : Ptr, ¬ inSpanNat sbuf 176 x → u.mem x = s.mem x) := by
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hW64 (st : SvmState) (p v : UInt64) (x : Ptr) (hx : ¬ inSpanNat sbuf 176 x)
      (hIn : sbuf.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ sbuf.toNat + 176) :
      (st.writeU64 p v).mem x = st.mem x := by
    unfold inSpanNat at hx
    refine mem_writeU64_outside_span st p x v (by omega) ?_
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan
    omega
  have hA (c d : UInt64) (hcd : c.toNat + d.toNat + 8 ≤ 176) :
      sbuf.toNat ≤ (sbuf + c + d).toNat ∧ (sbuf + c + d).toNat + 8 ≤ sbuf.toNat + 176 := by
    have hc : (sbuf + c).toNat = sbuf.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    have hcd' : (sbuf + c + d).toNat = (sbuf + c).toNat + d.toNat := u64_add_toNat_noWrap (by omega)
    omega
  have hA0 (c : UInt64) (hc : c.toNat + 8 ≤ 176) :
      sbuf.toNat ≤ (sbuf + c).toNat ∧ (sbuf + c).toNat + 8 ≤ sbuf.toNat + 176 := by
    have := u64_add_toNat_noWrap (a := sbuf) (b := c) (by omega)
    omega
  have hNe8 (x : Ptr) (hx : ¬ inSpanNat sbuf 176 x) : x ≠ sbuf + 8 := by
    have := hA0 8 (by decide)
    unfold inSpanNat at hx
    intro hEq
    subst hEq
    omega
  unfold writeInsPoolPdaSeedsD at hRun
  have hLd : (loadU64 dl 0 >>= fun delayVal =>
      if (delayVal == 0) = true then writeInsPoolPdaSeeds sbuf mk cd bump tag >>= fun _ => pure ()
      else writeInsPoolPdaSeeds5 sbuf mk cd dl bump tag) s =
      (if (s.readU64 (dl + 0) == 0) = true then writeInsPoolPdaSeeds sbuf mk cd bump tag >>= fun _ => pure ()
      else writeInsPoolPdaSeeds5 sbuf mk cd dl bump tag) s := rfl
  rw [hLd] at hRun
  split at hRun
  · unfold writeInsPoolPdaSeeds at hRun
    simp only [storeU64, storeU8, rawStoreU64, rawStoreU8, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hRun
    cases hRun
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x hx => ?_⟩
    rw [hW64 _ _ _ x hx (hA 80 8 (by decide)), hW64 _ _ _ x hx (hA 80 0 (by decide)),
      hW64 _ _ _ x hx (hA 16 56 (by decide)), hW64 _ _ _ x hx (hA 16 48 (by decide)),
      hW64 _ _ _ x hx (hA 16 40 (by decide)), hW64 _ _ _ x hx (hA 16 32 (by decide)),
      hW64 _ _ _ x hx (hA 16 24 (by decide)), hW64 _ _ _ x hx (hA 16 16 (by decide)),
      hW64 _ _ _ x hx (hA 16 8 (by decide)), hW64 _ _ _ x hx (hA 16 0 (by decide)),
      writeU8_outside _ _ _ x (hNe8 x hx), hW64 _ _ _ x hx (hA0 0 (by decide))]
  · unfold writeInsPoolPdaSeeds5 at hRun
    simp only [storeU64, storeU8, rawStoreU64, rawStoreU8, Bind.bind, SolanaM.bind] at hRun
    cases hRun
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x hx => ?_⟩
    rw [hW64 _ _ _ x hx (hA 80 8 (by decide)), hW64 _ _ _ x hx (hA 80 0 (by decide)),
      hW64 _ _ _ x hx (hA 96 72 (by decide)), hW64 _ _ _ x hx (hA 96 64 (by decide)),
      hW64 _ _ _ x hx (hA 96 56 (by decide)), hW64 _ _ _ x hx (hA 96 48 (by decide)),
      hW64 _ _ _ x hx (hA 96 40 (by decide)), hW64 _ _ _ x hx (hA 96 32 (by decide)),
      hW64 _ _ _ x hx (hA 96 24 (by decide)), hW64 _ _ _ x hx (hA 96 16 (by decide)),
      hW64 _ _ _ x hx (hA 96 8 (by decide)), hW64 _ _ _ x hx (hA 96 0 (by decide)),
      writeU8_outside _ _ _ x (hNe8 x hx), hW64 _ _ _ x hx (hA0 0 (by decide))]

/-- `cpiWithdrawInsurance` makes a single `WellFormedCorePoolCpi` CPI call. -/
theorem cpiCallsWithin_cpiWithdrawInsurance {s0 s t : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    (hKeyNe : (specs[3]'(by omega)).key ≠ (specs[4]'(by omega)).key)
    (hDl : ∀ k : Fin 10, s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) =
      (specs[k.val]'(by omega)).dataLen)
    (hK3 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = (specs[3]'(by omega)).key)
    (hK4 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) = (specs[4]'(by omega)).key)
    {prog : AccountView} {accs amount mk cd dl : UInt64} {bump op : UInt8} {tag : UInt64}
    (hRoom : StackRoom s 736) (hNz : (736 : UInt64) < s.stackSp)
    (hTbl : s.readU64 (accs + 0) = accPtr ACC_MEM_LO specs 3 ∧
      s.readU64 (accs + 8) = accPtr ACC_MEM_LO specs 4 ∧
      s.readU64 (accs + 16) = accPtr ACC_MEM_LO specs 0 ∧
      s.readU64 (accs + 24) = accPtr ACC_MEM_LO specs 5 ∧
      s.readU64 (accs + 32) = accPtr ACC_MEM_LO specs 6 ∧
      s.readU64 (accs + 40) = accPtr ACC_MEM_LO specs 7 ∧
      s.readU64 (accs + 48) = accPtr ACC_MEM_LO specs 8)
    (hRun : cpiWithdrawInsurance prog accs amount mk cd dl bump op tag s = .ok () t) :
    CpiCallsWithin WellFormedCorePoolCpi
      (cpiWithdrawInsurance prog accs amount mk cd dl bump op tag) s t := by
  rw [cpiWithdrawInsurance_eq_stage] at hRun ⊢
  obtain ⟨⟨buf0, infos0, sgn0⟩, u, hStg, hRest⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rc, mid, hInv, hReq⟩ := (bind_ok_iff ..).mp hRest
  have hFreeStg : CpiHandlerFree (cpiWithdrawStage prog accs amount mk cd dl bump op tag) := by
    unfold cpiWithdrawStage
    cpi_free
  refine cpiRunWithin_free_bind hFreeStg hStg (cpiHandler_eq_of_free hFreeStg hStg) ?_
  have hBuf := CpiScratchBudget.of_room hRoom hNz
  let buf := s.stackSp - 736
  let entries := [(accPtr ACC_MEM_LO specs 3, (1 : UInt8), (0 : UInt8)),
    (accPtr ACC_MEM_LO specs 4, 1, 0), (accPtr ACC_MEM_LO specs 0, 0, 1),
    (accPtr ACC_MEM_LO specs 5, 1, 0), (accPtr ACC_MEM_LO specs 6, 0, 0),
    (accPtr ACC_MEM_LO specs 7, 1, 0), (accPtr ACC_MEM_LO specs 8, 0, 0)]
  let views := [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 0,
    accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7, accPtr ACC_MEM_LO specs 8]
  let L := metasFirstLayout buf entries views (buf + 560 + 80) 1
  have hFitLen : 40 + 16 * entries.length + 56 * views.length ≤ (736 : UInt64).toNat := by
    simp only [entries, views, List.length_cons, List.length_nil]
    decide
  have h7le : entries.length ≤ 255 := by
    simp only [entries, List.length_cons, List.length_nil]
    decide
  have h7le' : views.length ≤ 255 := by
    simp only [views, List.length_cons, List.length_nil]
    decide
  have hFit : L.Fits buf s.stackSp := hBuf.fits_metasFirst hFitLen h7le h7le'
  have hMems : ∀ a ∈ L.views, inAccMem a 88 := by
    intro a ha
    simp only [L, views, metasFirstLayout, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact inAccMem_of_slot hv hLen hNd ⟨3, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨4, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨0, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨5, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨6, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨7, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨8, by decide⟩
  have hmLe : (40 : UInt64).toNat + 16 * L.entries.length ≤ (544 : UInt64).toNat := by
    simp only [L, entries, metasFirstLayout, List.length_cons, List.length_nil]
    decide
  have hiLe : (152 : UInt64).toNat + 56 * L.views.length ≤ (544 : UInt64).toNat := by
    simp only [L, views, metasFirstLayout, List.length_cons, List.length_nil]
    decide
  obtain ⟨s2, sM, sI, sX, hOp, hM, hI, hX, _, hScX, _, metasR, infosR, hdrR, _, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544)
      prog op amount hBuf hFit hMems rfl rfl rfl (by decide) hmLe hiLe (by decide)
  have hStg1 := hStg
  unfold cpiWithdrawStage at hStg1
  have hLd {β : Type} (p off : Ptr) (f : UInt64 → SolanaM β) (st : SvmState) :
      (loadU64 p off >>= f) st = f (st.readU64 (p + off)) st := rfl
  rw [hLd, hLd, hLd, hLd, hLd, hLd, hLd,
    hTbl.1, hTbl.2.1, hTbl.2.2.1, hTbl.2.2.2.1, hTbl.2.2.2.2.1, hTbl.2.2.2.2.2.1, hTbl.2.2.2.2.2.2] at hStg1
  have alloc : stackAlloc 736 s = .ok buf { s with stackSp := buf } := rfl
  obtain ⟨_, _, allocRun, hStg1⟩ := (bind_ok_iff ..).mp hStg1
  rw [alloc] at allocRun
  cases allocRun
  have hG : (do
      (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf prog.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) (buf + 544) 9
      writeInsPoolPdaSeedsD (buf + 560) mk cd dl bump tag
      pure (buf, buf + 152, buf + 560 + 80)) { s with stackSp := buf } = .ok (buf0, infos0, sgn0) u := by
    simpa only [L, entries, views, metasFirstLayout, writeMetasList, writeInfosList,
      bind_assoc, pure_bind, u64_add_assoc, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using hStg1
  obtain ⟨_, _, b1, hG⟩ := (bind_ok_iff ..).mp hG
  rw [hOp] at b1
  cases b1
  obtain ⟨_, _, b2, hG⟩ := (bind_ok_iff ..).mp hG
  rw [hM] at b2
  cases b2
  obtain ⟨_, _, b3, hG⟩ := (bind_ok_iff ..).mp hG
  rw [hI] at b3
  cases b3
  obtain ⟨_, _, b4, hG⟩ := (bind_ok_iff ..).mp hG
  rw [hX] at b4
  cases b4
  obtain ⟨_, uS, hSeeds, hPure⟩ := (bind_ok_iff ..).mp hG
  have hInj := SvmStep.ok.inj hPure
  obtain ⟨rfl, hInj2⟩ := Prod.mk.inj hInj.1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hInj2
  cases hInj.2
  have h736 : (736 : UInt64).toNat = 736 := rfl
  have h560 : (560 : UInt64).toNat = 560 := rfl
  have hBufEq : buf.toNat + 736 = s.stackSp.toNat := by
    rw [hBuf.bNat, h736, Nat.sub_add_cancel hRoom.1]
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hSbufEq : (buf + 560).toNat = buf.toNat + 560 := u64_add_toNat_noWrap (by
    have := hRoom.2
    omega)
  have hSbufHi : (buf + 560).toNat + 176 ≤ STACK_MEM_HI.toNat := by
    have := hRoom.2
    omega
  obtain ⟨hSp, hHd, hCp, hTx, hSl, hTr, hPr, hFr⟩ := writeInsPoolPdaSeedsD_frame hSbufHi hSeeds
  have hSc : CpiScratchFrame buf s.stackSp s u :=
    ⟨hSp.trans hScX.sp, hHd.trans hScX.handler, hCp.trans hScX.caller, hTx.trans hScX.txAlloc,
     hSl.trans hScX.slot, hTr.trans hScX.trace, hPr.trans hScX.privileges, fun x hx => by
      have hOut : ¬ inSpanNat (buf + 560) 176 x := by
        unfold inSpanNat
        omega
      exact (hFr x hOut).trans (hScX.outside x hx)⟩
  have hDisj (off w : Nat) (hOff : (buf + UInt64.ofNat off).toNat = buf.toNat + off) (hEnd : off + w ≤ 560)
      (x : Ptr) (hx : inSpanNat (buf + UInt64.ofNat off) w x) : ¬ inSpanNat (buf + 560) 176 x := by
    unfold inSpanNat at hx ⊢
    omega
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have h152n : (152 : UInt64).toNat = 152 := rfl
  have hBufHi736 : buf.toNat + 736 ≤ STACK_MEM_HI.toNat := hBufEq.symm ▸ hRoom.2
  have h40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have h152 : (buf + 152).toNat = buf.toNat + 152 := u64_add_toNat_noWrap (by omega)
  have hMEnd : 40 + 16 * L.entries.length ≤ 560 := by
    simp only [L, entries, metasFirstLayout, List.length_cons, List.length_nil]
    decide
  have hIEnd : 152 + 56 * L.views.length ≤ 560 := by
    simp only [L, views, metasFirstLayout, List.length_cons, List.length_nil]
    decide
  have hMetas := metasR.preserve (W := inSpanNat (buf + 560) 176) hFr fun x hx =>
    hDisj 40 (16 * L.entries.length) h40 hMEnd x hx
  have hInfos := infosR.preserve (W := inSpanNat (buf + 560) 176) hFr fun x hx =>
    hDisj 152 (56 * L.views.length) h152 hIEnd x hx
  have hHdr := hdrR.preserve (W := inSpanNat (buf + 560) 176) hFr fun x hx => by
    unfold inSpanNat at hx ⊢
    change buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 40 at hx
    omega
  have hWire : CpiInvokeSpec s u L.call prog ⟨buf + 544, 9⟩ L.entries L.views :=
    CpiInvokeSpec.of_slices hSc hMetas hInfos hHdr
  have hB3 := nonDup_slot_bounds hv (k := 3) (by omega) (hNd ⟨3, by decide⟩)
  have hB4 := nonDup_slot_bounds hv (k := 4) (by omega) (hNd ⟨4, by decide⟩)
  dsimp only at hB3 hB4
  have hKey8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hKp3 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 8 := by
    rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), hKey8]
  have hKp4 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)).toNat = (accPtr ACC_MEM_LO specs 4).toNat + 8 := by
    rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), hKey8]
  have hK3u : memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = (specs[3]'(by omega)).key := by
    rw [memReadPubkey_of_scratch hSc hRoom.2 (by omega) (by omega), hK3]
  have hK4u : memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) = (specs[4]'(by omega)).key := by
    rw [memReadPubkey_of_scratch hSc hRoom.2 (by omega) (by omega), hK4]
  have hBufHi : buf.toNat + 560 ≤ STACK_MEM_HI.toNat :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 560 ≤ 736) _) hBufHi736
  have hWf : WellFormedCorePoolCpi u.mem (L.call.inv u) :=
    wf_of_seven_slots hv hLen hNd hKeyNe hDl hK3u hK4u (j2 := ⟨0, by decide⟩) (by decide) hBufHi hWire
  have hInvEq : L.call.inv u = decodeCpiInvocation u.mem buf (buf + 152) 7 (buf + 560 + 80) 1
      u.callerProgramId u.txDataAllocated u.callerSlotPrivileges := rfl
  rw [hInvEq] at hWf
  have hCpiH : mid.cpiHandler = u.cpiHandler := sysInvokeSignedC_cpiHandler hInv
  refine .bind (.invoke hWf hInv hCpiH) (.free (by cpi_free) hReq (cpiHandler_eq_of_free (by cpi_free) hReq))

#print axioms cpiCallsWithin_cpiWithdrawInsurance

end Percolator.Verify.TypedAuthenticModuleCpiWithdraw

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleCpiWithdraw."