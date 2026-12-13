import Percolator.Verify.TypedSameSlotPoolTrace

/-!
System-program CPI frames for `InsuranceModule.systemAllocateInsPoolSigned`
and `InsuranceModule.systemAssignInsPoolSigned` used by Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolInsSys

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.InsuranceModule

theorem seed_frame {s t : SvmState} {buf mk cd dl : Ptr} {bump : UInt8} {tag : UInt64}
    (valid : buf.toNat + 176 ≤ 2 ^ 64)
    (run : InsuranceModule.writeInsPoolPdaSeedsD buf mk cd dl bump tag s = .ok () t) :
    memEqOutside t.mem s.mem (inSpanNat buf 176) ∧ MathSpecs.StackStep s t 0 ∧
      t.cpiHandler = s.cpiHandler := by
  unfold InsuranceModule.writeInsPoolPdaSeedsD InsuranceModule.writeInsPoolPdaSeeds
    InsuranceModule.writeInsPoolPdaSeeds5 at run
  svm_symexec +split run
  all_goals
    refine ⟨by svm_pres_close, hstack, ?_⟩
    first
    | solve
      | subst hs₁₄ hs₁₃ hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
        rfl
    | subst hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
      rfl

theorem alloc_frame {progId : Pubkey} {system pool : AccountView}
    {mk cd : Ptr} {delay : UInt64} {bump : UInt8} {tag : UInt64} {s t : SvmState}
    (policy : CpiPolicyAgave progId s.cpiHandler)
    (room : MathSpecs.StackRoom s 312) (poolMem : SpanValid pool 256) (sysMem : SpanValid system 88)
    (sysId : accKey s system = systemProgId)
    (run : InsuranceModule.systemAllocateInsPoolSigned system pool InsPoolOff.size mk cd delay
      bump tag s = .ok () t) :
    MemStackOr s t (fun x => inSpan (pool + ABI.accDataLenOffset) 8 x ∨
      inSpan pool.dataPtr InsPoolOff.size x) ∧ t.stackSp = s.stackSp - 312 ∧
      t.cpiHandler = s.cpiHandler := by
  have stackHi := room.2
  have stackMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have poolLo := poolMem.1
  have poolHi : pool.toNat + 256 < 2 ^ 64 := poolMem.2
  have sysLo := sysMem.1
  have sysHi : system.toNat + 88 < 2 ^ 64 := sysMem.2
  unfold InsuranceModule.systemAllocateInsPoolSigned at run
  svm_symexec run 4
  obtain ⟨⟨⟩, s5, h5, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s6, h6, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s7, h7, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s8, h8, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨sp5, hc5, _, _, _, _, _, fr5⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h5
  obtain ⟨sp6, hc6, _, _, _, _, _, _, _, _, _, fr6⟩ :=
    writeAccountInfo_ok_spec _ _ _ _ (by svm_frame_arith) h6
  obtain ⟨sp7, hc7, _, _, pk7, _, _, dp7, dl7, fr7⟩ :=
    writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by svm_frame_arith) h7
  have fr5' : memEqOutside s5.mem s₄.mem (inSpanNat (buf + 40) 10) := fr5
  have fr6' : memEqOutside s6.mem s5.mem (inSpanNat (buf + 56) 51) := fr6
  have fr7' : memEqOutside s7.mem s6.mem (inSpanNat buf 40) := fr7
  have sp7Eq : s7.stackSp = buf := by
    rw [sp7, sp6, sp5, hs₄, hs₃, hs₂, hs₁]
    rfl
  have bufHi : buf.toNat + 312 ≤ STACK_MEM_HI.toNat := by omega
  obtain ⟨sf8, st8, hc8⟩ := seed_frame (by svm_frame_arith) h8
  have fr8 : memEqOutside s8.mem s7.mem (inSpanNat (buf + 128) 176) := sf8
  have prep : MemStackOr s s8 (fun _ => False) := by svm_pres_close
  have orig := CpiInvokeAuto.expectedCpiInfo_congr_window (p := buf + 56)
    (.of_inAccMem (n := 256) ⟨poolLo, poolHi⟩)
    (fun x hx => (by svm_frame_close : memEqOutside s5.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat))
      x (Nat.not_lt.mpr hx))
  have infos := CpiInvokeAuto.infoCons (u := s8) h6 (by svm_frame_arith) (by svm_frame_close)
    orig (n := 0) rfl
  obtain ⟨rc, u, invoke, guard⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rcZero, rfl⟩ := (require_ok_iff ..).mp guard
  have invoke0 := (beq_iff_eq.mp rcZero) ▸ invoke
  let inv := decodeCpiInvocation s8.mem buf (buf + 56) 1 (buf + 128 + 80) 1
    s8.callerProgramId s8.txDataAllocated s8.callerSlotPrivileges
  have prog : inv.progKeyPtr = system.keyPtr :=
    (show s8.readU64 buf = s7.readU64 buf by svm_frame_close).trans pk7
  have dataPtr : inv.dataPtr = buf + 112 :=
    (show s8.readU64 (buf + 24) = s7.readU64 (buf + 24) by svm_frame_close).trans dp7
  have dataLen : inv.dataLen = 12 :=
    (show s8.readU64 (buf + 32) = s7.readU64 (buf + 32) by svm_frame_close).trans dl7
  have systemKey : readPubkey s8 system.keyPtr = systemProgId :=
    (prep.readPubkey_outside sysMem (by decide) (fun _ _ h => h)).trans sysId
  have systemInv : isSystemProgInv s8.mem inv :=
    (isSystemProgInv_iff_readPubkey s8 inv).mpr (prog ▸ systemKey)
  have handler : s8.cpiHandler = s.cpiHandler := by
    rw [hc8, hc7, hc6, hc5, hs₄, hs₃, hs₂, hs₁]
    rfl
  obtain ⟨_, _, _, proposed, callback, _, _, _, _, writeback, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ invoke0
  have canonical : defaultCpiHandler s8.mem inv = (0, proposed) := by
    rw [handler] at callback
    exact (policy.1 _ _ (Or.inr systemInv)).symm.trans callback
  simp only [u64_add_0] at hs₃
  have op : memReadU32 s8.mem inv.dataPtr = 8 := by
    rw [dataPtr, memReadU32_eq_readU32]
    svm_frame_close
  have space : memReadU64 s8.mem (inv.dataPtr + 4) = InsPoolOff.size := by
    rw [dataPtr, memReadU64_eq_readU64]
    svm_frame_close
  obtain ⟨_, _, _, _, _, _, _, proposalFrame⟩ := defaultCpiHandler_systemAllocate_frame_ok
    s8.mem proposed inv _ [] systemInv
    (by
      rw [dataLen]
      decide)
    op infos
    (by
      change (buf + 56 + 16).toNat + 8 ≤ 2 ^ 64
      svm_frame_arith)
    (by
      change (pool + 72 + 8).toNat + 8 ≤ 2 ^ 64
      svm_frame_arith)
    (by
      rw [space]
      have pd := dataPtr_toNat_of_lt (a := pool) (by omega)
      change (AccountView.dataPtr pool).toNat + 168 ≤ 2 ^ 64
      rw [pd]
      omega)
    canonical
  simp only [space, expectedCpiInfo, u64_add_assoc, UInt64.reduceAdd] at proposalFrame
  have cpiFrame : MemStackOr s8 t (fun x => inSpan (pool + ABI.accDataLenOffset) 8 x ∨
      inSpan pool.dataPtr InsPoolOff.size x) := by
    intro x hx
    rw [writeback x]
    split
    · apply proposalFrame x
      rintro (scratch | length | data)
      · have low : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt (fun h => hx (Or.inl h))
        unfold inSpan at scratch
        have ptr : (buf + 72).toNat = buf.toNat + 72 := by svm_frame_arith
        rw [ptr] at scratch
        change _ ∧ x.toNat < buf.toNat + 72 + 8 at scratch
        omega
      · exact hx (Or.inr (Or.inl length))
      · exact hx (Or.inr (Or.inr data))
    · rfl
  have metadata := sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ _ _ _ invoke0
  have sp8 : s8.stackSp = s7.stackSp :=
    UInt64.toNat_inj.mp (Nat.le_antisymm st8.2 (by simpa only [Nat.sub_zero] using st8.1))
  refine ⟨MemStackOr.stack_then prep cpiFrame, ?_, metadata.2.2.2.2.2.2.2.2.trans handler⟩
  rw [metadata.1, sp8, sp7Eq, hbuf]

theorem assign_frame {progId : Pubkey} {system pool : AccountView}
    {mk cd newOwner : Ptr} {delay : UInt64} {bump : UInt8} {tag : UInt64} {s t : SvmState}
    (policy : CpiPolicyAgave progId s.cpiHandler)
    (room : MathSpecs.StackRoom s 336) (poolMem : SpanValid pool 88) (sysMem : SpanValid system 88)
    (sysId : accKey s system = systemProgId)
    (run : InsuranceModule.systemAssignInsPoolSigned system pool newOwner mk cd delay
      bump tag s = .ok () t) :
    MemStackOr s t (inSpan pool.ownerPtr 32) ∧ t.stackSp = s.stackSp - 336 ∧
      t.cpiHandler = s.cpiHandler := by
  have stackHi := room.2
  have stackMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have poolLo := poolMem.1
  have poolHi : pool.toNat + 88 < 2 ^ 64 := poolMem.2
  have sysLo := sysMem.1
  have sysHi : system.toNat + 88 < 2 ^ 64 := sysMem.2
  unfold InsuranceModule.systemAssignInsPoolSigned at run
  svm_symexec run 4
  have sp4 := PeelFrameAuto.pubkeyCopy_stackSp hcopy
  have hc4 : s₄.cpiHandler = s₃.cpiHandler := by
    cases hcopy
    rfl
  obtain ⟨⟨⟩, s5, h5, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s6, h6, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s7, h7, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s8, h8, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨sp5, hc5, _, _, _, _, _, fr5⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h5
  obtain ⟨sp6, hc6, _, _, _, _, _, _, _, _, _, fr6⟩ :=
    writeAccountInfo_ok_spec _ _ _ _ (by svm_frame_arith) h6
  obtain ⟨sp7, hc7, _, _, pk7, _, _, dp7, dl7, fr7⟩ :=
    writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by svm_frame_arith) h7
  have fr5' : memEqOutside s5.mem s₄.mem (inSpanNat (buf + 40) 10) := fr5
  have fr6' : memEqOutside s6.mem s5.mem (inSpanNat (buf + 56) 51) := fr6
  have fr7' : memEqOutside s7.mem s6.mem (inSpanNat buf 40) := fr7
  have sp7Eq : s7.stackSp = buf := by
    rw [sp7, sp6, sp5, sp4, hs₃, hs₂, hs₁]
    rfl
  have bufHi : buf.toNat + 336 ≤ STACK_MEM_HI.toNat := by omega
  obtain ⟨sf8, st8, hc8⟩ := seed_frame (by svm_frame_arith) h8
  have fr8 : memEqOutside s8.mem s7.mem (inSpanNat (buf + 152) 176) := sf8
  have prep : MemStackOr s s8 (fun _ => False) := by svm_pres_close
  have orig := CpiInvokeAuto.expectedCpiInfo_congr_window (p := buf + 56)
    (.of_inAccMem (n := 88) ⟨poolLo, poolHi⟩)
    (fun x hx => (by svm_frame_close : memEqOutside s5.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat))
      x (Nat.not_lt.mpr hx))
  have infos := CpiInvokeAuto.infoCons (u := s8) h6 (by svm_frame_arith) (by svm_frame_close)
    orig (n := 0) rfl
  obtain ⟨rc, u, invoke, guard⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rcZero, rfl⟩ := (require_ok_iff ..).mp guard
  have invoke0 := (beq_iff_eq.mp rcZero) ▸ invoke
  let inv := decodeCpiInvocation s8.mem buf (buf + 56) 1 (buf + 152 + 80) 1
    s8.callerProgramId s8.txDataAllocated s8.callerSlotPrivileges
  have prog : inv.progKeyPtr = system.keyPtr :=
    (show s8.readU64 buf = s7.readU64 buf by svm_frame_close).trans pk7
  have dataPtr : inv.dataPtr = buf + 112 :=
    (show s8.readU64 (buf + 24) = s7.readU64 (buf + 24) by svm_frame_close).trans dp7
  have dataLen : inv.dataLen = 36 :=
    (show s8.readU64 (buf + 32) = s7.readU64 (buf + 32) by svm_frame_close).trans dl7
  have systemKey : readPubkey s8 system.keyPtr = systemProgId :=
    (prep.readPubkey_outside sysMem (by decide) (fun _ _ h => h)).trans sysId
  have systemInv : isSystemProgInv s8.mem inv :=
    (isSystemProgInv_iff_readPubkey s8 inv).mpr (prog ▸ systemKey)
  have handler : s8.cpiHandler = s.cpiHandler := by
    rw [hc8, hc7, hc6, hc5, hc4, hs₃, hs₂, hs₁]
    rfl
  obtain ⟨_, _, _, proposed, callback, _, _, _, _, writeback, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ invoke0
  have canonical : defaultCpiHandler s8.mem inv = (0, proposed) := by
    rw [handler] at callback
    exact (policy.1 _ _ (Or.inr systemInv)).symm.trans callback
  simp only [u64_add_0] at hs₃
  have op : memReadU32 s8.mem inv.dataPtr = 1 := by
    rw [dataPtr, memReadU32_eq_readU32]
    svm_frame_close
  have assigned := defaultCpiHandler_systemAssign_exact_ok s8.mem proposed inv _ [] systemInv
    (by
      rw [dataLen]
      decide)
    op infos canonical
  have proposalFrame : memEqOutside proposed s8.mem (inSpanNat pool.ownerPtr 32) := by
    rcases assigned with same | changed
    · rw [same.2]
      exact fun _ _ => rfl
    · exact changed.2.2.2.2
        (poolMem.field_noWrap (by decide : (40 : UInt64).toNat + (32 : UInt64).toNat ≤ 88)).2.1
  have cpiFrame : MemStackOr s8 t (inSpan pool.ownerPtr 32) := by
    intro x hx
    rw [writeback x]
    split
    · exact proposalFrame x (fun hit => hx (Or.inr hit))
    · rfl
  have metadata := sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ _ _ _ invoke0
  have sp8 : s8.stackSp = s7.stackSp :=
    UInt64.toNat_inj.mp (Nat.le_antisymm st8.2 (by simpa only [Nat.sub_zero] using st8.1))
  refine ⟨MemStackOr.stack_then prep cpiFrame, ?_, metadata.2.2.2.2.2.2.2.2.trans handler⟩
  rw [metadata.1, sp8, sp7Eq, hbuf]

end Percolator.Verify.TypedSameSlotPoolInsSys

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolInsSys."

#print axioms Percolator.Verify.TypedSameSlotPoolInsSys.alloc_frame
#print axioms Percolator.Verify.TypedSameSlotPoolInsSys.assign_frame
