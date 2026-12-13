import Percolator.Verify.TypedVaultOpenDelayedClosure

/-!
Stable linked-Core read facts and production dispatcher success for the imported delayed open-leg fixture.
The marshaled image below is derived from the account bytes of that exact fixture.
-/

namespace Percolator.Verify.TypedVaultOpenDelayedFinal

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.DoStep
open Percolator Percolator.TypedAccounts Percolator.PercolatorVault
open Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.TypedVaultOpenDelayedDischarge
open Percolator.Verify.TypedVaultOpenDelayedWitnessRun
open Percolator.Verify.TypedVaultOpenDelayedClosure

private abbrev views : List AccountView :=
  [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg, mkts.head (by decide)]
private abbrev entries : List MetaEntry :=
  [(a.dex, 1, 0), (a.vaultPfl, 1, 0), (a.vaultAuthPda, 0, 1), (a.destTok, 1, 0),
    (a.mint, 0, 0), (a.dexVault, 1, 0), (a.tokProg, 0, 0), (mkts.head (by decide), 0, 0)]
private abbrev layout (P : SvmState) :=
  VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts
private abbrev Wire (P u : SvmState) := CpiInvokeSpec P u (layout P).call a.percProg
  ⟨P.stackSp - 1208 + 1120, 9⟩ (layout P).entries (layout P).views
private abbrev HighEq (s : SvmState) :=
  ∀ x : Ptr, 17179900656 ≤ x.toNat → s.mem x = s0.mem x

private theorem prefix_mem {P : SvmState} (frame : MemStackOr s0 P (Wall a)) : HighEq P := by
  intro x high
  apply frame x
  intro writes
  rcases writes with stack | ((receipt | owner) | shares) | pending
  · have hi : STACK_MEM_HI.toNat < 17179900656 := by decide +kernel
    omega
  · have upper : x.toNat < 17179879832 + 240 := receipt.2
    omega
  · have upper : x.toNat < 17179890320 + 88 := owner.2
    omega
  · have upper : x.toNat < 17179869432 + 8 := shares.2
    omega
  · have upper : x.toNat < 17179869576 + 8 := pending.2
    omega

private theorem u_mem_eq_s0 {P u : SvmState} (frame : MemStackOr s0 P (Wall a))
    (step : StackStep s0 P 592) (wire : Wire P u) : HighEq u := by
  intro x high
  rw [wire.above x (by
    have upper := step.2
    have bound : s0.stackSp.toNat < 17179900656 := by decide +kernel
    omega)]
  exact prefix_mem frame x high

private theorem high_word {s : SvmState} (h : HighEq s) (p : Ptr)
    (lo : 17179900656 ≤ p.toNat) (nw : p.toNat + 8 ≤ 2 ^ 64) :
    s.readU64 p = s0.readU64 p := by
  apply readU64_eq_of_memEqRange nw
  intro x hx
  exact h x (Nat.le_trans lo hx.1)

private theorem high_key {s : SvmState} (h : HighEq s) (p : Ptr)
    (lo : 17179900656 ≤ p.toNat) (nw : p.toNat + 32 ≤ 2 ^ 64) :
    readPubkey s p = readPubkey s0 p := by
  apply readPubkey_eq_of_memEqRange nw
  intro x hx
  exact h x (Nat.le_trans lo hx.1)

private theorem info_eq {P : SvmState} (h : HighEq P) (p : Ptr) (v : AccountView)
    (hv : v ∈ views) : expectedCpiInfo P p v = expectedCpiInfo s0 p v := by
  have bounds : ∀ v ∈ views,
      17179900656 ≤ v.toNat ∧ v.toNat + 88 < 2 ^ 64 := by
    simp only [views, mkts,
      List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  obtain ⟨lo, nw⟩ := bounds v hv
  have add (k : UInt64) (hk : k.toNat ≤ 80) : (v + k).toNat = v.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have r := high_word h (v + ABI.accDataLenOffset)
    (by rw [add _ (by decide)]
        exact Nat.le_trans lo (Nat.le_add_right _ _))
    (by rw [add _ (by decide)]
        exact Nat.le_of_lt nw)
  have s := h (v + ABI.accIsSignerOffset) (by
    rw [add _ (by decide)]
    omega)
  have w := h (v + ABI.accIsWritableOffset) (by
    rw [add _ (by decide)]
    omega)
  simp only [expectedCpiInfo, r, s, w]

private theorem infos_eq {P : SvmState} (h : HighEq P) (p : Ptr) :
    expectedCpiInfosList P p views = expectedCpiInfosList s0 p views := by
  have go : ∀ vs : List AccountView, (∀ v ∈ vs, v ∈ views) → ∀ p,
      expectedCpiInfosList P p vs = expectedCpiInfosList s0 p vs := by
    intro vs
    induction vs with
    | nil => intro _ _
             rfl
    | cons v vs ih =>
      intro mem p
      simp only [expectedCpiInfosList, info_eq h p v (mem v (by simp))]
      rw [ih (fun v hv => mem v (List.mem_cons_of_mem _ hv))]
  exact go views (fun _ h => h) p

private theorem keys_eq {P : SvmState} (h : HighEq P) :
    views.map (accKey P) = views.map (accKey s0) := by
  apply List.map_congr_left
  intro v hv
  have bounds : ∀ v ∈ views, 17179900656 ≤ v.keyPtr.toNat ∧ v.keyPtr.toNat + 32 ≤ 2 ^ 64 := by
    simp only [views, mkts,
      List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  exact high_key h _ (bounds v hv).1 (bounds v hv).2

private theorem expected_length (s : SvmState) (vs : List AccountView) (p : Ptr) :
    (expectedCpiInfosList s p vs).length = vs.length := by
  induction vs generalizing p with
  | nil => rfl
  | cons v vs ih => simp only [expectedCpiInfosList, List.length_cons, ih]

private theorem expected_get (s : SvmState) (vs : List AccountView) (p : Ptr)
    (i : Nat) (hi : i < vs.length) :
    ∃ q, (expectedCpiInfosList s p vs)[i]'(by
      rw [expected_length]
      exact hi) = expectedCpiInfo s q (vs[i]'hi) := by
  induction vs generalizing p i with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero => exact ⟨p, rfl⟩
    | succ i => exact ih (p + 56) i (Nat.lt_of_succ_lt_succ hi)

private theorem transport {P u : SvmState} (hp : HighEq P) (hu : HighEq u)
    (hi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wire : Wire P u) :
    TrailCpiTransport u ((layout P).call.inv u) views (accKey P a.percProg) := by
  let inv := (layout P).call.inv u
  have wins : ∀ v ∈ views, AccWindow v := by
    simp only [views, mkts,
      List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  have unique : (views.map (accKey P)).Nodup := by
    rw [keys_eq hp]
    decide +kernel
  obtain ⟨resolve, specs, nd, len⟩ := trail_resolve_positional wire hi wins (by rfl) unique
  change inv.infos.length = views.length at len
  have infos : inv.infos = expectedCpiInfosList s0 (layout P).call.infosPtr views :=
    wire.infos.trans (infos_eq hp _)
  have shape : ∀ i (h : i < inv.infos.length),
      InfoSlotShape (inv.infos[i]'h) (views[i]'(by omega)) := by
    intro i h
    have mems : ∀ v ∈ views, inAccMem v 88 := by
      simp only [views, mkts,
        List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel
    have nws : ∀ v ∈ views,
        v.dataPtr.toNat + (s0.readU64 (v + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
      simp only [views, mkts,
        List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel
    have bound : (layout P).call.infosPtr.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat := wire.infosEnd
    obtain ⟨_, sh⟩ := expectedCpiInfosList_shape _ views bound mems nws i (by rwa [← infos])
    simpa only [← infos] using sh
  refine ⟨?_, resolve, nd, ?_, wire.dataLen, len, shape, ?_, ?_⟩
  · rw [isProgInv_iff_readPubkey, wire.programPtr]
    exact (high_key hu _ (by decide +kernel) (by decide +kernel)).trans
      (high_key hp _ (by decide +kernel) (by decide +kernel)).symm
  · rw [len]
    decide
  · intro i j h1 h2 ne
    change i < inv.infos.length at h1
    change j < inv.infos.length at h2
    refine ⟨?_, ?_⟩
    · have hI : i < views.length := by omega
      have hJ : j < views.length := by omega
      obtain ⟨p, ei⟩ := expected_get s0 views (layout P).call.infosPtr i hI
      obtain ⟨q, ej⟩ := expected_get s0 views (layout P).call.infosPtr j hJ
      have ei' : inv.infos[i] = expectedCpiInfo s0 p views[i] := by simpa only [infos] using ei
      have ej' : inv.infos[j] = expectedCpiInfo s0 q views[j] := by simpa only [infos] using ej
      change views[i].toNat + 88 + (inv.infos[i]).dataLen.toNat ≤ views[j].toNat ∨
        views[j].toNat + 88 + (inv.infos[j]).dataLen.toNat ≤ views[i].toNat
      rw [ei', ej']
      have check : ∀ i j : Fin 8, i ≠ j →
          (views[i.val]).toNat + 88 + (s0.readU64 (views[i.val] + ABI.accDataLenOffset)).toNat ≤
            (views[j.val]).toNat ∨
          (views[j.val]).toNat + 88 + (s0.readU64 (views[j.val] + ABI.accDataLenOffset)).toNat ≤
            (views[i.val]).toNat := by decide +kernel
      exact check ⟨i, hI⟩ ⟨j, hJ⟩ (fun e => ne (congrArg Fin.val e))
    · have disj := expectedCpiInfosList_disjoint_ptrs (s := s0)
        (layout P).call.infosPtr views wire.infosEnd
      simpa only [← infos] using disj i j (by rwa [← infos]) (by rwa [← infos]) ne
  · intro i h
    change i < inv.infos.length at h
    have hI : i < views.length := by omega
    obtain ⟨p, ei⟩ := expected_get s0 views (layout P).call.infosPtr i hI
    have ei' : inv.infos[i] = expectedCpiInfo s0 p views[i] := by simpa only [infos] using ei
    change (inv.infos[i]).dataLen = memReadU64 u.mem ((inv.infos[i]).lamportsPtr + 8) ∧
      (inv.infos[i]).dataLen ≤ MAX_ACCOUNT_DATA_LEN
    rw [ei']
    change s0.readU64 (views[i] + ABI.accDataLenOffset) =
      u.readU64 (views[i] + ABI.accLamportsOffset + 8) ∧ _
    have offset : (ABI.accLamportsOffset + 8 : UInt64) = ABI.accDataLenOffset := rfl
    rw [UInt64.add_assoc, offset]
    have bounds : ∀ i : Fin 8,
        17179900656 ≤ (views[i.val] + ABI.accDataLenOffset).toNat ∧
        (views[i.val] + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64 ∧
        s0.readU64 (views[i.val] + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := by decide +kernel
    obtain ⟨lo, nw, mx⟩ := bounds ⟨i, hI⟩
    exact ⟨(high_word hu _ lo nw).symm, mx⟩

private abbrev writable (i : Nat) : Bool := decide (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5)
private abbrev signer (i : Nat) : Bool := decide (i = 2)

private theorem key_matrix {u : SvmState} (h : HighEq u) (i j : Fin 8) :
    memEq32 u.mem views[i.val].keyPtr views[j.val].keyPtr = decide (i = j) := by
  have bounds : ∀ i : Fin 8, 17179900656 ≤ views[i.val].keyPtr.toNat ∧
      views[i.val].keyPtr.toNat + 32 ≤ 2 ^ 64 := by decide +kernel
  have unique : ∀ i j : Fin 8, accKey s0 views[i.val] = accKey s0 views[j.val] ↔ i = j := by
    decide +kernel
  have eq : memEq32 u.mem views[i.val].keyPtr views[j.val].keyPtr = true ↔ i = j := by
    rw [memEq32_iff_memReadPubkey, memReadPubkey_eq_readPubkey u, memReadPubkey_eq_readPubkey u,
      high_key h _ (bounds i).1 (bounds i).2, high_key h _ (bounds j).1 (bounds j).2]
    exact unique i j
  cases b : memEq32 u.mem views[i.val].keyPtr views[j.val].keyPtr
  · have ne : i ≠ j := fun e => Bool.noConfusion (b.symm.trans (eq.mpr e))
    simp [ne]
  · simp [eq.mp b]

private theorem meta_any {u : SvmState} (h : HighEq u) (i : Fin 8) :
    (expectedCpiMetasList entries).any
        (fun m => m.isWritable && memEq32 u.mem views[i.val].keyPtr m.pubkeyPtr) = writable i.val ∧
    (expectedCpiMetasList entries).any
        (fun m => m.isSigner && memEq32 u.mem views[i.val].keyPtr m.pubkeyPtr) = signer i.val := by
  have expanded : expectedCpiMetasList entries =
      [expectedCpiMeta views[0] 1 0, expectedCpiMeta views[1] 1 0,
       expectedCpiMeta views[2] 0 1, expectedCpiMeta views[3] 1 0,
       expectedCpiMeta views[4] 0 0, expectedCpiMeta views[5] 1 0,
       expectedCpiMeta views[6] 0 0, expectedCpiMeta views[7] 0 0] := rfl
  rw [expanded]
  simp only [List.any_cons, List.any_nil, expectedCpiMeta,
    Bool.or_false, key_matrix h i ⟨0, by decide⟩, key_matrix h i ⟨1, by decide⟩,
    key_matrix h i ⟨2, by decide⟩, key_matrix h i ⟨3, by decide⟩,
    key_matrix h i ⟨4, by decide⟩, key_matrix h i ⟨5, by decide⟩,
    key_matrix h i ⟨6, by decide⟩, key_matrix h i ⟨7, by decide⟩]
  have small := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases cases with e | e | e | e | e | e | e | e
  all_goals simp only [Fin.ext_iff, e]
  all_goals decide

private theorem length_eight {u : SvmState} {inv : CpiInvocation} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program) : inv.infos.length = 8 := geom.lengthEq

set_option backward.isDefEq.respectTransparency false in
private theorem flags {P u : SvmState} (_hp : HighEq P) (hu : HighEq u)
    (wire : Wire P u) (geom : TrailCpiTransport u ((layout P).call.inv u) views (accKey P a.percProg))
    (priv : cpiPrivilegesValid u.mem ((layout P).call.inv u) = true) :
    ∀ i : Fin 8,
      cpiMetaAllowsWrite u.mem ((layout P).call.inv u)
        (((layout P).call.inv u).infos[i.val]'(Nat.lt_of_lt_of_eq i.isLt (length_eight geom).symm)) =
          writable i.val ∧
      cpiMetaAllowsSign u.mem ((layout P).call.inv u)
        (((layout P).call.inv u).infos[i.val]'(Nat.lt_of_lt_of_eq i.isLt (length_eight geom).symm)) =
          signer i.val := by
  let inv := (layout P).call.inv u
  have len : inv.infos.length = 8 := geom.lengthEq
  have metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = expectedCpiMetasList entries := wire.metas
  obtain ⟨_, _, _, nonzero, resolved, res, check⟩ := (cpiMetasResolveOk_eq_true_iff u.mem inv).mp priv
  have same : resolved = inv.infos := Option.some.inj (res.symm.trans geom.resolve)
  subst resolved
  have ml : inv.metasLen ≠ 0 := by
    intro zero
    have length := congrArg List.length metas
    have z : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length = 0 := by
      rw [zero]
      rfl
    change _ = 8 at length
    omega
  have mp := nonzero ml
  intro i
  have hI : i.val < inv.infos.length := by omega
  have hM : i.val < (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length := by
    rw [metas]
    exact i.isLt
  have sh := geom.shape i.val hI
  have hc := check i.val hM hI
  have metashape : (expectedCpiMetasList entries)[i.val]'(by exact i.isLt) =
      { pubkeyPtr := views[i.val].keyPtr, isSigner := signer i.val, isWritable := writable i.val } := by
    have all : ∀ i : Fin 8, (expectedCpiMetasList entries)[i.val]'(by exact i.isLt) =
        { pubkeyPtr := views[i.val].keyPtr, isSigner := signer i.val, isWritable := writable i.val } := by
      intro ⟨k, hk⟩
      have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rfl
    exact all i
  simp only [metas] at hc
  rw [metashape] at hc
  have any := meta_any hu i
  change cpiMetaAllowsWrite u.mem inv (inv.infos[i.val]'hI) = writable i.val ∧
    cpiMetaAllowsSign u.mem inv (inv.infos[i.val]'hI) = signer i.val
  unfold cpiMetaAllowsWrite cpiMetaAllowsSign
  have key : (inv.infos[i.val]'hI).keyPtr = views[i.val].keyPtr := sh.keyEq
  have zeroL : (inv.metasLen == 0) = false := Bool.eq_false_iff.mpr (fun h => ml (beq_iff_eq.mp h))
  have zeroP : (inv.metasPtr == 0) = false := Bool.eq_false_iff.mpr (fun h => mp (beq_iff_eq.mp h))
  dsimp only [inv] at *
  simp only [zeroL, zeroP, Bool.or_false, Bool.false_eq_true, ↓reduceIte, metas, key, any.1, any.2]
  cases w : writable i.val
  all_goals cases sg : signer i.val
  all_goals simp_all only [Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or,
    Bool.and_false, Bool.and_true, Bool.false_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', ite_self, ↓reduceIte, and_true]

private def specsReads : List SerializedAccSpec :=
  (List.finRange 8).map fun i =>
    { key := accKey s0 views[i.val], owner := accOwner s0 views[i.val],
      lamports := s0.readU64 (views[i.val] + ABI.accLamportsOffset),
      dataLen := s0.readU64 (views[i.val] + ABI.accDataLenOffset),
      isSigner := if signer i.val then 1 else 0,
      isWritable := if writable i.val then 1 else 0 }

private def specs0 : List SerializedAccSpec :=
  [{ key := ⟨101, 0, 0, 0⟩, owner := ⟨100, 0, 0, 0⟩, lamports := 1000, dataLen := 136, isWritable := 1 },
   { key := ⟨108, 0, 0, 0⟩, owner := ⟨100, 0, 0, 0⟩, lamports := 1000, dataLen := 976, isWritable := 1 },
   { key := ⟨5559518776992631330, 686612855286280691, 14459653417167796088, 11332368465602039124⟩,
     owner := systemProgId, lamports := 1000, dataLen := 0, isSigner := 1 },
   { key := ⟨104, 0, 0, 0⟩, owner := splTokenProgId, lamports := 1000, dataLen := 165, isWritable := 1 },
   { key := ⟨105, 0, 0, 0⟩, owner := splTokenProgId, lamports := 1000, dataLen := 82 },
   { key := ⟨11267170378617438388, 10543857819829831814, 17078339113764362306, 6863667260965273150⟩,
     owner := splTokenProgId, lamports := 1000, dataLen := 165, isWritable := 1 },
   { key := splTokenProgId, owner := systemProgId, lamports := 1000, dataLen := 0 },
   { key := ⟨102, 0, 0, 0⟩, owner := ⟨100, 0, 0, 0⟩, lamports := 1000, dataLen := 464 }]

private theorem specs0_reads : specs0 = specsReads := by decide +kernel

set_option backward.isDefEq.respectTransparency false in
private theorem specs_eq {P u : SvmState} (hp : HighEq P) (hu : HighEq u)
    (wire : Wire P u) (geom : TrailCpiTransport u ((layout P).call.inv u) views (accKey P a.percProg))
    (priv : cpiPrivilegesValid u.mem ((layout P).call.inv u) = true) :
    cpiCalleeAccSpecs u.mem ((layout P).call.inv u) = specs0 := by
  let inv := (layout P).call.inv u
  have lens : inv.infos.length = 8 := geom.lengthEq
  have specmap : cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) := by
    unfold cpiCalleeAccSpecs
    rw [geom.resolve]
    exact cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv inv.infos geom.unique
  rw [specmap, specs0_reads]
  apply List.ext_getElem (by simp only [List.length_map, specsReads, List.length_finRange, lens])
  intro i h1 h2
  have i8 : i < 8 := by simpa only [List.length_map, lens] using h1
  have hI : i < inv.infos.length := by omega
  have sh := geom.shape i hI
  have fl := flags hp hu wire geom priv ⟨i, i8⟩
  simp only [specsReads, List.getElem_map, List.getElem_finRange, Fin.val_cast]
  change cpiCalleeAccSpec u.mem inv (inv.infos[i]'hI) =
    { key := accKey s0 views[i], owner := accOwner s0 views[i],
      lamports := s0.readU64 (views[i] + ABI.accLamportsOffset),
      dataLen := s0.readU64 (views[i] + ABI.accDataLenOffset),
      isSigner := if signer i then 1 else 0, isWritable := if writable i then 1 else 0 }
  unfold cpiCalleeAccSpec
  rw [fl.1, fl.2, sh.keyEq, sh.ownEq, sh.lamEq]
  have infos : inv.infos = expectedCpiInfosList s0 (layout P).call.infosPtr views :=
    wire.infos.trans (infos_eq hp _)
  obtain ⟨p, ei⟩ := expected_get s0 views (layout P).call.infosPtr i i8
  have ei' : inv.infos[i] = expectedCpiInfo s0 p views[i] := by
    simp only [infos]
    exact ei
  have bounds : ∀ i : Fin 8,
      17179900656 ≤ views[i.val].toNat ∧ views[i.val].toNat + 88 < 2 ^ 64 := by decide +kernel
  obtain ⟨lo, nw⟩ := bounds ⟨i, i8⟩
  change 17179900656 ≤ views[i].toNat at lo
  change views[i].toNat + 88 < 2 ^ 64 at nw
  have add (k : UInt64) (hk : k.toNat ≤ 80) : (views[i] + k).toNat = views[i].toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have key := high_key hu (views[i] + ABI.accKeyOffset) (by
    rw [add _ (by decide)]
    omega) (by
    rw [add _ (by decide)]
    change views[i].toNat + 8 + 32 ≤ 2 ^ 64
    omega)
  have own := high_key hu (views[i] + ABI.accOwnerOffset) (by
    rw [add _ (by decide)]
    omega) (by
    rw [add _ (by decide)]
    change views[i].toNat + 40 + 32 ≤ 2 ^ 64
    omega)
  have lam := high_word hu (views[i] + ABI.accLamportsOffset) (by
    rw [add _ (by decide)]
    omega) (by
    rw [add _ (by decide)]
    change views[i].toNat + 72 + 8 ≤ 2 ^ 64
    omega)
  simp only [memReadPubkey_eq_readPubkey u, key, own, memReadU64_eq_readU64 u, lam]
  have exec : ∀ i : Fin 8, s0.mem (views[i.val] + ABI.accIsExecutableOffset) = 0 := by decide +kernel
  have ex : u.mem (views[i] + ABI.accIsExecutableOffset) = 0 := by
    rw [hu _ (by rw [add _ (by decide)]
                 omega)]
    exact exec ⟨i, i8⟩
  have lenEq : (inv.infos[i]'hI).dataLen = s0.readU64 (views[i] + ABI.accDataLenOffset) := by
    rw [ei']
    rfl
  rw [lenEq]
  have cancel : views[i] + ABI.accKeyOffset - ABI.accKeyOffset = views[i] := by
    exact UInt64.add_sub_cancel _ _
  simp only [cancel, ex, beq_self_eq_true, ↓reduceIte, ite_self]
  rfl

private theorem slot_byte_eq {u : SvmState} (h : HighEq u) (v : AccountView) (hv : v ∈ views)
    (p q : Ptr) (spec : SerializedAccSpec) (off : Nat) :
    cpiSlotByte u.mem spec (expectedCpiInfo s0 p v) off =
      cpiSlotByte s0.mem spec (expectedCpiInfo s0 q v) off := by
  have bounds : ∀ v ∈ views, 17179900656 ≤ v.dataPtr.toNat ∧
      v.dataPtr.toNat + (s0.readU64 (v + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
    simp only [views, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  obtain ⟨lo, nw⟩ := bounds v hv
  by_cases data : 88 ≤ off ∧ off < 88 + (s0.readU64 (v + ABI.accDataLenOffset)).toNat
  · have byte : u.mem (v.dataPtr + UInt64.ofNat (off - 88)) =
        s0.mem (v.dataPtr + UInt64.ofNat (off - 88)) := by
      apply h
      have range : off - 88 < (s0.readU64 (v + ABI.accDataLenOffset)).toNat := by omega
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    unfold cpiSlotByte
    simp only [expectedCpiInfo, byte]
    rfl
  · have either : off < 88 ∨ ¬ off < 88 + (s0.readU64 (v + ABI.accDataLenOffset)).toNat := by omega
    rcases either with small | large
    · unfold cpiSlotByte
      simp only [small, ↓reduceIte]
    · unfold cpiSlotByte
      simp only [expectedCpiInfo, large, ↓reduceIte]

private theorem accounts_image_eq {u : SvmState} (h : HighEq u) (vs : List AccountView)
    (hv : ∀ v ∈ vs, v ∈ views) (specs : List SerializedAccSpec) (p q : Ptr) (rel : Nat) :
    readCpiAccsMem u.mem rel ((expectedCpiInfosList s0 p vs).zip specs) =
      readCpiAccsMem s0.mem rel ((expectedCpiInfosList s0 q vs).zip specs) := by
  induction vs generalizing specs p q rel with
  | nil => rfl
  | cons v vs ih =>
    cases specs with
    | nil => rfl
    | cons spec specs =>
      simp only [expectedCpiInfosList, List.zip_cons_cons, readCpiAccsMem]
      split
      · exact slot_byte_eq h v (hv v (by simp)) p q spec rel
      · exact ih (fun v mem => hv v (List.mem_cons_of_mem _ mem)) specs (p + 56) (q + 56) _

private abbrev dataBytes : List UInt8 := [IxOp.withdrawCollateral] ++ u64ToLeBytes 1

private def coreImage (addr : Ptr) : UInt8 :=
  let r := addr.toNat - ACC_MEM_LO.toNat
  let total := totalAccsBytes specs0
  if addr.toNat < ACC_MEM_LO.toNat then 0
  else if r < 8 then u64Byte 8 r
  else if r < 8 + total then
    readCpiAccsMem s0.mem (r - 8) ((expectedCpiInfosList s0 0 views).zip specs0)
  else if r < 8 + total + 8 then u64Byte 9 (r - (8 + total))
  else if r < 8 + total + 8 + 9 then (dataBytes[r - (8 + total + 8)]?).getD 0
  else if r < 8 + total + 8 + 9 + 32 then
    pubkeyByte (accKey s0 a.percProg) (r - (8 + total + 8 + 9))
  else 0

private theorem bytes_get (mem : Ptr → UInt8) (p : Ptr) (n j : Nat) (hj : j < n) :
    (memReadBytes mem p n)[j]'(by
      have len : ∀ n p, (memReadBytes mem p n).length = n := by
        intro n
        induction n with
        | zero => intro p
                  rfl
        | succ n ih => intro p
                       simp only [memReadBytes, List.length_cons, ih]
      simpa only [len] using hj) = mem (p + UInt64.ofNat j) := by
  induction n generalizing p j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => change mem p = mem (p + 0)
              rw [UInt64.add_zero]
    | succ j =>
      have prev := ih (p + 1) j (by omega)
      simp only [memReadBytes, List.getElem_cons_succ] at *
      rw [prev, UInt64.ofNat_add, UInt64.add_assoc]
      congr 2
      exact UInt64.add_comm _ _

set_option backward.isDefEq.respectTransparency false in
private theorem image_eq {P u : SvmState} (hp : HighEq P) (hu : HighEq u)
    (wire : Wire P u) (geom : TrailCpiTransport u ((layout P).call.inv u) views (accKey P a.percProg))
    (priv : cpiPrivilegesValid u.mem ((layout P).call.inv u) = true)
    (bytes : memReadBytes u.mem ((layout P).call.inv u).dataPtr 9 = dataBytes) :
    marshalCpiCalleeMem (accKey P a.percProg) u.mem ((layout P).call.inv u) = coreImage := by
  let inv := (layout P).call.inv u
  have specEq :=  specs_eq hp hu wire geom priv
  have infos : inv.infos = expectedCpiInfosList s0 (layout P).call.infosPtr views :=
    wire.infos.trans (infos_eq hp _)
  have key : accKey P a.percProg = accKey s0 a.percProg :=
    high_key hp a.percProg.keyPtr (by decide +kernel) (by decide +kernel)
  dsimp only [inv] at *
  funext addr
  unfold marshalCpiCalleeMem coreImage
  simp only [geom.resolve, Option.getD_some, specEq, infos, geom.ixLen, key]
  have len : specs0.length = 8 := by decide +kernel
  simp only [len, show (9 : UInt64).toNat = 9 from rfl]
  by_cases lo : addr.toNat < ACC_MEM_LO.toNat
  · simp only [lo, ↓reduceIte]
  simp only [lo, ↓reduceIte]
  by_cases count : addr.toNat - ACC_MEM_LO.toNat < 8
  · simp only [count, ↓reduceIte]
    rfl
  simp only [count, ↓reduceIte]
  by_cases accs : addr.toNat - ACC_MEM_LO.toNat < 8 + totalAccsBytes specs0
  · simp only [accs, ↓reduceIte]
    exact accounts_image_eq hu views (fun _ h => h) specs0 (layout P).call.infosPtr 0 _
  simp only [accs, ↓reduceIte]
  by_cases ixlen : addr.toNat - ACC_MEM_LO.toNat < 8 + totalAccsBytes specs0 + 8
  · simp only [ixlen, ↓reduceIte]
  simp only [ixlen, ↓reduceIte]
  by_cases ixdata : addr.toNat - ACC_MEM_LO.toNat < 8 + totalAccsBytes specs0 + 8 + 9
  · simp only [ixdata, ↓reduceIte]
    have j : addr.toNat - ACC_MEM_LO.toNat - (8 + totalAccsBytes specs0 + 8) < 9 := by omega
    have read := bytes_get u.mem ((layout P).call.inv u).dataPtr 9 _ j
    simp only [bytes] at read
    rw [List.getElem?_eq_getElem (by exact j), Option.getD_some]
    exact read.symm
  simp only [ixdata, ↓reduceIte]

private def calleeStateOf (mem : Ptr → UInt8) (specs : List SerializedAccSpec)
    (program : Pubkey) (budget slot : UInt64) : SvmState :=
  { mem, stackSp := STACK_MEM_HI, slot,
    callerProgramId := pubkeyToBytes program, txDataAllocated := budget,
    cpiHandler := defaultCpiHandler, cpiBaselineMem := some mem,
    cpiBaselineSlots := cpiBaselineSlotsOf specs,
    callerSlotPrivileges := pinCpiCallerSlots fun p =>
      ((List.range specs.length).find? fun i => p == accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset).bind
        fun i => match specs[i]? with
        | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
        | none => none }

private def coreState (budget : UInt64) : SvmState :=
  calleeStateOf coreImage specs0 (accKey s0 a.percProg) budget 100

private abbrev cv (i : Nat) : AccountView := accPtr ACC_MEM_LO specs0 i
private abbrev ci : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs0 + 8, 9⟩
private abbrev cp : Ptr := ci.ptr + 9

private instance (p : Ptr) (n : Nat) : Decidable (inAccMem p n) := by
  unfold inAccMem
  infer_instance
private instance (p n q m : UInt64) : Decidable (spansDisjoint p n q m) := by
  unfold spansDisjoint
  infer_instance
private instance (p n : UInt64) : Decidable (SpanValid p n) := by
  unfold SpanValid
  infer_instance

private theorem core_rd64 (b p : UInt64) :
    (coreState b).readU64 p = (coreState 0).readU64 p := by rfl
private theorem core_pk (b p : UInt64) :
    readPubkey (coreState b) p = readPubkey (coreState 0) p := by rfl
private theorem core_key (b p : UInt64) :
    accKey (coreState b) p = accKey (coreState 0) p := by rfl
private theorem core_owner (b p : UInt64) :
    accOwner (coreState b) p = accOwner (coreState 0) p := by rfl
private theorem core_leg (b p : UInt64) :
    Leg.read (coreState b) p = Leg.read (coreState 0) p := by rfl
private theorem core_market (b p : UInt64) :
    Market.read (coreState b) p = Market.read (coreState 0) p := by rfl

private theorem spl_directMode : ¬ (coreState 0).linkedCalleeProgs.contains (pubkeyToBytes splTokenProgId) := by
  decide +kernel

private theorem spl_callerLen : (coreState 0).callerProgramId.length = 32 := by decide +kernel

private theorem spl_dexSpan : inAccMem (cv 0) 224 := by decide +kernel

private theorem spl_tokSpan : inAccMem (cv 6) 88 := by decide +kernel

private theorem spl_vaultSpan : inAccMem (cv 5) 253 := by decide +kernel

private theorem spl_mintSpan : inAccMem (cv 4) 170 := by decide +kernel

private theorem spl_destSpan : inAccMem (cv 3) 253 := by decide +kernel

private theorem spl_disjDV : spansDisjoint (cv 0) 224 (cv 5) 253 := by decide +kernel

private theorem spl_disjDM : spansDisjoint (cv 0) 224 (cv 4) 170 := by decide +kernel

private theorem spl_disjDD : spansDisjoint (cv 0) 224 (cv 3) 253 := by decide +kernel

private theorem spl_disjDT : spansDisjoint (cv 0) 224 (cv 6) 88 := by decide +kernel

private theorem spl_disjVD : spansDisjoint (cv 5) 253 (cv 3) 253 := by decide +kernel

private theorem spl_disjVM : spansDisjoint (cv 5) 253 (cv 4) 170 := by decide +kernel

private theorem spl_disjDMt : spansDisjoint (cv 3) 253 (cv 4) 170 := by decide +kernel

private theorem spl_disjBal :
    spansDisjoint (AccountView.dataPtr (cv 5) + 64) 8 (AccountView.dataPtr (cv 3) + 64) 8 := by decide +kernel

private theorem spl_tokNonDup : (coreState 0).mem (cv 6) = ABI.nonDupMarker := by decide +kernel

private theorem spl_mintNonDup : (coreState 0).mem (cv 4) = ABI.nonDupMarker := by decide +kernel

private theorem spl_vaultNonDup : (coreState 0).mem (cv 5) = ABI.nonDupMarker := by decide +kernel

private theorem spl_tokKey : accKey (coreState 0) (cv 6) = splTokenProgId := by decide +kernel

private theorem spl_dexMint :
    accKey (coreState 0) (cv 4) = readPubkey (coreState 0) (AccountView.dataPtr (cv 0) + DexOff.quoteMint) := by
  decide +kernel

private theorem spl_dexVault :
    accKey (coreState 0) (cv 5) = readPubkey (coreState 0) (AccountView.dataPtr (cv 0) + DexOff.vaultPda) := by
  decide +kernel

private theorem spl_destNeVault : accKey (coreState 0) (cv 3) ≠ accKey (coreState 0) (cv 5) := by decide +kernel

private theorem spl_mintNeDest : accKey (coreState 0) (cv 4) ≠ accKey (coreState 0) (cv 3) := by decide +kernel

private theorem spl_vaultNeMint : accKey (coreState 0) (cv 5) ≠ accKey (coreState 0) (cv 4) := by decide +kernel

private theorem spl_vaultOwn : accOwner (coreState 0) (cv 5) = splTokenProgId := by decide +kernel

private theorem spl_mintOwn : accOwner (coreState 0) (cv 4) = splTokenProgId := by decide +kernel

private theorem spl_destOwn : accOwner (coreState 0) (cv 3) = splTokenProgId := by decide +kernel

private theorem spl_vaultSz : (coreState 0).readU64 ((cv 5) + ABI.accDataLenOffset) = 165 := by decide +kernel

private theorem spl_mintSz : (coreState 0).readU64 ((cv 4) + ABI.accDataLenOffset) = 82 := by decide +kernel

private theorem spl_destSz : (coreState 0).readU64 ((cv 3) + ABI.accDataLenOffset) = 165 := by decide +kernel

private theorem spl_vaultWritable : SplTokenSpecs.accCallerWritable (coreState 0) (cv 5) = true := by decide +kernel

private theorem spl_destWritable : SplTokenSpecs.accCallerWritable (coreState 0) (cv 3) = true := by decide +kernel

private theorem spl_mintInit : (coreState 0).mem (AccountView.dataPtr (cv 4) + 45) = 1 := by decide +kernel

private theorem spl_mintDec :
    (coreState 0).mem (AccountView.dataPtr (cv 4) + 44) =
      (coreState 0).mem (AccountView.dataPtr (cv 0) + DexOff.decimals) := by
  decide +kernel

private theorem spl_vaultInit : (coreState 0).mem (AccountView.dataPtr (cv 5) + 108) = 1 := by decide +kernel

private theorem spl_destInit : (coreState 0).mem (AccountView.dataPtr (cv 3) + 108) = 1 := by decide +kernel

private theorem spl_vaultMint :
    readPubkey (coreState 0) (AccountView.dataPtr (cv 5)) = accKey (coreState 0) (cv 4) := by decide +kernel

private theorem spl_destMint : readPubkey (coreState 0) (AccountView.dataPtr (cv 3)) = accKey (coreState 0) (cv 4) := by
  decide +kernel

private theorem spl_vaultNN : (coreState 0).readU32 (AccountView.dataPtr (cv 5) + 109) = 0 := by decide +kernel

private theorem spl_destNN : (coreState 0).readU32 (AccountView.dataPtr (cv 3) + 109) = 0 := by decide +kernel

private theorem spl_vaultAuth :
    readPubkey (coreState 0) (AccountView.dataPtr (cv 5) + 32) = accKey (coreState 0) (cv 5) := by decide +kernel

private theorem spl_noDel :
    (coreState 0).readU32 (AccountView.dataPtr (cv 5) + 72) ≠ 1 ∨
    readPubkey (coreState 0) (AccountView.dataPtr (cv 5) + 76) ≠ accKey (coreState 0) (cv 5) := by
  decide +kernel

private theorem spl_debit : (1 : UInt64).toNat ≤ (splBalance (coreState 0) (cv 5)).toNat := by decide +kernel

private theorem spl_credit : (splBalance (coreState 0) (cv 3)).toNat + (1 : UInt64).toNat < 2 ^ 64 := by decide +kernel

private theorem spl_slots :
    ∀ a ∈ [(cv 5), (cv 4), (cv 3)], CallerAccount (coreState 0) a := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

elab "vaultFact%" n:ident : term => do
  let wanted := `Percolator.Verify.TypedVaultCpiDischarge ++ n.getId
  for (name, _) in (← Lean.getEnv).constants.toList do
    if Lean.privateToUserName? name == some wanted then
      return Lean.mkConst name
  throwError "Missing imported vault fact {wanted}"

private abbrev originalState : SvmState := vaultFact% pvState
private abbrev originalAcc : Nat → AccountView := vaultFact% pvAcc
private abbrev tokenVaultKey : Pubkey :=
  ⟨11267170378617438388, 10543857819829831814, 17078339113764362306, 6863667260965273150⟩

private theorem spl_pda :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey (coreState 0) (cv 0))
      ((coreState 0).mem ((cv 0).dataPtr + DexOff.vaultBump)))
      (coreState 0).callerProgramId = pubkeyToBytes (accKey (coreState 0) (cv 5)) := by
  have fact := vaultFact% pv_coreFacts_pda
  have oldDex : accKey originalState (originalAcc 4) = ⟨101, 0, 0, 0⟩ := by decide +kernel
  have oldBump : originalState.mem ((originalAcc 4).dataPtr + DexOff.vaultBump) = 0 := by decide +kernel
  have oldCore : accKey originalState (originalAcc 10) = ⟨100, 0, 0, 0⟩ := by decide +kernel
  have oldVault : accKey originalState (originalAcc 8) = tokenVaultKey := by decide +kernel
  change pdaDerive (pda3SeedsBytes _ (accKey originalState (originalAcc 4))
    (originalState.mem ((originalAcc 4).dataPtr + DexOff.vaultBump)))
    (pubkeyToBytes (accKey originalState (originalAcc 10))) =
      pubkeyToBytes (accKey originalState (originalAcc 8)) at fact
  rw [oldDex, oldBump, oldCore, oldVault] at fact
  have newDex : accKey (coreState 0) (cv 0) = ⟨101, 0, 0, 0⟩ := by decide +kernel
  have newBump : (coreState 0).mem ((cv 0).dataPtr + DexOff.vaultBump) = 0 := by decide +kernel
  have newVault : accKey (coreState 0) (cv 5) = tokenVaultKey := by decide +kernel
  rw [newDex, newBump, newVault]
  exact fact

private theorem spl_offCurve : ConcreteIsOffCurvePda (accKey (coreState 0) (cv 5)) := by
  have fact := vaultFact% pv_coreFacts_offCurve
  have oldVault : accKey originalState (originalAcc 8) = tokenVaultKey := by decide +kernel
  change ConcreteIsOffCurvePda (accKey originalState (originalAcc 8)) at fact
  rw [oldVault] at fact
  have newVault : accKey (coreState 0) (cv 5) = tokenVaultKey := by decide +kernel
  rw [newVault]
  exact fact

private theorem spl_facts (budget : UInt64) (hb : budget ≤ MAX_TX_DATA_ALLOC) :
    CoreSplFacts (coreState budget) (cv 0) (cv 6) (cv 5) (cv 4) (cv 3) 1 :=
  { handler := rfl, budget := hb,
    directMode := spl_directMode
    callerLen := spl_callerLen
    dexSpan := spl_dexSpan
    tokSpan := spl_tokSpan
    vaultSpan := spl_vaultSpan
    mintSpan := spl_mintSpan
    destSpan := spl_destSpan
    disjDV := spl_disjDV
    disjDM := spl_disjDM
    disjDD := spl_disjDD
    disjDT := spl_disjDT
    disjVD := spl_disjVD
    disjVM := spl_disjVM
    disjDMt := spl_disjDMt
    disjBal := spl_disjBal
    tokNonDup := spl_tokNonDup
    mintNonDup := spl_mintNonDup
    vaultNonDup := spl_vaultNonDup
    tokKey := spl_tokKey
    dexMint := spl_dexMint
    dexVault := spl_dexVault
    destNeVault := spl_destNeVault
    mintNeDest := spl_mintNeDest
    vaultNeMint := spl_vaultNeMint
    vaultOwn := spl_vaultOwn
    mintOwn := spl_mintOwn
    destOwn := spl_destOwn
    vaultSz := spl_vaultSz
    mintSz := spl_mintSz
    destSz := spl_destSz
    vaultWritable := spl_vaultWritable
    destWritable := spl_destWritable
    mintInit := spl_mintInit
    mintDec := spl_mintDec
    vaultInit := spl_vaultInit
    destInit := spl_destInit
    vaultMint := spl_vaultMint
    destMint := spl_destMint
    vaultNN := spl_vaultNN
    destNN := spl_destNN
    vaultAuth := spl_vaultAuth
    noDel := spl_noDel
    debit := spl_debit
    credit := spl_credit
    slots := spl_slots
    pda := spl_pda
    offCurve := spl_offCurve
  }

private theorem baseline (budget : UInt64) : CoreBaselineOk (coreState budget) (cv 0) (cv 1) PflOff.size := by
  intro _
  refine ⟨coreImage, rfl, ?_, ?_⟩
  · apply cpiDirectDiffValid_refl
    have shape : cpiBaselineSlotsOf specs0 =
        [(cv 0, true), (cv 1, true), (cv 2, false), (cv 3, true),
          (cv 4, false), (cv 5, true), (cv 6, false), (cv 7, false)] := by decide +kernel
    change ∀ sl ∈ cpiBaselineSlotsOf specs0, _
    rw [shape]
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  · have shape : cpiBaselineSlotsOf specs0 =
        [(cv 0, true), (cv 1, true), (cv 2, false), (cv 3, true),
          (cv 4, false), (cv 5, true), (cv 6, false), (cv 7, false)] := by decide +kernel
    have geometry : ∀ sl ∈ cpiBaselineSlotsOf specs0,
        STACK_MEM_HI.toNat ≤ sl.1.toNat ∧
        sl.1.toNat + 88 + (memReadU64 coreImage (sl.1 + 80)).toNat < 2 ^ 64 ∧
        ((sl.2 = true ∧ memReadBytes coreImage (sl.1 + 40) 32 ==
            pubkeyToBytes (accKey s0 a.percProg) ∧
          spansDisjoint (sl.1 + 80) 8 ((cv 0).dataPtr + 88) 48 ∧
          spansDisjoint (sl.1 + 80) 8 ((cv 1).dataPtr + 88) 320) ∨
          (spansDisjoint sl.1 (88 + memReadU64 coreImage (sl.1 + 80)) (cv 0) 224 ∧
           spansDisjoint sl.1 (88 + memReadU64 coreImage (sl.1 + 80)) (cv 1) (88 + PflOff.size))) := by
      rw [shape]
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel
    intro sl mem
    obtain ⟨lo, nw, clear⟩ := geometry sl mem
    refine ⟨lo, nw, ?_⟩
    rcases clear with ⟨wr, owner, dex, pfl⟩ | other
    · left
      refine ⟨wr, owner, ?_⟩
      intro x hx writes
      rcases writes with d | p
      · exact not_inSpan_of_spansDisjoint dex d hx
      · exact not_inSpan_of_spansDisjoint pfl p hx
    · exact Or.inr other

private theorem core_next (budget : UInt64) (i : Fin 8) :
    AccountView.nextCursor (cv i.val) (coreState budget) = .ok (cv (i.val + 1)) (coreState budget) := by
  apply (nextCursor_ok_iff ..).mpr
  refine ⟨rfl, ?_⟩
  have next : ∀ i : Fin 8, cv (i.val + 1) =
      (if (coreState 0).readU8 (cv i.val) == ABI.nonDupMarker then
        cv i.val + (((coreState 0).readU64 (cv i.val + ABI.accDataLenOffset) +
          ABI.accStrideRoundAdd) &&& ABI.align8Mask) else cv i.val + 8) := by decide +kernel
  exact next i

private theorem core_marker (budget : UInt64) (i : Fin 8) :
    AccountView.requireNonDup (cv i.val) PErr.aliasedAccounts (coreState budget) = .ok () (coreState budget) := by
  apply (AccountView.requireNonDup_ok_iff ..).mpr
  refine ⟨?_, rfl⟩
  have markers : ∀ i : Fin 8, (coreState 0).readU8 (cv i.val) = ABI.nonDupMarker := by decide +kernel
  exact markers i

private theorem bind_step {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    {s t u : SvmState} {r : α} {q : β} (h : m s = .ok r t) (next : k r t = .ok q u) :
    (m >>= k) s = .ok q u := (bind_ok_iff ..).mpr ⟨r, t, h, next⟩

private theorem run_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {x : α} {s : SvmState} (run : m s = .ok x s) : (m >>= f) s = f x s := by
  change SolanaM.bind m f s = f x s
  unfold SolanaM.bind
  rw [run]

private theorem core_parse (budget : UInt64) :
    parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts (coreState budget) =
      .ok (cv 0, cv 1, cv 2, cv 3, cv 4, cv 5, cv 6, cv 7, 1, ci, cp) (coreState budget) := by
  have n : (coreState budget).readU64 ACC_MEM_LO = 8 := by
    change (coreState 0).readU64 ACC_MEM_LO = 8
    decide +kernel
  have ixLen : (coreState budget).readU64 (cv 8) = 9 := by
    change (coreState 0).readU64 (cv 8) = 9
    decide +kernel
  have skip : Input.skipAccounts (cv 7) 1 (coreState budget) = .ok (cv 8) (coreState budget) := by
    rw [Input.skipAccounts]
    simp only [show (1 : UInt64) ≠ 0 from by decide, ↓reduceDIte]
    refine bind_step (core_next budget 7) ?_
    change Input.skipAccounts (cv 8) 0 (coreState budget) = .ok (cv 8) (coreState budget)
    rw [Input.skipAccounts]
    rfl
  have skip' : Input.skipAccounts (cv 7) (8 - 7) (coreState budget) = .ok (cv 8) (coreState budget) := skip
  have first : Input.firstAccount ACC_MEM_LO = cv 0 := by decide +kernel
  have count : rawLoadU64 ACC_MEM_LO (coreState budget) = .ok 8 (coreState budget) :=
    (rawLoadU64_ok_iff ..).mpr ⟨n.symm, rfl⟩
  have required : SolanaM.require (decide ((8 : UInt64) ≥ 7)) Err.notEnoughAccountKeys
      (coreState budget) = .ok () (coreState budget) := rfl
  have loadIx : rawLoadU64 (cv 8) (coreState budget) = .ok 9 (coreState budget) :=
    (rawLoadU64_ok_iff ..).mpr ⟨ixLen.symm, rfl⟩
  unfold parseStrict7Trail Input.numAccounts
  rw [run_bind count, run_bind required, first]
  rw [run_bind (core_next budget ⟨0, by decide⟩)]
  rw [run_bind (core_next budget ⟨1, by decide⟩)]
  rw [run_bind (core_next budget ⟨2, by decide⟩)]
  rw [run_bind (core_next budget ⟨3, by decide⟩)]
  rw [run_bind (core_next budget ⟨4, by decide⟩)]
  rw [run_bind (core_next budget ⟨5, by decide⟩)]
  rw [run_bind (core_next budget ⟨6, by decide⟩)]
  rw [run_bind skip', run_bind loadIx]
  rw [run_bind (core_marker budget ⟨0, by decide⟩)]
  rw [run_bind (core_marker budget ⟨1, by decide⟩)]
  rw [run_bind (core_marker budget ⟨2, by decide⟩)]
  rw [run_bind (core_marker budget ⟨3, by decide⟩)]
  rw [run_bind (core_marker budget ⟨4, by decide⟩)]
  rw [run_bind (core_marker budget ⟨5, by decide⟩)]
  rw [run_bind (core_marker budget ⟨6, by decide⟩)]
  rfl

private theorem coll_pflSpan : inAccMem (cv 1) (88 + PflOff.size.toNat) := by decide +kernel

private theorem coll_disjDP : spansDisjoint (cv 0) 224 (cv 1) (88 + PflOff.size) := by decide +kernel

private theorem coll_disjPV : spansDisjoint (cv 1) (88 + PflOff.size) (cv 5) 253 := by decide +kernel

private theorem coll_disjPM : spansDisjoint (cv 1) (88 + PflOff.size) (cv 4) 170 := by decide +kernel

private theorem coll_disjPD : spansDisjoint (cv 1) (88 + PflOff.size) (cv 3) 253 := by decide +kernel

private theorem coll_disjPT : spansDisjoint (cv 1) (88 + PflOff.size) (cv 6) 88 := by decide +kernel

private theorem coll_ixLen : ci.len ≥ 9 := by decide +kernel

private theorem coll_amtLoad : (coreState 0).readU64 (ci.ptr + 1) = (1 : UInt64) := by decide +kernel

private theorem coll_amtPos : (1 : UInt64) > 0 := by decide +kernel

private theorem coll_ownerSig : (coreState 0).mem ((cv 2) + ABI.accIsSignerOffset) ≠ 0 := by decide +kernel

private theorem coll_dexWr : (coreState 0).mem ((cv 0) + ABI.accIsWritableOffset) ≠ 0 := by decide +kernel

private theorem coll_pflWr : (coreState 0).mem ((cv 1) + ABI.accIsWritableOffset) ≠ 0 := by decide +kernel

private theorem coll_dexOwn : accOwner (coreState 0) (cv 0) = readPubkey (coreState 0) cp := by decide +kernel

private theorem coll_dexLen : (coreState 0).readU64 ((cv 0) + ABI.accDataLenOffset) = DexOff.size := by decide +kernel

private theorem coll_dexMagic : (coreState 0).readU32 (AccountView.dataPtr (cv 0) + DexOff.magic) = MAGIC_DEX := by
  decide +kernel

private theorem coll_pflOwn : accOwner (coreState 0) (cv 1) = readPubkey (coreState 0) cp := by decide +kernel

private theorem coll_pflLen : (coreState 0).readU64 ((cv 1) + ABI.accDataLenOffset) = PflOff.size := by decide +kernel

private theorem coll_pflMagic :
    (coreState 0).readU32 (AccountView.dataPtr (cv 1) + PflOff.magic) = MAGIC_PORTFOLIO := by decide +kernel

private theorem coll_pflDex :
    accKey (coreState 0) (cv 0) = readPubkey (coreState 0) (AccountView.dataPtr (cv 1) + PflOff.dex) := by
  decide +kernel

private theorem coll_pflOwner :
    accKey (coreState 0) (cv 2) = readPubkey (coreState 0) (AccountView.dataPtr (cv 1) + PflOff.owner) := by
  decide +kernel

private theorem coll_tokND : (coreState 0).mem (cv 6) = ABI.nonDupMarker := by decide +kernel

private theorem coll_mintND : (coreState 0).mem (cv 4) = ABI.nonDupMarker := by decide +kernel

private theorem coll_vaultND : (coreState 0).mem (cv 5) = ABI.nonDupMarker := by decide +kernel

private theorem coll_tokId : accKey (coreState 0) (cv 6) = splTokenProgId := by decide +kernel

private theorem coll_dexMint :
    accKey (coreState 0) (cv 4) = readPubkey (coreState 0) (AccountView.dataPtr (cv 0) + DexOff.quoteMint) := by
  decide +kernel

private theorem coll_dexVault :
    accKey (coreState 0) (cv 5) = readPubkey (coreState 0) (AccountView.dataPtr (cv 0) + DexOff.vaultPda) := by
  decide +kernel

private theorem coll_destNeVault : accKey (coreState 0) (cv 3) ≠ accKey (coreState 0) (cv 5) := by decide +kernel

private theorem coll_capGe :
    (1 : UInt64).toNat ≤ ((coreState 0).readU64 (AccountView.dataPtr (cv 1) + PflOff.capital)).toNat := by
  decide +kernel

private theorem coll_noOvTot :
    (((coreState 0).readU64 (AccountView.dataPtr (cv 1) + PflOff.capital)).toNat - (1 : UInt64).toNat) +
    ((coreState 0).readU64 (AccountView.dataPtr (cv 1) + PflOff.totalLockedMm)).toNat < 2 ^ 64 := by
  decide +kernel

private theorem coll_imOk :
    ((coreState 0).readU64 (AccountView.dataPtr (cv 1) + PflOff.totalIm)).toNat ≤
    (((coreState 0).readU64 (AccountView.dataPtr (cv 1) + PflOff.capital)).toNat - (1 : UInt64).toNat) +
    ((coreState 0).readU64 (AccountView.dataPtr (cv 1) + PflOff.totalLockedMm)).toNat := by
  decide +kernel

private theorem coll_totCapGe :
    (1 : UInt64).toNat ≤ ((coreState 0).readU64 (AccountView.dataPtr (cv 0) + DexOff.totalCapital)).toNat := by
  decide +kernel

private theorem coll_vBalGe :
    (1 : UInt64).toNat ≤ ((coreState 0).readU64 (AccountView.dataPtr (cv 0) + DexOff.vaultBalance)).toNat := by
  decide +kernel

private theorem coll_room : StackRoom (coreState 0) 529 := by decide +kernel

private theorem coll_align : (coreState 0).stackSp.toNat % 8 = 0 := by decide +kernel

private theorem collateral_facts (budget : UInt64) (hb : budget ≤ MAX_TX_DATA_ALLOC) :
    CoreCollateralHyps (coreState budget) ACC_MEM_LO
      (cv 0) (cv 1) (cv 2) (cv 3) (cv 4) (cv 5) (cv 6) (cv 7) 1 ci cp 1 :=
  { spl := spl_facts budget hb, parse := core_parse budget, baseOk := baseline budget,
    pflSpan := coll_pflSpan
    disjDP := coll_disjDP
    disjPV := coll_disjPV
    disjPM := coll_disjPM
    disjPD := coll_disjPD
    disjPT := coll_disjPT
    ixLen := coll_ixLen
    amtLoad := coll_amtLoad
    amtPos := coll_amtPos
    ownerSig := coll_ownerSig
    dexWr := coll_dexWr
    pflWr := coll_pflWr
    dexOwn := coll_dexOwn
    dexLen := coll_dexLen
    dexMagic := coll_dexMagic
    pflOwn := coll_pflOwn
    pflLen := coll_pflLen
    pflMagic := coll_pflMagic
    pflDex := coll_pflDex
    pflOwner := coll_pflOwner
    tokND := coll_tokND
    mintND := coll_mintND
    vaultND := coll_vaultND
    tokId := coll_tokId
    dexMint := coll_dexMint
    dexVault := coll_dexVault
    destNeVault := coll_destNeVault
    capGe := coll_capGe
    noOvTot := coll_noOvTot
    imOk := coll_imOk
    totCapGe := coll_totCapGe
    vBalGe := coll_vBalGe
    room := coll_room
    align := coll_align
  }

private instance (l : Leg) (m : Market) : Decidable (TypedWithdrawOpenMultiLeg.LiveMarginFits l m) := by
  unfold TypedWithdrawOpenMultiLeg.LiveMarginFits
  infer_instance

private theorem leg_zero_value :
    Leg.read (coreState 0) (Core.Kernels.legPtrAt (cv 1).dataPtr 0) =
      { (default : Leg) with
        active := 1
        side := SIDE_LONG
        postOracle := 1
        market := ⟨102, 0, 0, 0⟩
        rawBasis := 1
        cachedMm := 1
        cachedIm := 1
        lastRefreshSlot := 100
        lockedMm := 1 } := by decide +kernel

private theorem market_value : Market.read (coreState 0) (cv 7).dataPtr =
    { (default : Market) with
      magic := MAGIC_MARKET
      dex := ⟨101, 0, 0, 0⟩
      markPrice := 1000000
      lastOracleSlot := 100
      imBps := 10000
      mmBps := 10000
      oiLong := 1
      rawBasisLong := 1
      minMm := 1 } := by decide +kernel

private theorem fresh_facts (budget : UInt64) :
    OpenPortfolioFresh (cv 1).dataPtr cp (cv 7) 1 100 [cv 7] (coreState budget) := by
  constructor
  · decide +kernel
  · rfl
  · rfl
  · simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  · simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  · intro j bound
    have all : ∀ k : Fin 8, SpanValid (Core.Kernels.legPtrAt (cv 1).dataPtr (UInt64.ofNat k.val))
        Leg.size := by decide +kernel
    simpa only [UInt64.ofNat_toNat] using all ⟨j.toNat, bound⟩
  · decide +kernel
  · simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    change (coreState 0).readU8 (cv 7) = ABI.nonDupMarker
    decide +kernel
  · simp only [List.mem_singleton, forall_eq, implies_true]
  · intro j bound
    by_cases zero : j = 0
    · rw [zero]
      right
      right
      refine ⟨cv 7, by simp, ?_⟩
      simp only [core_leg, core_market, core_key, core_owner, core_pk, core_rd64]
      rw [leg_zero_value, market_value]
      decide +kernel
    · left
      have inactive : ∀ k : Fin 7,
          (Leg.read (coreState budget)
            (Core.Kernels.legPtrAt (cv 1).dataPtr (UInt64.ofNat (k.val + 1)))).active = 0 := by
        simp only [core_leg]
        decide +kernel
      have pos : 0 < j.toNat := by
        have ne : j.toNat ≠ 0 := fun eq => zero (UInt64.toNat_inj.mp eq)
        omega
      have eq : j.toNat - 1 + 1 = j.toNat := by omega
      have fact := inactive ⟨j.toNat - 1, by omega⟩
      rw [eq, UInt64.ofNat_toNat] at fact
      exact fact

set_option backward.isDefEq.respectTransparency false in
private theorem callee_state {P u cs : SvmState} (hp : HighEq P) (hu : HighEq u)
    (clock : P.slot = 100) (wire : Wire P u)
    (geom : TrailCpiTransport u ((layout P).call.inv u) views (accKey P a.percProg))
    (priv : cpiPrivilegesValid u.mem ((layout P).call.inv u) = true)
    (bytes : memReadBytes u.mem ((layout P).call.inv u).dataPtr 9 = dataBytes)
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem ((layout P).call.inv u) = some cs) :
    { cs with slot := P.slot } = coreState u.txDataAllocated := by
  have specEq := specs_eq hp hu wire geom priv
  have memEq := image_eq hp hu wire geom priv bytes
  have key : accKey P a.percProg = accKey s0 a.percProg :=
    high_key hp _ (by decide +kernel) (by decide +kernel)
  unfold marshalCpiCalleeState marshalCpiCalleeStateWith at marshal
  split at marshal
  · cases marshal
    change calleeStateOf (marshalCpiCalleeMem (accKey P a.percProg) u.mem ((layout P).call.inv u))
      (cpiCalleeAccSpecs u.mem ((layout P).call.inv u)) (accKey P a.percProg) u.txDataAllocated P.slot =
        calleeStateOf coreImage specs0 (accKey s0 a.percProg) u.txDataAllocated 100
    rw [memEq, specEq, key, clock]
  · cases marshal

private theorem clear_headers (i : Fin 8) :
    Avoids (cv i.val) 88 (fun x =>
      inSpan ((cv 1).dataPtr + PflOff.capital) 8 x ∨
      inSpan ((cv 0).dataPtr + DexOff.totalCapital) 8 x ∨
      inSpan ((cv 0).dataPtr + DexOff.vaultBalance) 8 x ∨
      transferBalanceWrites (cv 5) (cv 3) x) := by
  have sep : ∀ i : Fin 8,
      spansDisjoint (cv i.val) 88 ((cv 1).dataPtr + PflOff.capital) 8 ∧
      spansDisjoint (cv i.val) 88 ((cv 0).dataPtr + DexOff.totalCapital) 8 ∧
      spansDisjoint (cv i.val) 88 ((cv 0).dataPtr + DexOff.vaultBalance) 8 ∧
      spansDisjoint (cv i.val) 88 ((cv 5).dataPtr + 64) 8 ∧
      spansDisjoint (cv i.val) 88 ((cv 3).dataPtr + 64) 8 := by decide +kernel
  obtain ⟨pfl, cap, bal, debit, credit⟩ := sep i
  intro x hx writes
  rcases writes with p | c | b | d | c
  · exact not_inSpan_of_spansDisjoint pfl p hx
  · exact not_inSpan_of_spansDisjoint cap c hx
  · exact not_inSpan_of_spansDisjoint bal b hx
  · exact not_inSpan_of_spansDisjoint debit d hx
  · exact not_inSpan_of_spansDisjoint credit c hx

private theorem core_opcode : (coreState 0).readU8 ci.ptr = IxOp.withdrawCollateral := by decide +kernel

private theorem core_room : StackRoom (coreState 0) 1024 := by decide +kernel

private theorem core_five :
    5 * ((coreState 0).readU64 ((cv 1).dataPtr + PflOff.totalIm)).toNat ≤
      ((coreState 0).readU64 ((cv 1).dataPtr + PflOff.capital)).toNat - (1 : UInt64).toNat +
        ((coreState 0).readU64 ((cv 1).dataPtr + PflOff.totalLockedMm)).toNat := by decide +kernel

set_option backward.isDefEq.respectTransparency false in
private theorem callee_facts {P u cs : SvmState} (hp : HighEq P) (hu : HighEq u)
    (clock : P.slot = 100) (budget : u.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (wire : Wire P u)
    (geom : TrailCpiTransport u ((layout P).call.inv u) views (accKey P a.percProg))
    (priv : cpiPrivilegesValid u.mem ((layout P).call.inv u) = true)
    (bytes : memReadBytes u.mem ((layout P).call.inv u).dataPtr 9 = dataBytes)
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem ((layout P).call.inv u) = some cs) :
    OpenOp7CalleeFacts u ((layout P).call.inv u) 1 { cs with slot := P.slot } := by
  have specEq := specs_eq hp hu wire geom priv
  have state := callee_state hp hu clock wire geom priv bytes marshal
  have valid := marshalCpiCalleeState_valid_input marshal
  have valid' := validSerializedInput_of_mem_eq (s1 := cs) (s2 := { cs with slot := P.slot }) rfl valid
  rw [state, specEq, geom.ixLen] at valid'
  have len := length_eight geom
  have specLen : specs0.length = 8 := rfl
  have count : UInt64.ofNat (8 - 7) = 1 := rfl
  have marketList : calleeMarkets u ((layout P).call.inv u) = [cv 7] := by
    simp only [calleeMarkets, len, calleeView, specEq]
    rfl
  have slot : (coreState u.txDataAllocated).slot = 100 := rfl
  rw [state]
  constructor
  · simp only [calleeView, calleeIx, calleeProgram, specEq, len, geom.ixLen, count]
    exact collateral_facts u.txDataAllocated budget
  · have parsed := valid'.parseIxOnly_valid
    rw [specLen] at parsed
    simp only [calleeView, calleeIx, calleeProgram, specEq, len, geom.ixLen]
    exact parsed
  · simpa only [calleeIx, specEq, geom.ixLen] using
      (show (coreState u.txDataAllocated).readU8 ci.ptr = IxOp.withdrawCollateral from core_opcode)
  · rw [marketList]
    simp only [calleeView, calleeProgram, specEq, len, geom.ixLen, count, slot]
    exact fresh_facts u.txDataAllocated
  · exact core_room
  · simpa only [calleeView, specEq] using
      (show 5 * ((coreState u.txDataAllocated).readU64 ((cv 1).dataPtr + PflOff.totalIm)).toNat ≤
        ((coreState u.txDataAllocated).readU64 ((cv 1).dataPtr + PflOff.capital)).toNat - (1 : UInt64).toNat +
          ((coreState u.txDataAllocated).readU64 ((cv 1).dataPtr + PflOff.totalLockedMm)).toNat from core_five)
  · intro i hi
    have i8 : i < 8 := by omega
    have all : ∀ i : Fin 8, inAccMem (cv i.val) 88 := by decide +kernel
    simpa only [calleeView, specEq] using all ⟨i, i8⟩
  · intro i hi
    have i8 : i < 8 := by omega
    unfold coreOp7Writes
    simpa only [calleeView, specEq] using clear_headers ⟨i, i8⟩

set_option backward.isDefEq.respectTransparency false in
private theorem payment_access {P u : SvmState} (hp : HighEq P) (hu : HighEq u)
    (wire : Wire P u) (geom : TrailCpiTransport u ((layout P).call.inv u) views (accKey P a.percProg))
    (priv : cpiPrivilegesValid u.mem ((layout P).call.inv u) = true) :
    TrailPaymentAccess u ((layout P).call.inv u) := by
  have len := length_eight geom
  have infos : ((layout P).call.inv u).infos = expectedCpiInfosList s0 (layout P).call.infosPtr views :=
    wire.infos.trans (infos_eq hp _)
  refine { seven := ?_, writable := ?_, portfolio := ?_, destination := ?_, vault := ?_ }
  · rw [len]
    decide
  · intro i hi selected
    rcases selected with rfl | rfl | rfl
    · exact (flags hp hu wire geom priv ⟨1, by decide⟩).1
    · exact (flags hp hu wire geom priv ⟨3, by decide⟩).1
    · exact (flags hp hu wire geom priv ⟨5, by decide⟩).1
  all_goals
    simp only [infos, expectedCpiInfosList, List.getElem_cons_succ, List.getElem_cons_zero, expectedCpiInfo]
    decide +kernel

/-- The exact slot-100 fixture supplies every stable linked Core opcode-7 read fact. -/
theorem open_delayed_fixture_core_facts : StableCoreOp7TrailReadFacts s0 a mkts 1 := by
  intro P frame plain step
  have hp := prefix_mem frame
  have hi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have upper := step.2
    have initial : s0.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    omega
  have key : accKey P a.percProg = accKey s0 a.percProg :=
    high_key hp _ (by decide +kernel) (by decide +kernel)
  obtain ⟨memory, stackPtr, state⟩ := plain
  have clock : P.slot = 100 := by
    rw [state]
    rfl
  refine ⟨defaultCpiHandler, ?_, ?_, ?_⟩
  · rw [key, state]
    exact TypedVaultOpenDelayedWitness.open_delayed_fixture_handler
  · rw [state]
    change s0.txDataAllocated ≤ MAX_TX_DATA_ALLOC
    decide +kernel
  · intro u allocated wire inv bytes priv
    have hu := u_mem_eq_s0 frame step wire
    have geom := transport hp hu hi wire
    refine ⟨geom, payment_access hp hu wire geom priv, ?_⟩
    intro cs marshal
    have budget : u.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
      rw [allocated, state]
      change s0.txDataAllocated ≤ MAX_TX_DATA_ALLOC
      decide +kernel
    exact callee_facts hp hu clock budget wire geom priv bytes marshal

private abbrev PaymentTrace (v : SvmState) :=
  ∃ P u, MemStackOr s0 P (Wall a) ∧ Plain s0 P ∧ StackStep s0 P 592 ∧
    u.txDataAllocated = P.txDataAllocated ∧
    memReadBytes u.mem ((layout P).call.inv u).dataPtr 9 = dataBytes ∧
    CpiForwardSpec P u v (layout P).call a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (layout P).entries (layout P).views 1208

set_option backward.isDefEq.respectTransparency false in
private theorem dispatch_payment_trace :
    ∃ v, PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () v ∧ PaymentTrace v := by
  obtain ⟨hdr, layT, nh, h, safe, payout⟩ := open_delayed_fixture_dispatch_inputs
  have room : StackRoom s0 2000 := by decide +kernel
  have PH := open_delayed_fixture_payment
  have C : PayContractTrail a mkts (payoutOfFull a ix s0) s0 := by
    apply payContractTrail_of_core_op7
    rw [payout]
    exact open_delayed_fixture_core_facts
  have pt := payoutOf_toNat_full a ix s0 h
  have lay := layT.toLay
  have qh : QueueHyp a ix s0.slot s0 := by
    constructor
    all_goals intro _
    all_goals decide +kernel
  obtain ⟨v, run, trace⟩ := handleWithdrawVault_full_cps ACC_MEM_LO a mkts ix progId s0 safe hdr
    (room.mono (by omega)) (by decide +kernel) layT nh open_delayed_fixture_fresh h qh
    (P := PaymentTrace) (fun live u hlive pc _ => by
      have hrl : live = payoutOf a ix s0 := UInt64.toNat_inj.mp (hlive.trans pt.symm)
      subst hrl
      have hep : expectedPayoutOf a ix (payoutOf a ix s0) s0 = payoutOfFull a ix s0 := by
        unfold payoutOfFull
        rw [livePayoutOf_eq_payoutOf]
      rw [hep]
      have rpos : payoutOfFull a ix s0 > 0 := by
        rw [payout]
        decide
      obtain ⟨m0, sp0, e0⟩ := pc.plain
      have c1 : u.callerProgramId = s0.callerProgramId := by rw [e0]
      have c2 : u.callerSlotPrivileges = s0.callerSlotPrivileges := by rw [e0]
      have c3 : u.cpiBaselineMem = s0.cpiBaselineMem := by rw [e0]
      have roomU : StackRoom u 1300 := pc.step.room_after (room.mono (by omega))
      have slotsU : ∀ x ∈ WViews a mkts, CallerAccount u x := fun x hx => by
        have := PH.slots x hx
        unfold CallerAccount at this ⊢
        rw [c2]
        exact this
      have bumpEq : u.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump) =
          s0.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump) :=
        CpiBufAuto.readU8_outside_writes pc.frame (inAccMem_sub lay.mV (off := PvOff.pdaBump) (w := 1) (by decide))
          (avBump_wall lay)
      have HU : CpiMemHTrail a mkts (u.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) u := by
        rw [bumpEq]
        exact PH.mems.frame pc.frame pc.plain PH.mem PH.avW
      have sub56 : ∀ P : SvmState, P.stackSp = u.stackSp - 56 → StackStep u P 56 := by
        intro P stack
        have e56 : (56 : UInt64).toNat = 56 := rfl
        have hs : (u.stackSp - 56).toNat = u.stackSp.toNat - 56 :=
          u64_sub_toNat_noWrap (a := u.stackSp) (b := 56) (by
            have h1 := roomU.1
            omega)
        unfold StackStep
        rw [stack, hs]
        have h1 := roomU.1
        omega
      obtain ⟨v, hv, _, _, _, _, _, _, _, trace⟩ := hwCpi_trail_run a mkts (payoutOfFull a ix s0) u rpos PH.hlen
        roomU PH.mem lay.mV slotsU HU (by
          rw [c1]
          exact PH.callerLen) (by
          rw [c3]
          exact PH.noBase) (fun P f pl stack => by
          have f1 : MemStackOr s0 P (Wall a) := (pc.frame.trans f).weaken fun x hx => hx.elim id False.elim
          have st : StackStep s0 P 592 := (pc.step.trans (sub56 P stack)).mono (by omega)
          exact C P f1 (pc.plain.trans pl) st)
      obtain ⟨P, t, frame, plain, stack, allocated, bytes, spec⟩ := trace
      have f1 : MemStackOr s0 P (Wall a) := (pc.frame.trans frame).weaken fun x hx => hx.elim id False.elim
      have st : StackStep s0 P 592 := (pc.step.trans (sub56 P stack)).mono (by omega)
      refine ⟨v, hv, P, t, f1, pc.plain.trans plain, st, allocated, ?_, spec⟩
      simpa only [payout] using bytes)
  exact ⟨v, vault_dispatch_op3_of_handle hdr (by decide +kernel) run, trace⟩

private theorem core_bucket_clear (off : UInt64)
    (bucket : off = DexOff.totalInsurance ∨ off = DexOff.totalBuffer) :
    Avoids ((cv 0).dataPtr + off) 8 (fun x =>
      inSpan ((cv 1).dataPtr + PflOff.capital) 8 x ∨
      inSpan ((cv 0).dataPtr + DexOff.totalCapital) 8 x ∨
      inSpan ((cv 0).dataPtr + DexOff.vaultBalance) 8 x ∨
      transferBalanceWrites (cv 5) (cv 3) x) := by
  have sep : spansDisjoint ((cv 0).dataPtr + off) 8 ((cv 1).dataPtr + PflOff.capital) 8 ∧
      spansDisjoint ((cv 0).dataPtr + off) 8 ((cv 0).dataPtr + DexOff.totalCapital) 8 ∧
      spansDisjoint ((cv 0).dataPtr + off) 8 ((cv 0).dataPtr + DexOff.vaultBalance) 8 ∧
      spansDisjoint ((cv 0).dataPtr + off) 8 ((cv 5).dataPtr + 64) 8 ∧
      spansDisjoint ((cv 0).dataPtr + off) 8 ((cv 3).dataPtr + 64) 8 := by
    rcases bucket with rfl | rfl
    all_goals decide +kernel
  obtain ⟨pfl, cap, bal, debit, credit⟩ := sep
  intro x hx writes
  rcases writes with p | c | b | d | c
  · exact not_inSpan_of_spansDisjoint pfl p hx
  · exact not_inSpan_of_spansDisjoint cap c hx
  · exact not_inSpan_of_spansDisjoint bal b hx
  · exact not_inSpan_of_spansDisjoint debit d hx
  · exact not_inSpan_of_spansDisjoint credit c hx

private theorem core_dex_buckets (budget : UInt64) (hb : budget ≤ MAX_TX_DATA_ALLOC) :
    ∃ t, Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO (coreState budget) = .ok () t ∧
      t.readU64 ((cv 0).dataPtr + DexOff.totalCapital) = 1999 ∧
      t.readU64 ((cv 0).dataPtr + DexOff.totalInsurance) = 0 ∧
      t.readU64 ((cv 0).dataPtr + DexOff.totalBuffer) = 0 := by
  obtain ⟨t, run, _, cap, _, _, _, frame, _⟩ :=
    core_withdraw_open_exists (collateral_facts budget hb) [cv 7] (fresh_facts budget) core_room
  refine ⟨t, run, cap.trans (show (coreState 0).readU64 ((cv 0).dataPtr +
    DexOff.totalCapital) - 1 = 1999 from by decide +kernel), ?_, ?_⟩
  · exact (CpiBufAuto.readU64_outside_writes frame (by decide +kernel)
      (core_bucket_clear _ (Or.inl rfl))).trans
      (show (coreState 0).readU64 ((cv 0).dataPtr + DexOff.totalInsurance) = 0 from by decide +kernel)
  · exact (CpiBufAuto.readU64_outside_writes frame (by decide +kernel)
      (core_bucket_clear _ (Or.inr rfl))).trans
      (show (coreState 0).readU64 ((cv 0).dataPtr + DexOff.totalBuffer) = 0 from by decide +kernel)

set_option backward.isDefEq.respectTransparency false in
private theorem dispatch_dex_buckets {v : SvmState}
    (run : PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () v) :
    v.readU64 (a.dex.dataPtr + DexOff.totalCapital) = 1999 ∧
      v.readU64 (a.dex.dataPtr + DexOff.totalInsurance) = 0 ∧
      v.readU64 (a.dex.dataPtr + DexOff.totalBuffer) = 0 := by
  obtain ⟨v', run', P, u, frame, plain, step, allocated, bytes, spec⟩ := dispatch_payment_trace
  have same : v' = v := by
    rw [run] at run'
    exact (SvmStep.ok.inj run').2.symm
  subst v'
  have hp := prefix_mem frame
  have hu := u_mem_eq_s0 frame step spec.wire
  have hi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have upper := step.2
    have initial : s0.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    omega
  have clock : P.slot = 100 := by
    obtain ⟨_, _, eq⟩ := plain
    rw [eq]
    rfl
  have budget : u.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
    rw [allocated]
    obtain ⟨_, _, eq⟩ := plain
    rw [eq]
    change s0.txDataAllocated ≤ MAX_TX_DATA_ALLOC
    decide +kernel
  have geom := transport hp hu hi spec.wire
  obtain ⟨raw, marshal⟩ := geom.marshal_exists
  have facts := callee_facts hp hu clock budget spec.wire geom spec.ok.privileges bytes marshal
  have state := callee_state hp hu clock spec.wire geom spec.ok.privileges bytes marshal
  obtain ⟨t, dispatch, linked, _, _, _, _, _, _⟩ :=
    linked_core_op7_trail_exists_at_slot defaultCpiHandler geom marshal facts spec.ok.privileges
  obtain ⟨t', dispatch', cap, ins, buf⟩ := core_dex_buckets u.txDataAllocated budget
  have route : TypedChainComposition.route IxOp.withdrawCollateral ACC_MEM_LO =
      Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO := by
    unfold TypedChainComposition.route
    repeat (rw [ite_eq_right (by decide)])
    simp only [beq_self_eq_true, ↓reduceIte]
  have len : 1 ≤ (calleeIx u ((layout P).call.inv u)).len.toNat := by
    change 1 ≤ ((layout P).call.inv u).dataLen.toNat
    rw [geom.ixLen]
    decide
  rw [TypedChainComposition.dispatch_eq_route facts.parsed len, facts.opcode, route, state] at dispatch
  have specs := specs_eq hp hu spec.wire geom spec.ok.privileges
  have count : ((layout P).call.inv u).infos.length = 8 := length_eight geom
  have sameCore : t' = t := by
    rw [dispatch] at dispatch'
    exact (SvmStep.ok.inj dispatch').2.symm
  subst t'
  have handler : P.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey P a.percProg) (coreDispatchAtSlot P.slot) defaultCpiHandler := by
    obtain ⟨_, _, eq⟩ := plain
    have key : accKey P a.percProg = accKey s0 a.percProg :=
      high_key hp _ (by decide +kernel) (by decide +kernel)
    rw [key, clock, eq]
    exact TypedVaultOpenDelayedWitness.open_delayed_fixture_handler
  have proposalEq : proposal (layout P).call u = commitCpiCalleeWritable u.mem ((layout P).call.inv u) t := by
    apply spec.handler_prop
    rw [handler]
    exact linked
  have readback (off : UInt64) (fit : off.toNat + 8 ≤ DexOff.size.toNat) :
      v.readU64 (a.dex.dataPtr + off) = t.readU64 ((cv 0).dataPtr + off) := by
    have writable := (flags hp hu spec.wire geom spec.ok.privileges ⟨0, by decide⟩).1
    have infoLen : (((layout P).call.inv u).infos[0]'(by
        rw [count]
        decide)).dataLen =
        DexOff.size := by
      have infos : ((layout P).call.inv u).infos =
          expectedCpiInfosList s0 (layout P).call.infosPtr views :=
        spec.wire.infos.trans (infos_eq hp _)
      have firstLen (xs : List CpiAccountInfo) (h : 0 < xs.length)
          (eq : xs = expectedCpiInfosList s0 (layout P).call.infosPtr views) :
          (xs[0]'h).dataLen = DexOff.size := by
        subst xs
        change s0.readU64 (a.dex + ABI.accDataLenOffset) = DexOff.size
        decide +kernel
      exact firstLen _ _ infos
    have committed := geom.committed_word (t := t) marshal 0 (by
        rw [count]
        decide)
      writable off (by
        rw [infoLen]
        exact fit)
    have wins : ∀ v ∈ views, AccWindow v := by
      simp only [views, mkts, List.forall_mem_cons, List.mem_nil_iff,
        false_implies, implies_true, and_true]
      decide +kernel
    have unique : (views.map (accKey P)).Nodup := by
      rw [keys_eq hp]
      decide +kernel
    obtain ⟨q, found⟩ := resolve_mem views (layout P).call.infosPtr unique (a := a.dex) (by simp [views])
    have owned : accOwner P a.dex = accKey P a.percProg := by
      change readPubkey P a.dex.ownerPtr = readPubkey P a.percProg.keyPtr
      rw [high_key hp _ (by decide +kernel) (by decide +kernel),
        high_key hp _ (by decide +kernel) (by decide +kernel)]
      decide +kernel
    have length : P.readU64 (a.dex + ABI.accDataLenOffset) = DexOff.size := by
      rw [high_word hp _ (by decide +kernel) (by decide +kernel)]
      decide +kernel
    have result := spec.writeback_view_owned_u64 hi (wins _ (by simp [views]))
      (by decide +kernel) wins
      (i := 0) (w := 1) (sg := 0) (infoPtr := q) (off := off) (by rfl)
      found (by decide) owned (by
        rw [length]
        decide +kernel) (by
        rw [length]
        exact fit)
    rw [proposalEq] at result
    exact result.trans (by
      simpa only [views, List.getElem_cons_zero, calleeView, specs] using committed)
  exact ⟨(readback DexOff.totalCapital (by decide)).trans cap,
    (readback DexOff.totalInsurance (by decide)).trans ins,
    (readback DexOff.totalBuffer (by decide)).trans buf⟩

/-- Production opcode 3 pays exactly one token and burns the matured open-leg withdrawal share. -/
theorem open_delayed_vault_dispatch_op3_witness :
    ∃ v, PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () v ∧
      WithdrawPostFull a ix s0 v
        (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s0 (WViews a mkts) x) ∧
      payoutOfFull a ix s0 = 1 ∧
      s0.readU64 (a.dex.dataPtr + DexOff.totalCapital) +
        s0.readU64 (a.dex.dataPtr + DexOff.totalInsurance) +
        s0.readU64 (a.dex.dataPtr + DexOff.totalBuffer) = splBalance s0 a.dexVault ∧
      v.readU64 (a.dex.dataPtr + DexOff.totalCapital) = 1999 ∧
      v.readU64 (a.dex.dataPtr + DexOff.totalInsurance) = 0 ∧
      v.readU64 (a.dex.dataPtr + DexOff.totalBuffer) = 0 ∧
      v.readU64 (a.dex.dataPtr + DexOff.totalCapital) +
        v.readU64 (a.dex.dataPtr + DexOff.totalInsurance) +
        v.readU64 (a.dex.dataPtr + DexOff.totalBuffer) = splBalance v a.dexVault ∧
      v.readU64 (a.vault.dataPtr + PvOff.totalShares) = 1999 ∧
      v.readU64 (a.receipt.dataPtr + PvRecOff.shares) = 99 ∧
      v.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) = 0 ∧
      v.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) = 0 ∧
      splBalance v a.destTok = 101 ∧ splBalance v a.dexVault = 1999 ∧
      s0.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots) = 10 ∧
      0 < s0.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots) ∧
      s0.slot = 100 ∧ 0 < s0.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) ∧
      (Leg.read s0 (a.vaultPfl.dataPtr + PflOff.headerSize)).active = 1 ∧
      (Leg.read s0 (a.vaultPfl.dataPtr + PflOff.headerSize)).side = SIDE_LONG ∧
      FiveImGateWords v.readU64 a.vaultPfl.dataPtr := by
  obtain ⟨hdr, lay, nav, shares, safe, payout⟩ := open_delayed_fixture_dispatch_inputs
  have core : StableCoreOp7TrailReadFacts s0 a mkts (payoutOfFull a ix s0) := by
    rw [payout]
    exact open_delayed_fixture_core_facts
  obtain ⟨v, run, post, _, cleared⟩ := vault_withdraw_delayed_of_core_op7 ACC_MEM_LO a mkts ix progId s0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    safe hdr (by decide +kernel) (by decide +kernel) lay nav open_delayed_fixture_fresh shares
    open_delayed_fixture_balances (fun _ => open_delayed_fixture_payment) (fun _ => core) (by decide +kernel)
  have clear := (cleared (by decide +kernel)).2
  have buckets := dispatch_dex_buckets run
  have dexBalance : splBalance v a.dexVault = 1999 :=
    post.2.2.2.2.2.1.trans (by decide +kernel)
  have conserved : v.readU64 (a.dex.dataPtr + DexOff.totalCapital) +
      v.readU64 (a.dex.dataPtr + DexOff.totalInsurance) +
      v.readU64 (a.dex.dataPtr + DexOff.totalBuffer) = splBalance v a.dexVault := by
    rw [buckets.1, buckets.2.1, buckets.2.2, dexBalance]
    rfl
  refine ⟨v, run, post, payout, by decide +kernel, buckets.1, buckets.2.1, buckets.2.2, conserved,
    ?_, ?_, clear.1, ?_, ?_, ?_, by decide +kernel,
    by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · exact post.2.1.trans (by decide +kernel)
  · exact (post.2.2.2.1.1.1 (by decide +kernel)).trans (by decide +kernel)
  · exact post.2.2.1.trans (by decide +kernel)
  · exact post.2.2.2.2.1.trans (by decide +kernel)
  · exact post.2.2.2.2.2.1.trans (by decide +kernel)
  · have positive : 0 < (payoutOfFull a ix s0).toNat := by
      rw [payout]
      decide
    exact (post.2.2.2.2.2.2.2.2 positive).2

end Percolator.Verify.TypedVaultOpenDelayedFinal

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultOpenDelayedFinal."
