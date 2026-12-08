/-
  Percolator.Verify.ProofA_ExactRules — Proof A ("Every instruction does exactly what the rulebook says",
  `/tmp/perc.md` §2.1 & §3) directly against compiled `Percolator.Program` (`K_SCALE = 10_000`, Issue `#20`),
  reusing `T5OracleAuth`, `T10Rounding`, `T7BlackoutAndT8AmmEdge`, `KernelSpecs`, `ChainPnlSolvent`,
  `KeeperTraceAlgebra`, and `Spec`.
  EVERY rule is stated directly on `(c, commitTx c …)` over the instruction's own accounts `metas[j]`
  and instruction bytes `ix`, with ZERO vacuous hypotheses and ZERO unconstrained existentials.
  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import LeanSVM.Verify
import Percolator.Verify.Spec
import Percolator.Verify.KernelSpecs
import Percolator.Verify.T5OracleAuth
import Percolator.Verify.T10Rounding
import Percolator.Verify.T7BlackoutAndT8AmmEdge
import Percolator.Verify.ChainPnlSolvent
import Percolator.Verify.KeeperTraceAlgebra

namespace Percolator.Verify.ProofA_ExactRules

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs

/-! ## Section 0: Shared Helpers & Local Peel Tactics -/

private theorem if_sol_false {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    {s s' : SvmState} {r : α} (hc : ¬ c) (h : (if c then a else b) s = .ok r s') :
    b s = .ok r s' := by
  by_cases h' : c
  · exact absurd h' hc
  · simp only [h', ↓reduceIte] at h; exact h

private theorem pubkeyCopy_stackSp {dst src : Ptr} {s s' : SvmState} (h : pubkeyCopy dst src s = .ok () s') :
    s'.stackSp = s.stackSp := by
  unfold pubkeyCopy at h
  rcases (bind_ok_iff ..).mp h with ⟨_, _, hl0, k0⟩; rcases (rawLoadU64_ok_iff ..).mp hl0 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp k0 with ⟨_, s1, hs1, k1⟩; rw [rawStoreU64_ok_iff] at hs1
  rcases (bind_ok_iff ..).mp k1 with ⟨_, _, hl1, k2⟩; rcases (rawLoadU64_ok_iff ..).mp hl1 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp k2 with ⟨_, s2, hs2, k3⟩; rw [rawStoreU64_ok_iff] at hs2
  rcases (bind_ok_iff ..).mp k3 with ⟨_, _, hl2, k4⟩; rcases (rawLoadU64_ok_iff ..).mp hl2 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp k4 with ⟨_, s3, hs3, k5⟩; rw [rawStoreU64_ok_iff] at hs3
  rcases (bind_ok_iff ..).mp k5 with ⟨_, _, hl3, k6⟩; rcases (rawLoadU64_ok_iff ..).mp hl3 with ⟨rfl, rfl⟩
  rw [rawStoreU64_ok_iff] at k6; subst k6 hs3 hs2 hs1; rfl

private theorem ite_sol_cases {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    {s s' : SvmState} {r : α} (h : (if c then a else b) s = .ok r s') :
    a s = .ok r s' ∨ b s = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact Or.inl h
  · simp only [hc, ↓reduceIte] at h; exact Or.inr h

private theorem ite_sol_cases_iff {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    {s s' : SvmState} {r : α} (h : (if c then a else b) s = .ok r s') :
    (c ∧ a s = .ok r s') ∨ (¬ c ∧ b s = .ok r s') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact Or.inl ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h; exact Or.inr ⟨hc, h⟩

private theorem if_unit2_jp_elim {α : Type} {c : Prop} [Decidable c] {a : SolanaM Unit} {k : Unit → SolanaM α}
    {r : α} {s s' : SvmState} (h : (if c then (a >>= k) else k ()) s = .ok r s') :
    ∃ s1, ((c ∧ a s = .ok () s1) ∨ (¬ c ∧ s1 = s)) ∧ k () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨⟨⟩, s1, ha, hk⟩; exact ⟨s1, Or.inl ⟨hc, ha⟩, hk⟩
  · simp only [hc, ↓reduceIte] at h
    exact ⟨s, Or.inr ⟨hc, rfl⟩, h⟩

private theorem bind_storeU64_ok {α : Type} {p off v : UInt64} {k : Unit → SolanaM α} {r : α} {s s' : SvmState}
    (h : (storeU64 p off v >>= k) s = .ok r s') : k () (s.writeU64 (p + off) v) = .ok r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h1, h2⟩; rw [storeU64_ok_iff] at h1; subst s1; exact h2

local macro "stepPure " h:ident m:term : tactic => `(tactic| rcases bind_pureM_ok $m $h with ⟨_, _, $h⟩)
local macro "stepReq " h:ident : tactic => `(tactic| have ⟨_, $h⟩ := bind_require_ok $h)
local macro "stepLoad64 " h:ident : tactic => `(tactic| have $h := bind_loadU64_ok $h)
local macro "stepStore64 " h:ident : tactic => `(tactic| have $h := bind_storeU64_ok $h)

private theorem ptr_add_nat {b : UInt64} (c : UInt64) (n : Nat) (h : b.toNat + n < 2 ^ 64) (hc : c.toNat = n) :
    (b + c).toNat = b.toNat + n := by rw [u64_add_toNat_noWrap (by omega), hc]

private theorem readU64_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hAg : ∀ x, inSpanNat p 8 x → s1.mem x = s2.mem x) : s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_memEqRange hNW fun x hx =>
    hAg x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)

private theorem readU32_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 4 ≤ 2 ^ 64) (hAg : ∀ x, inSpanNat p 4 x → s1.mem x = s2.mem x) : s1.readU32 p = s2.readU32 p :=
  readU32_eq_of_memEqRange hNW fun x hx =>
    hAg x (by unfold inSpan at hx; unfold inSpanNat; have : (4 : UInt64).toNat = 4 := rfl; omega)

private theorem nonDup_of_requireNonDup {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hNd : Program.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (serializeTx c metas signers ix progId) = .ok () (serializeTx c metas signers ix progId)) :
    ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false :=
  nonDup_of_marker_on_validInput (hB.valid_input progId) (by rw [txAccSpecs_length]; exact hj)
    ((prog_requireNonDup_ok_iff _ _ _).mp hNd).1

private theorem readPubkey_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 32 ≤ 2 ^ 64) (hAg : ∀ x, inSpanNat p 32 x → s1.mem x = s2.mem x) : readPubkey s1 p = readPubkey s2 p := by
  have h0 : s1.readU64 p = s2.readU64 p := readU64_eq_of_mem_agree (by omega) fun x hx => hAg x (by unfold inSpanNat at hx ⊢; omega)
  have h8 : ∀ off : UInt64, off.toNat + 8 ≤ 32 → s1.readU64 (p + off) = s2.readU64 (p + off) := fun off ho =>
    readU64_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx =>
      hAg x (by unfold inSpanNat at hx ⊢; rw [u64_add_toNat_noWrap (by omega)] at hx; omega)
  unfold readPubkey; rw [h0, h8 8 (by decide), h8 16 (by decide), h8 24 (by decide)]

private theorem slot_rdU64 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {a : ChainAcct} (ha : c.accts (metas[j]'hj).key = some a) (off : UInt64) (ho : off.toNat + 8 ≤ a.data.size) :
    (serializeTx c metas signers ix progId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
      byteArrayReadU64 a.data off.toNat := by
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [ha]
  have hR := serializeTx_slot_readU64 c metas signers ix progId hB hj hnd off.toNat (by rw [hOr]; exact ho)
  rw [hOr, UInt64.ofNat_toNat] at hR; exact hR

private theorem ixPtr_bounds {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) :
    ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat ∧
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + ix.size + 32 < 2 ^ 64 := by
  have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := (hB.valid_input progId).accPtr_toNat (Nat.le_refl _)
  have hno := hB.2.2; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hP8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := by rw [u64_add_toNat_noWrap (by rw [hAft, h8]; omega), hAft, h8]
  exact ⟨by rw [hP8]; omega, by rw [hP8]; omega⟩

private theorem accPtr_le_mono_of_valid {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) {i j : Nat} (hij : i ≤ j) (hj : j < accs.length) :
    (accPtr input accs i).toNat ≤ (accPtr input accs j).toNat := by
  rw [hv.accPtr_toNat (Nat.le_of_lt (Nat.lt_of_le_of_lt hij hj)), hv.accPtr_toNat (Nat.le_of_lt hj)]
  have := accOffsetNat_mono hij (Nat.le_of_lt hj)
  omega

private theorem serializeTx_ix_readU64 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (off : Nat) (hfit : off + 8 ≤ ix.size) :
    (serializeTx c metas signers ix progId).readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off) =
      byteArrayReadU64 ix off := by
  have hB8 : ∀ k : Nat, k < 8 →
      (serializeTx c metas signers ix progId).mem
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off + UInt64.ofNat k) =
      byteArrayRead ix (off + k) := fun k hk => by
    have hEq : afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off + UInt64.ofNat k =
        afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat (off + k) := by
      rw [u64_add_assoc, UInt64.ofNat_add]
    rw [hEq]
    exact serializeTx_ix_byte c metas signers ix progId hB.2.2 (i := off + k) (by omega)
  have hB4 : ∀ k : Nat, k < 4 →
      (serializeTx c metas signers ix progId).mem
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off + 4 + UInt64.ofNat k) =
      byteArrayRead ix (off + 4 + k) := fun k hk => by
    have hEq : afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off + 4 + UInt64.ofNat k =
        afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat (off + 4 + k) := by
      rw [show (4 : UInt64) = UInt64.ofNat 4 from rfl, u64_add_assoc, u64_add_assoc,
          ← UInt64.ofNat_add, ← UInt64.ofNat_add, Nat.add_assoc]
    rw [hEq]
    exact serializeTx_ix_byte c metas signers ix progId hB.2.2 (i := off + 4 + k) (by omega)
  unfold SvmState.readU64 SvmState.readU32 byteArrayReadU64 byteArrayReadU32
  have h0 := hB8 0 (by decide); rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
  have h1 := hB8 1 (by decide); change _ = _ at h1
  have h2 := hB8 2 (by decide); change _ = _ at h2
  have h3 := hB8 3 (by decide); change _ = _ at h3
  have h4 := hB4 0 (by decide); rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h4
  have h5 := hB4 1 (by decide); change _ = _ at h5
  have h6 := hB4 2 (by decide); change _ = _ at h6
  have h7 := hB4 3 (by decide); change _ = _ at h7
  have hN1 : UInt64.ofNat 1 = 1 := rfl
  have hN2 : UInt64.ofNat 2 = 2 := rfl
  have hN3 : UInt64.ofNat 3 = 3 := rfl
  rw [hN1] at h1 h5; rw [hN2] at h2 h6; rw [hN3] at h3 h7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]; rfl

private theorem serializeTx_nonDup_end_le_afterAccsPtr
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let specs := txAccSpecs c metas signers
    let p := accPtr ACC_MEM_LO specs j
    p.toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat + 8 ≤
      (afterAccsPtr ACC_MEM_LO specs).toNat := by
  intro specs p
  have hv := serializeTx_valid_input_of_bounds c metas signers ix progId hB
  have hj' : j < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hj
  have hp : p.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) j := by
    dsimp only [p, specs]; exact hv.accPtr_toNat (Nat.le_of_lt hj')
  have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
    unfold afterAccsPtr; exact hv.accPtr_toNat (Nat.le_refl _)
  have hTot := accOffsetNat_add_stride_le_total hj'
  have hS := hv.slotsValid j hj'; unfold ValidAccSlot at hS; simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hS
  have hStr : ((txAccSpecs c metas signers)[j]'hj').stride =
      (((txAccSpecs c metas signers)[j]'hj').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [hnd]
  have hBnd := accStride_bounds ((txAccSpecs c metas signers)[j]'hj').dataLen hS.2.2.2.2.2.2.2.2
  rw [← hStr] at hBnd
  have hF := txAccSpecs_nonDup_fields c metas signers hj hnd
  have hSz := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hDN : ((txAccSpecs c metas signers)[j]'hj').dataLen.toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [hF.2.2.2.2.2.2, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  dsimp only [specs]; omega

private theorem findLegLoop_dec (idx : UInt64) (hge : ¬ idx >= MAX_LEGS) :
    (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat := by
  have hlt : idx.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun hle => hge (UInt64.le_iff_toNat_le.mpr hle))
  have h1 : (1 : UInt64).toNat = 1 := rfl; have hmax : MAX_LEGS.toNat = 8 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]; omega

private theorem findLegLoop_found_active (pflData mid idx : UInt64) {r : UInt64} {s s' : SvmState}
    (h : Program.findLegLoop pflData mid idx s = .ok r s') (hr : r.toNat < MAX_LEGS.toNat) :
    s' = s ∧
    s.readU8 (Program.legPtrAt pflData r + LegOff.active) ≠ 0 ∧
    s.readU64 (Program.legPtrAt pflData r + LegOff.marketId) = mid := by
  unfold Program.findLegLoop at h
  by_cases hge : idx >= MAX_LEGS
  · simp only [hge, ↓reduceDIte, pure_ok_iff] at h; rcases h with ⟨rfl, _⟩
    exact absurd hr (by decide)
  · simp only [hge, ↓reduceDIte] at h
    rcases bind_pureM_ok (PureM.loadU8 _ _) h with ⟨act, hAct, h⟩
    have hActEq : act = s.readU8 (Program.legPtrAt pflData idx + LegOff.active) := (do_readU8_ok hAct).1
    subst hActEq
    by_cases hAct0 : (s.readU8 (Program.legPtrAt pflData idx + LegOff.active) != 0) = true
    · simp only [hAct0, ↓reduceIte] at h
      rcases bind_pureM_ok (PureM.loadU64 _ _) h with ⟨lmid, hMid, h⟩
      have hMidEq : lmid = s.readU64 (Program.legPtrAt pflData idx + LegOff.marketId) := (do_readU64_ok hMid).1
      subst hMidEq
      by_cases hMeq : (s.readU64 (Program.legPtrAt pflData idx + LegOff.marketId) == mid) = true
      · simp only [hMeq, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨rfl, hs'⟩; subst s'
        exact ⟨rfl, bne_iff_ne.mp hAct0, beq_iff_eq.mp hMeq⟩
      · simp only [hMeq, Bool.false_eq_true, ↓reduceIte] at h
        exact findLegLoop_found_active pflData mid (idx + 1) h hr
    · simp only [hAct0, Bool.false_eq_true, ↓reduceIte] at h
      exact findLegLoop_found_active pflData mid (idx + 1) h hr
termination_by (MAX_LEGS - idx).toNat
decreasing_by all_goals exact findLegLoop_dec idx hge

private theorem slot_leg_active_and_market
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId mKey : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {p : ChainAcct} (hp : c.accts (metas[j]'hj).key = some p) (hpSz : p.data.size = PflOff.size.toNat)
    {slotIdx : UInt64} (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)))
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hActPre : (serializeTx c metas signers ix progId).readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) slotIdx + LegOff.active) ≠ 0)
    (hMktPre : readPubkey (serializeTx c metas signers ix progId) (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) slotIdx + LegOff.market) = mKey) :
    acctLegActive p slotIdx.toNat ≠ 0 ∧ acctLegMarket p slotIdx.toNat = mKey := by
  have hOr : c.acctOrEmpty (metas[j]'hj).key = p := by unfold Chain.acctOrEmpty; rw [hp]
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
  have h976 : PflOff.size.toNat = 976 := rfl; have hMax : MAX_LEGS.toNat = 8 := rfl
  have hDataSize : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + 976 < 2 ^ 64 := by
    have := hfV.2; rw [h976] at this; exact this
  have hOffBase : (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) slotIdx).toNat =
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + (PflOff.headerSize.toNat + slotIdx.toNat * PflOff.legStride.toNat) := by
    have hMul : (slotIdx * PflOff.legStride).toNat = slotIdx.toNat * 104 := by rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
    have hAdd : (PflOff.headerSize + slotIdx * PflOff.legStride).toNat = 144 + slotIdx.toNat * 104 := by
      rw [u64_add_toNat_noWrap (by rw [h144, hMul]; omega), h144, hMul]
    unfold Program.legPtrAt; rw [u64_add_assoc, u64_add_toNat_noWrap (by rw [hAdd]; omega), hAdd, h144, h104]
  have hAct : acctLegActive p slotIdx.toNat ≠ 0 := by
    have hAct0 : LegOff.active.toNat = 0 := rfl
    have hSlotLt8 : slotIdx.toNat < 8 := by rw [← hMax]; exact hSlotLt
    have hR := serializeTx_slot_readU8 c metas signers ix progId hB hj hnd (off := legOffNat slotIdx.toNat + LegOff.active.toNat)
      (by rw [hOr, hpSz]; unfold legOffNat; rw [h144, h104, h976, hAct0]; omega)
    rw [hOr] at hR; unfold acctLegActive
    have hPtr : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat (legOffNat slotIdx.toNat + LegOff.active.toNat) =
        Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) slotIdx + LegOff.active := by
      apply UInt64.toNat_inj.mp
      have hL := (hLpV.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).1
      unfold legOffNat
      rw [u64_add_ofNat_toNat_noWrap (by rw [h144, h104, hAct0]; omega), hL, hOffBase, h144, h104, hAct0]
      omega
    rw [← hPtr] at hActPre; rw [hR] at hActPre; exact hActPre
  have hMkt : acctLegMarket p slotIdx.toNat = mKey := by
    have hMkt16 : LegOff.market.toNat = 16 := rfl
    have hSlotLt8 : slotIdx.toNat < 8 := by rw [← hMax]; exact hSlotLt
    have hR := serializeTx_slot_readPubkey c metas signers ix progId hB hj hnd (off := legOffNat slotIdx.toNat + LegOff.market.toNat)
      (by rw [hOr, hpSz]; unfold legOffNat; rw [h144, h104, h976, hMkt16]; omega)
    rw [hOr] at hR; unfold acctLegMarket
    have hPtr : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat (legOffNat slotIdx.toNat + LegOff.market.toNat) =
        Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) slotIdx + LegOff.market := by
      apply UInt64.toNat_inj.mp
      have hL := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).1
      unfold legOffNat
      rw [u64_add_ofNat_toNat_noWrap (by rw [h144, h104, hMkt16]; omega), hL, hOffBase, h144, h104, hMkt16]
      omega
    rw [← hPtr, hR] at hMktPre; exact hMktPre
  exact ⟨hAct, hMkt⟩

private theorem serializeTx_ix_readU8 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (off : Nat) (hfit : off < ix.size) :
    (serializeTx c metas signers ix progId).readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off) =
      byteArrayRead ix off :=
  serializeTx_ix_byte c metas signers ix progId hB.2.2 (i := off) hfit

private theorem slot_dataPtr_disjoint
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {li lj : UInt64}
    (hli : li.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size)
    (hlj : lj.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) li
                  (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) lj := by
  have hv := hB.valid_input progId
  have hLen : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have ⟨hD, _, _⟩ := hv.data_disjoint (hLen ▸ hi) (hLen ▸ hj) hne hndi hndj
  have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hAdd : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hDi : ((txAccSpecs c metas signers)[i]'(hLen ▸ hi)).dataLen.toNat = (c.acctOrEmpty (metas[i]'hi).key).data.size := by
    have hIi := serializeTx_slot_info c metas signers ix progId hB hi hndi
    have hFi := txAccSpecs_nonDup_fields c metas signers hi hndi
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    rw [hFi.2.2.2.2.2.2, UInt64.toNat_ofNat_of_lt' (by have := hIi.2.1; omega)]
  have hDj : ((txAccSpecs c metas signers)[j]'(hLen ▸ hj)).dataLen.toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    have hIj := serializeTx_slot_info c metas signers ix progId hB hj hndj
    have hFj := txAccSpecs_nonDup_fields c metas signers hj hndj
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    rw [hFj.2.2.2.2.2.2, UInt64.toNat_ofNat_of_lt' (by have := hIj.2.1; omega)]
  have hSi := hv.slotsValid i (hLen ▸ hi); unfold ValidAccSlot at hSi; simp only [hndi, Bool.false_eq_true, ↓reduceIte] at hSi
  have hSj := hv.slotsValid j (hLen ▸ hj); unfold ValidAccSlot at hSj; simp only [hndj, Bool.false_eq_true, ↓reduceIte] at hSj
  have hAddI : (((txAccSpecs c metas signers)[i]'(hLen ▸ hi)).dataLen + ABI.maxPermittedDataIncrease).toNat =
      (c.acctOrEmpty (metas[i]'hi).key).data.size + 10240 := by
    rw [u64_add_toNat_noWrap (by rw [hDi, h10k]; have h := hSi.2.2.2.2.2.2.2.2; omega), hDi, h10k]
  have hAddJ : (((txAccSpecs c metas signers)[j]'(hLen ▸ hj)).dataLen + ABI.maxPermittedDataIncrease).toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 := by
    rw [u64_add_toNat_noWrap (by rw [hDj, h10k]; have h := hSj.2.2.2.2.2.2.2.2; omega), hDj, h10k]
  unfold spansDisjoint at hD ⊢; rw [hAddI, hAddJ] at hD; omega

private theorem slot_hdr_disj_dataPtr
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {lj : UInt64} (hlj : lj.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size)
    {x : UInt64}
    (hxLo : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat ≤ x.toNat)
    (hxHi : x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)).toNat) :
    ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) lj x := by
  by_cases hij : i = j
  · subst hij; intro hin; unfold inSpan at hin; omega
  · have hv := hB.valid_input progId
    have hLen : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
    have hDisjS := hv.slots_disjoint (hLen ▸ hi) (hLen ▸ hj) hij
    have hIi := serializeTx_slot_info c metas signers ix progId hB hi hndi
    have hIj := serializeTx_slot_info c metas signers ix progId hB hj hndj
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have hPi : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 :=
      ptr_add_nat ABI.accDataOffset 88 (by have := hIi.2.1; omega) h88
    have hPj : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 :=
      ptr_add_nat ABI.accDataOffset 88 (by have := hIj.2.1; omega) h88
    have hStrGeI : 88 ≤ ((txAccSpecs c metas signers)[i]'(hLen ▸ hi)).stride.toNat := by
      have hS := hv.slotsValid i (hLen ▸ hi); unfold ValidAccSlot at hS; simp only [hndi, Bool.false_eq_true, ↓reduceIte] at hS
      have hBnd := accStride_bounds ((txAccSpecs c metas signers)[i]'(hLen ▸ hi)).dataLen hS.2.2.2.2.2.2.2.2
      have hEq : ((txAccSpecs c metas signers)[i]'(hLen ▸ hi)).stride =
          (((txAccSpecs c metas signers)[i]'(hLen ▸ hi)).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        unfold SerializedAccSpec.stride; simp [hndi]
      rw [hEq]; omega
    have hStrGeJ : 88 + lj.toNat ≤ ((txAccSpecs c metas signers)[j]'(hLen ▸ hj)).stride.toNat := by
      have hS := hv.slotsValid j (hLen ▸ hj); unfold ValidAccSlot at hS; simp only [hndj, Bool.false_eq_true, ↓reduceIte] at hS
      have hBnd := accStride_bounds ((txAccSpecs c metas signers)[j]'(hLen ▸ hj)).dataLen hS.2.2.2.2.2.2.2.2
      have hEq : ((txAccSpecs c metas signers)[j]'(hLen ▸ hj)).stride =
          (((txAccSpecs c metas signers)[j]'(hLen ▸ hj)).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        unfold SerializedAccSpec.stride; simp [hndj]
      have hDj : ((txAccSpecs c metas signers)[j]'(hLen ▸ hj)).dataLen.toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := by
        have hFj := txAccSpecs_nonDup_fields c metas signers hj hndj
        have hSz64 : UInt64.size = 2 ^ 64 := rfl
        rw [hFj.2.2.2.2.2.2, UInt64.toNat_ofNat_of_lt' (by have := hIj.2.1; omega)]
      have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      rw [hEq]; omega
    intro hin; unfold inSpan at hin; unfold spansDisjoint at hDisjS; rw [hPi] at hxHi; rw [hPj] at hin; omega

private theorem readChainAcct_live_pres_of_hdr_agree
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {a1 : ChainAcct} (ha1 : c.accts (metas[j]'hj).key = some a1)
    {sPost : SvmState} {len : UInt64} (hLenEq : a1.data.size = len.toNat)
    (hHdr : ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    let a2 := readChainAcctFromSlot sPost (metas[j]'hj).key p (c.acctOrEmpty (metas[j]'hj).key).executable
    a2.owner = a1.owner ∧ a2.data.size = len.toNat ∧
    (sPost.readU64 (p + ABI.accDataLenOffset)).toNat = len.toNat ∧
    (AccountView.dataPtr p).toNat + len.toNat < 2 ^ 64 := by
  intro p a2
  dsimp only [p] at *
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a1 := by unfold Chain.acctOrEmpty; rw [ha1]
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hDP : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 :=
    ptr_add_nat ABI.accDataOffset 88 (by have := hI.2.1; rw [hOr, hLenEq] at this; omega) h88
  have hP40 : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
    ptr_add_nat ABI.accOwnerOffset 40 (by have := hI.2.1; rw [hOr, hLenEq] at this; omega) rfl
  have hP80 : ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + ABI.accDataLenOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
    ptr_add_nat ABI.accDataLenOffset 80 (by have := hI.2.1; rw [hOr, hLenEq] at this; omega) rfl
  have hOwn : a2.owner = a1.owner := by
    change readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = a1.owner
    rw [readPubkey_eq_of_mem_agree (s2 := serializeTx c metas signers ix progId)
        (by rw [hP40]; have := hI.2.1; rw [hOr, hLenEq] at this; omega)
        (fun x hx => hHdr x (by unfold inSpanNat at hx; rw [hP40] at hx; omega)
          (by unfold inSpanNat at hx; rw [hP40] at hx; rw [hDP]; omega)),
      hI.2.2.2.2.1, hOr]
  have hDLen : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat len.toNat := by
    rw [readU64_eq_of_mem_agree (s2 := serializeTx c metas signers ix progId)
        (by rw [hP80]; have := hI.2.1; rw [hOr, hLenEq] at this; omega)
        (fun x hx => hHdr x (by unfold inSpanNat at hx; rw [hP80] at hx; omega)
          (by unfold inSpanNat at hx; rw [hP80] at hx; rw [hDP]; omega)),
      hI.2.2.2.2.2.2.1, hOr, hLenEq]
  have hDLenNat : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat = len.toNat := by
    rw [hDLen, UInt64.toNat_ofNat_of_lt' len.toNat_lt]
  have hSz2 : a2.data.size = len.toNat := by dsimp only [a2]; rw [readChainAcctFromSlot_size, hDLenNat]
  have hDPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + len.toNat < 2 ^ 64 := by
    have := hI.2.1; rw [hOr, hLenEq] at this; rw [hDP]; omega
  exact ⟨hOwn, hSz2, hDLenNat, hDPNW⟩

private theorem settleRefreshFootprint_sub
    {dData mData fData slotIdx : Ptr} {ab : Bool} {x : UInt64}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hF : SettleRefreshFootprint dData mData fData slotIdx ab x) :
    inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x := by
  rcases hF with h | h | h | h | h | h | h | h | h | ⟨_, h | h | h | h⟩ | (h | h | h | h | h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inr (hf.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inr (hf.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inr (hf.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inr (hf.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inr (legPtrAt_inSpan_pfl hf hIdx h))

private theorem settleRefresh_preserves_outside_data4
    {dData mData fData slotIdx curSlot sf : UInt64} {ab : Bool} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hSet : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot ab s = .ok sf s') :
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan dData DexOff.size x → ¬ inSpan mData MktOff.size x → ¬ inSpan fData PflOff.size x → s'.mem x = s.mem x) ∧
    s'.readU32 dData = s.readU32 dData ∧
    s'.readU32 mData = s.readU32 mData ∧
    s'.readU32 fData = s.readU32 fData ∧
    s'.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ∧
    s'.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) := by
  have ⟨hFr, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf ab s s' hd hm hf hIdx hDM hDF hMF hSp hSet
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hInFp : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → MemStackOr (SettleRefreshFootprint dData mData fData slotIdx ab) x →
      inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x := by
    intro x hx hm'; rcases hm' with hSt | hF
    · exact absurd hSt (by omega)
    · exact settleRefreshFootprint_sub hd hm hf hIdx hF
  have hOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan dData DexOff.size x → ¬ inSpan mData MktOff.size x → ¬ inSpan fData PflOff.size x → s'.mem x = s.mem x :=
    fun x hx hd' hm' hf' => hFr x fun hc => (hInFp x hx hc).elim hd' (fun hm'' => hm''.elim hm' hf')
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hDisj : ∀ {a la b lb x : UInt64}, spansDisjoint a la b lb → inSpan a la x → inSpan b lb x → False := by
    intro a la b lb x h ha hb; unfold spansDisjoint inSpan at *; omega
  have hNotFpM0 : ∀ x, inSpan (mData + 0) 4 x → ¬ MemStackOr (SettleRefreshFootprint dData mData fData slotIdx ab) x := fun x hx hm' => by
    have hMx := hm.inSpan_sub (off := 0) (w := 4) (by decide) hx
    rcases hm' with hSt | hF
    · have := hm.1; unfold inSpan at hMx; omega
    · rcases hF with h | h | h | h | h | h | h | h | h | ⟨_, h | h | h | h⟩ | (h | h | h | h | h)
      · exact hDisj hDM (hd.inSpan_sub (by decide) h) hMx
      · exact spanValid_field_disj hm (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx h
      · exact hDisj hDM (hd.inSpan_sub (by decide) h) hMx
      · exact hDisj hDM (hd.inSpan_sub (by decide) h) hMx
      · exact spanValid_field_disj hm (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx h
      · exact hDisj hDM (hd.inSpan_sub (by decide) h) hMx
      · exact spanValid_field_disj hm (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx h
      · exact hDisj hMF hMx (hf.inSpan_sub (by decide) h)
      · exact hDisj hMF hMx (hf.inSpan_sub (by decide) h)
      · exact hDisj hMF hMx (hf.inSpan_sub (by decide) h)
      · exact hDisj hMF hMx (hf.inSpan_sub (by decide) h)
      · exact hDisj hMF hMx (legPtrAt_inSpan_pfl hf hIdx h)
  have hNotFpD0 : ∀ x, inSpan (dData + 0) 4 x → ¬ MemStackOr (SettleRefreshFootprint dData mData fData slotIdx ab) x := fun x hx hm' => by
    have hDx := hd.inSpan_sub (off := 0) (w := 4) (by decide) hx
    rcases hm' with hSt | hF
    · have := hd.1; unfold inSpan at hDx; omega
    · rcases hF with h | h | h | h | h | h | h | h | h | ⟨_, h | h | h | h⟩ | (h | h | h | h | h)
      · exact spanValid_field_disj hd (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx h
      · exact hDisj hDM hDx (hm.inSpan_sub (by decide) h)
      · exact hDisj hDM hDx (hm.inSpan_sub (by decide) h)
      · exact hDisj hDM hDx (hm.inSpan_sub (by decide) h)
      · exact hDisj hDM hDx (hm.inSpan_sub (by decide) h)
      · exact spanValid_field_disj hd (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hd (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx h
      · exact hDisj hDM hDx (hm.inSpan_sub (by decide) h)
      · exact hDisj hDM hDx (hm.inSpan_sub (by decide) h)
      · exact spanValid_field_disj hd (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx h
      · exact hDisj hDM hDx (hm.inSpan_sub (by decide) h)
      · exact hDisj hDM hDx (hm.inSpan_sub (by decide) h)
      · exact hDisj hDM hDx (hm.inSpan_sub (by decide) h)
      · exact hDisj hDF hDx (hf.inSpan_sub (by decide) h)
      · exact hDisj hDF hDx (hf.inSpan_sub (by decide) h)
      · exact hDisj hDF hDx (hf.inSpan_sub (by decide) h)
      · exact hDisj hDF hDx (hf.inSpan_sub (by decide) h)
      · exact hDisj hDF hDx (legPtrAt_inSpan_pfl hf hIdx h)
  have hNotFpF0 : ∀ x, inSpan (fData + 0) 4 x → ¬ MemStackOr (SettleRefreshFootprint dData mData fData slotIdx ab) x := fun x hx hm' => by
    have hFx := hf.inSpan_sub (off := 0) (w := 4) (by decide) hx
    rcases hm' with hSt | hF
    · have := hf.1; unfold inSpan at hFx; omega
    · rcases hF with h | h | h | h | h | h | h | h | h | ⟨_, h | h | h | h⟩ | (h | h | h | h | h)
      · exact hDisj hDF (hd.inSpan_sub (by decide) h) hFx
      · exact hDisj hMF (hm.inSpan_sub (by decide) h) hFx
      · exact hDisj hMF (hm.inSpan_sub (by decide) h) hFx
      · exact hDisj hMF (hm.inSpan_sub (by decide) h) hFx
      · exact hDisj hMF (hm.inSpan_sub (by decide) h) hFx
      · exact hDisj hDF (hd.inSpan_sub (by decide) h) hFx
      · exact hDisj hDF (hd.inSpan_sub (by decide) h) hFx
      · exact hDisj hMF (hm.inSpan_sub (by decide) h) hFx
      · exact hDisj hMF (hm.inSpan_sub (by decide) h) hFx
      · exact hDisj hDF (hd.inSpan_sub (by decide) h) hFx
      · exact hDisj hMF (hm.inSpan_sub (by decide) h) hFx
      · exact hDisj hMF (hm.inSpan_sub (by decide) h) hFx
      · exact hDisj hMF (hm.inSpan_sub (by decide) h) hFx
      · exact spanValid_field_disj hf (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hf (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hf (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hf (off1 := 0) (w1 := 4) (by decide) (by decide) (by decide) hx h
      · exact hDisj hDisjHdrLp (hHdrV.inSpan_sub (off := 0) (w := 4) (by decide) hx) h
  have hCapK := kernel_settleAndRefreshLeg_cap_and_entryK dData mData fData slotIdx curSlot sf ab s s' hd hm hf hIdx hDM hDF hMF hSp hSet
  refine ⟨hOut,
    by simpa [u64_add_0] using readU32_eq_of_mem_eq_outside (hd.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 hFr fun x hx => hNotFpD0 x hx,
    by simpa [u64_add_0] using readU32_eq_of_mem_eq_outside (hm.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 hFr fun x hx => hNotFpM0 x hx,
    by simpa [u64_add_0] using readU32_eq_of_mem_eq_outside (hf.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1 hFr fun x hx => hNotFpF0 x hx,
    hCapK.2.2.2.1,
    hCapK.2.2.2.2.2⟩

private theorem u64_min_ite_toNat (a b : UInt64) : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  by_cases h : a < b <;> simp only [h, ↓reduceIte]
  · have := UInt64.lt_iff_toNat_lt.mp h; omega
  · have : ¬ a.toNat < b.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega

private theorem u64_max_ite_toNat (a b : UInt64) : (if a > b then a else b).toNat = max a.toNat b.toNat := by
  by_cases h : a > b <;> simp only [h, ↓reduceIte]
  · have := UInt64.lt_iff_toNat_lt.mp h; omega
  · have : ¬ b.toNat < a.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega

private theorem stackAlloc_bounds {n : UInt64} {p : Ptr} {s s1 : SvmState}
    (hAlign : ((n + 7) &&& 0xFFFFFFFFFFFFFFF8) = n) (hSp : StackRoom s n.toNat) (hAl : stackAlloc n s = .ok p s1) :
    p.toNat + n.toNat ≤ STACK_MEM_HI.toNat ∧ AccMemUnchanged s s1 ∧ StackStep s s1 n.toNat := by
  rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨hEq, hs1⟩; rw [hAlign] at hEq; subst hEq hs1
  have hSub := u64_sub_toNat_noWrap hSp.1; have := hSp.1; have := hSp.2
  exact ⟨by omega, fun _ _ => rfl, ⟨by change s.stackSp.toNat - n.toNat ≤ (s.stackSp - n).toNat; omega,
    by change (s.stackSp - n).toNat ≤ s.stackSp.toNat; omega⟩⟩

private theorem stackWrite_accMemUnchanged {s : SvmState} {b o v : UInt64} {sz : Nat}
    (hb : b.toNat + sz ≤ STACK_MEM_HI.toNat) (ho : o.toNat + 8 ≤ sz) : AccMemUnchanged s (s.writeU64 (b + o) v) := fun x hx => by
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt; have h8n : (8 : UInt64).toNat = 8 := rfl
  exact mem_writeU64_outside_span _ _ x _ (by rw [u64_add_toNat_noWrap (by omega)]; omega)
    (fun hi => by unfold inSpan at hi; rw [u64_add_toNat_noWrap (by omega)] at hi; omega)

private theorem do_if_req_pure_req_jp_ok {α β : Type} {c : Prop} [Decidable c]
    {m1 : SolanaM Unit} {m2 : SolanaM β} {m3 : β → SolanaM Unit} {jp : Unit → SolanaM α} {r : α} {s s' : SvmState}
    (h1 : PureM m1) (h2 : PureM m2) (h3 : ∀ b, PureM (m3 b))
    (h : (if c then (m1 >>= fun _ => m2 >>= fun b => m3 b >>= jp) else jp ()) s = .ok r s') : jp () s = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · rcases bind_pureM_ok h1 h with ⟨_, _, h⟩; rcases bind_pureM_ok h2 h with ⟨b, _, h⟩; rcases bind_pureM_ok (h3 b) h with ⟨_, _, h⟩; exact h
  · exact h

private def mktOffOutsideSettle (o : UInt64) : Bool :=
  decide (o.toNat + 8 ≤ MktOff.size.toNat) &&
  FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.insurance, 8⟩ && FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.insFronted, 8⟩ &&
  FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.cumFronted, 8⟩ && FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.cumRepaid, 8⟩ &&
  FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.realizedPool, 8⟩ && FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.totalPosPnl, 8⟩ &&
  FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.buffer, 8⟩ && FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.cumBadDebtPaid, 8⟩ &&
  FieldSpan.disjoint ⟨o, 8⟩ ⟨MktOff.status, 1⟩

private theorem settleRefresh_mkt_readU64_eq {dData mData fData slotIdx o : UInt64} {ab : Bool} {sCk sSet : SvmState}
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfV : PflPtrValid fData) (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size) (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hFrame : memEqOutside sSet.mem sCk.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx ab)))
    (hOut : mktOffOutsideSettle o = true) : sSet.readU64 (mData + o) = sCk.readU64 (mData + o) := by
  unfold mktOffOutsideSettle at hOut; simp only [Bool.and_eq_true, decide_eq_true_eq] at hOut
  rcases hOut with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ho, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  exact hmV.memEqOutside_readU64 ho hFrame fun x hx hr => by
    rcases hr with h | h | h | h | h | h | h | h | h | ⟨_, h | h | h | h⟩ | (h | h | h | h | h)
    · exact spanValid_disj_other_acct hmV hdV ho (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_field_disj hmV ho (by decide) h1 hx h
    · exact spanValid_field_disj hmV ho (by decide) h2 hx h
    · exact spanValid_field_disj hmV ho (by decide) h3 hx h
    · exact spanValid_field_disj hmV ho (by decide) h4 hx h
    · exact spanValid_disj_other_acct hmV hdV ho (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_disj_other_acct hmV hdV ho (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_field_disj hmV ho (by decide) h5 hx h
    · exact spanValid_field_disj hmV ho (by decide) h6 hx h
    · exact spanValid_disj_other_acct hmV hdV ho (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_field_disj hmV ho (by decide) h7 hx h
    · exact spanValid_field_disj hmV ho (by decide) h8 hx h
    · exact spanValid_field_disj hmV ho (by decide) h9 hx h
    · exact spanValid_disj_other_acct hmV hfV ho (by decide) hMF hx h
    · exact spanValid_disj_other_acct hmV hfV ho (by decide) hMF hx h
    · exact spanValid_disj_other_acct hmV hfV ho (by decide) hMF hx h
    · exact spanValid_disj_other_acct hmV hfV ho (by decide) hMF hx h
    · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hfV hIdx h) (hmV.inSpan_sub ho hx)

/-! ### Helper: `syncLegMargins` exact `cachedMm` & `capital + lp.lockedMm` preservation -/

private theorem syncLegMargins_exact_mm_and_cap_lock
    (mData fData slotIdx curSlot : UInt64) (s s' : SvmState)
    (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (_hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 40)
    (hok : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    let lp := Program.legPtrAt fData slotIdx
    let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let adlSide := s.readU64 (mData + if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
    let effQty := if side == SIDE_FLAT || rawB == 0 then 0 else floorMulDiv rawB.toNat adlSide.toNat ADL_ONE.toNat
    let markP := (s.readU64 (mData + MktOff.markPrice)).toNat
    let mmBps := (s.readU64 (mData + MktOff.mmBps)).toNat
    let minMm := (s.readU64 (mData + MktOff.minMm)).toNat
    (s'.readU64 (lp + LegOff.cachedMm)).toNat = marginWithFloorActiveNat side rawB.toNat effQty markP mmBps minMm ∧
    (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (lp + LegOff.lockedMm)).toNat =
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat ∧
    (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
    s'.readU64 (lp + LegOff.posPnl) = s.readU64 (lp + LegOff.posPnl) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hCapTot := (kernel_syncLegMargins_spec mData fData slotIdx curSlot s s' hf hIdx hSp hok).2.2
  have hPosPnlUnch : s'.readU64 (lp + LegOff.posPnl) = s.readU64 (lp + LegOff.posPnl) := by
    -- `syncLegMargins` never writes `lp + LegOff.posPnl`
    unfold Program.syncLegMargins at hok
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨eff, s1, hEff, hok⟩
    have ⟨hAcc1, hSt1⟩ := legEffectiveQty_spec mData lp eff s s1 (hSp.mono (by omega)) hEff
    have hSp1 := hSt1.room_after (need := 32) hSp
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨newMm0, s2, hMm, hok⟩
    have ⟨_, hAcc2, hSt2⟩ := computeMarginWithFloor_spec eff _ _ _ newMm0 s1 s2 (hSp1.mono (by omega)) hMm
    have hSp2 := hSt2.room_after (need := 16) hSp1
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨newIm0, s3, hIm, hok⟩
    have ⟨_, hAcc3, _⟩ := computeMarginWithFloor_spec eff _ _ _ newIm0 s2 s3 hSp2 hIm
    have hAcc03 : AccMemUnchanged s s3 := (hAcc1.trans hAcc2).trans hAcc3
    have hok := bind_loadU64_ok (bind_loadU64_ok hok)
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hSa, hok⟩; rw [storeU64_ok_iff] at hSa
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hSb, hok⟩; rw [storeU64_ok_iff] at hSb
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, sc, hSc, hok⟩; rw [storeU64_ok_iff] at hSc
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, sd, hSd, hok⟩; rw [storeU64_ok_iff] at hSd
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, se, hSe, hok⟩; rw [storeU64_ok_iff] at hSe
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, sf', hSf, hok⟩; rw [storeU8_ok_iff] at hSf
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hS4, hok⟩; rw [storeU8_ok_iff] at hS4
    have hRd3 : s3.readU64 (lp + LegOff.posPnl) = s.readU64 (lp + LegOff.posPnl) :=
      hLpV.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc03 (fun _ h => Or.inl h)) (fun _ _ h => h)
    have hRd4 : s4.readU64 (lp + LegOff.posPnl) = s3.readU64 (lp + LegOff.posPnl) :=
      readU64_eq_of_memEqRange (hNW_L LegOff.posPnl (by decide)) fun x hx => by
        dsimp only [lp] at hLpV hx ⊢
        have hInL : ∀ off w : UInt64, off.toNat + w.toNat ≤ PflOff.legStride.toNat →
            ({ off := LegOff.posPnl, size := 8 } : FieldSpan).disjoint ⟨off, w⟩ = true →
            ¬ inSpan (Program.legPtrAt fData slotIdx + off) w x :=
          fun off w hfit hdj => spanValid_field_disj hLpV (by decide) hfit hdj hx
        rw [hS4, mem_writeU8_outside _ _ x _ (hInL LegOff.postOracle 1 (by decide) (by decide)),
            hSf, mem_writeU8_outside _ _ x _ (hInL LegOff.bankruptMark 1 (by decide) (by decide)),
            hSe, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lastRefreshSlot (by decide)) (hInL LegOff.lastRefreshSlot 8 (by decide) (by decide)),
            hSd, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedIm (by decide)) (hInL LegOff.cachedIm 8 (by decide) (by decide)),
            hSc, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedMm (by decide)) (hInL LegOff.cachedMm 8 (by decide) (by decide)),
            hSb, mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalIm (by decide)) (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hin)),
            hSa, mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalMm (by decide)) (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hin))]
    have hok := bind_loadU64_ok hok
    rcases ite_sol_cases hok with hGt | hLe
    · rw [bind_ok_iff] at hGt; rcases hGt with ⟨_, sg, hSg, hok⟩; rw [storeU64_ok_iff] at hSg; subst sg
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sh, hSub, hAdd⟩
      have ⟨hMb, _, _⟩ := subU64At_step hf (by decide) hSub
      have ⟨hMc, _, _⟩ := addU64At_step hf (by decide) hAdd
      have hR : s'.readU64 (lp + LegOff.posPnl) = s4.readU64 (lp + LegOff.posPnl) :=
        readU64_eq_of_memEqRange (hNW_L LegOff.posPnl (by decide)) fun x hx => by
          dsimp only [lp] at hLpV hx ⊢
          rw [hMc x (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hin)),
              hMb x (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hin)),
              mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)]
      exact hR.trans (hRd4.trans hRd3)
    · rcases ite_sol_cases hLe with hLt | hDone
      · have hLt := bind_loadU64_ok hLt
        rcases ite_sol_cases hLt with hPos | hDone2
        · rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sg, hSg, hok⟩; rw [storeU64_ok_iff] at hSg; subst sg
          rw [bind_ok_iff] at hok; rcases hok with ⟨_, sh, hAdd, hEnd⟩; rw [storeU64_ok_iff] at hEnd
          have ⟨hMb, _, _⟩ := addU64At_step hf (by decide) hAdd
          have hR : s'.readU64 (lp + LegOff.posPnl) = s4.readU64 (lp + LegOff.posPnl) := by
            rw [hEnd]
            exact readU64_eq_of_memEqRange (hNW_L LegOff.posPnl (by decide)) fun x hx => by
              dsimp only [lp] at hLpV hx ⊢
              rw [mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
                  hMb x (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hin)),
                  mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.capital (by decide)) (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hin))]
          exact hR.trans (hRd4.trans hRd3)
        · rw [pure_ok_iff] at hDone2; rcases hDone2 with ⟨_, hs'⟩; subst s'; exact hRd4.trans hRd3
      · rw [pure_ok_iff] at hDone; rcases hDone with ⟨_, hs'⟩; subst s'; exact hRd4.trans hRd3
  unfold Program.syncLegMargins at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨eff, s1, hEff, hok⟩
  have ⟨hAcc1, hSt1⟩ := legEffectiveQty_spec mData lp eff s s1 (hSp.mono (by omega)) hEff
  have hEffNat : eff.toNat = if s.readU8 (lp + LegOff.side) == SIDE_FLAT || s.readU64 (lp + LegOff.rawBasis) == 0 then 0
      else floorMulDiv (s.readU64 (lp + LegOff.rawBasis)).toNat
        (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ADL_ONE.toNat := by
    dsimp only [lp] at hEff ⊢
    unfold Program.legEffectiveQty at hEff
    have hEff := bind_loadU64_ok (bind_loadU8_ok hEff)
    by_cases hFl : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT || s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) == 0) = true
    · simp only [hFl, ↓reduceIte] at hEff ⊢
      cases hEff; rfl
    · simp only [hFl, Bool.false_eq_true, ↓reduceIte] at hEff ⊢
      have hEff' := bind_loadU64_ok hEff
      have ⟨_, hEq, _, _, _, _, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE eff s s1 (hSp.mono (by omega)) hEff'
      exact hEq
  have hSp1 := hSt1.room_after (need := 32) hSp
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨newMm0, s2, hMm, hok⟩
  have ⟨hMm0Nat, hAcc2, hSt2⟩ := computeMarginWithFloor_spec eff _ _ _ newMm0 s1 s2 (hSp1.mono (by omega)) hMm
  have hSp2 := hSt2.room_after (need := 16) hSp1
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨newIm0, s3, hIm, hok⟩
  have ⟨_, hAcc3, _⟩ := computeMarginWithFloor_spec eff _ _ _ newIm0 s2 s3 hSp2 hIm
  have hAcc03 : AccMemUnchanged s s3 := (hAcc1.trans hAcc2).trans hAcc3
  have hRdM1 : ∀ o, o.toNat + 8 ≤ MktOff.size.toNat → s1.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho =>
    hm.memEqOutside_readU64 (R := fun _ => False) ho (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
  have hRdM2 : ∀ o, o.toNat + 8 ≤ MktOff.size.toNat → s2.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho =>
    hm.memEqOutside_readU64 (R := fun _ => False) ho (memEqOutside_weaken (hAcc1.trans hAcc2) (fun _ h => Or.inl h)) (fun _ _ h => h)
  rw [hRdM1 MktOff.markPrice (by decide), hRdM1 MktOff.mmBps (by decide), hRdM1 MktOff.minMm (by decide)] at hMm0Nat
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨newTotMm, _, hok⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨newTotIm, _, hok⟩
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa0, hSa0, hok⟩; rw [storeU64_ok_iff] at hSa0
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb0, hSb0, hok⟩; rw [storeU64_ok_iff] at hSb0
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sc0, hSc0, hok⟩; rw [storeU64_ok_iff] at hSc0
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sd0, hSd0, hok⟩; rw [storeU64_ok_iff] at hSd0
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, se0, hSe0, hok⟩; rw [storeU64_ok_iff] at hSe0
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sf0, hSf0, hok⟩; rw [storeU8_ok_iff] at hSf0
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hS4, hok⟩; rw [storeU8_ok_iff] at hS4
  let newMm : UInt64 := if (s.readU8 (lp + LegOff.side) != SIDE_FLAT && decide (s.readU64 (lp + LegOff.rawBasis) > 0) &&
      decide (newMm0 < s1.readU64 (mData + MktOff.minMm))) = true then s1.readU64 (mData + MktOff.minMm) else newMm0
  have hNewMmNat : newMm.toNat = marginWithFloorActiveNat (s.readU8 (lp + LegOff.side)) (s.readU64 (lp + LegOff.rawBasis)).toNat
      eff.toNat (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.mmBps)).toNat (s.readU64 (mData + MktOff.minMm)).toNat := by
    dsimp only [newMm]; rw [hRdM1 MktOff.minMm (by decide)]; unfold marginWithFloorActiveNat
    by_cases hAct : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat
    · have hActB : (s.readU8 (lp + LegOff.side) != SIDE_FLAT && decide (s.readU64 (lp + LegOff.rawBasis) > 0)) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]; exact ⟨hAct.1, UInt64.lt_iff_toNat_lt.mp hAct.2⟩
      simp only [hActB, Bool.true_and]
      have hMwf : (if s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat
          then max (marginWithFloorNat eff.toNat (s.readU64 (mData + MktOff.markPrice)).toNat
            (s.readU64 (mData + MktOff.mmBps)).toNat (s.readU64 (mData + MktOff.minMm)).toNat)
            (s.readU64 (mData + MktOff.minMm)).toNat
          else marginWithFloorNat eff.toNat (s.readU64 (mData + MktOff.markPrice)).toNat
            (s.readU64 (mData + MktOff.mmBps)).toNat (s.readU64 (mData + MktOff.minMm)).toNat) =
          max newMm0.toNat (s.readU64 (mData + MktOff.minMm)).toNat := by
        rw [← hMm0Nat]; split
        · rfl
        · contradiction
      rw [hMwf]
      by_cases hLt : newMm0 < s.readU64 (mData + MktOff.minMm)
      · have hLtN := UInt64.lt_iff_toNat_lt.mp hLt
        simp only [hLt, decide_true, ↓reduceIte]
        exact (Nat.max_eq_right (Nat.le_of_lt hLtN)).symm
      · have hGeN : (s.readU64 (mData + MktOff.minMm)).toNat ≤ newMm0.toNat :=
          Nat.le_of_not_lt fun h => hLt (UInt64.lt_iff_toNat_lt.mpr h)
        simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (Nat.max_eq_left hGeN).symm
    · have hActB : (s.readU8 (lp + LegOff.side) != SIDE_FLAT && decide (s.readU64 (lp + LegOff.rawBasis) > 0)) = false := by
        rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
        exact hAct ⟨h.1, UInt64.lt_iff_toNat_lt.mp h.2⟩
      simp only [hActB, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [← hMm0Nat]; split
      · contradiction
      · rfl
  have hS4Mm : s4.readU64 (lp + LegOff.cachedMm) = newMm := by
    have hInL : ∀ off w : UInt64, off.toNat + w.toNat ≤ PflOff.legStride.toNat →
        ({ off := LegOff.cachedMm, size := 8 } : FieldSpan).disjoint ⟨off, w⟩ = true → ∀ x, inSpan (lp + LegOff.cachedMm) 8 x → ¬ inSpan (lp + off) w x :=
      fun off w hfit hdj x hx => spanValid_field_disj hLpV (by decide) hfit hdj hx
    rw [readU64_eq_of_memEqRange (s2 := sc0) (hNW_L LegOff.cachedMm (by decide)) fun x hx => by
          rw [hS4, mem_writeU8_outside _ _ x _ (hInL LegOff.postOracle 1 (by decide) (by decide) x hx),
              hSf0, mem_writeU8_outside _ _ x _ (hInL LegOff.bankruptMark 1 (by decide) (by decide) x hx),
              hSe0, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lastRefreshSlot (by decide)) (hInL LegOff.lastRefreshSlot 8 (by decide) (by decide) x hx),
              hSd0, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedIm (by decide)) (hInL LegOff.cachedIm 8 (by decide) (by decide) x hx)],
        hSc0, SvmState.readU64_writeU64_same]
  have hS4Lock : s4.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) := by
    have hInL : ∀ off w : UInt64, off.toNat + w.toNat ≤ PflOff.legStride.toNat →
        ({ off := LegOff.lockedMm, size := 8 } : FieldSpan).disjoint ⟨off, w⟩ = true → ∀ x, inSpan (lp + LegOff.lockedMm) 8 x → ¬ inSpan (lp + off) w x :=
      fun off w hfit hdj x hx => spanValid_field_disj hLpV (by decide) hfit hdj hx
    rw [readU64_eq_of_memEqRange (s2 := s3) (hNW_L LegOff.lockedMm (by decide)) fun x hx => by
          rw [hS4, mem_writeU8_outside _ _ x _ (hInL LegOff.postOracle 1 (by decide) (by decide) x hx),
              hSf0, mem_writeU8_outside _ _ x _ (hInL LegOff.bankruptMark 1 (by decide) (by decide) x hx),
              hSe0, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lastRefreshSlot (by decide)) (hInL LegOff.lastRefreshSlot 8 (by decide) (by decide) x hx),
              hSd0, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedIm (by decide)) (hInL LegOff.cachedIm 8 (by decide) (by decide) x hx),
              hSc0, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedMm (by decide)) (hInL LegOff.cachedMm 8 (by decide) (by decide) x hx),
              hSb0, mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalIm (by decide)) (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hin)),
              hSa0, mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalMm (by decide)) (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hin))],
        hLpV.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc03 (fun _ h => Or.inl h)) (fun _ _ h => h)]
  have hS4Cap : s4.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) := by
    rw [readU64_eq_of_memEqRange (s2 := s3) (hNW_F PflOff.capital (by decide)) fun x hx => by
          rw [hS4, mem_writeU8_outside _ _ x _ (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx)),
              hSf0, mem_writeU8_outside _ _ x _ (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx)),
              hSe0, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lastRefreshSlot (by decide)) (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx)),
              hSd0, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedIm (by decide)) (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx)),
              hSc0, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedMm (by decide)) (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx)),
              hSb0, mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalIm (by decide)) (spanValid_field_disj hf (by decide) (by decide) (by decide) hx),
              hSa0, mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalMm (by decide)) (spanValid_field_disj hf (by decide) (by decide) (by decide) hx)],
        hf.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc03 (fun _ h => Or.inl h)) (fun _ _ h => h)]
  have hok := bind_loadU64_ok hok
  have hTail : s'.readU64 (lp + LegOff.cachedMm) = newMm ∧
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (lp + LegOff.lockedMm)).toNat =
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat := by
    rcases ite_sol_cases_iff hok with ⟨hGt, hok⟩ | ⟨_, hok⟩
    · rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hSa, hok⟩; rw [storeU64_ok_iff] at hSa; subst sa
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hSub, hAdd⟩
      have ⟨hMb, _, _⟩ := subU64At_step hf (by decide) hSub
      have ⟨hMc, _, hRC⟩ := addU64At_step hf (by decide) hAdd
      have hGtN : newMm.toNat < (s.readU64 (lp + LegOff.lockedMm)).toNat := by
        have := UInt64.lt_iff_toNat_lt.mp hGt; rwa [hS4Lock] at this
      have hRelN : (s.readU64 (lp + LegOff.lockedMm) - newMm).toNat = (s.readU64 (lp + LegOff.lockedMm)).toNat - newMm.toNat :=
        u64_sub_toNat_noWrap (by omega)
      have hCapB : sb.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) := by
        rw [readU64_eq_of_memEqRange (s2 := s4) (hNW_F PflOff.capital (by decide)) fun x hx => by
              rw [hMb x (spanValid_field_disj hf (by decide) (by decide) (by decide) hx),
                  mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx))],
            hS4Cap]
      have hLock' : s'.readU64 (lp + LegOff.lockedMm) = newMm := by
        rw [readU64_eq_of_memEqRange (s2 := s4.writeU64 (lp + LegOff.lockedMm) newMm) (hNW_L LegOff.lockedMm (by decide)) fun x hx => by
              rw [hMc x (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hin)),
                  hMb x (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hin))],
            SvmState.readU64_writeU64_same]
      have hMm' : s'.readU64 (lp + LegOff.cachedMm) = newMm := by
        rw [readU64_eq_of_memEqRange (s2 := s4) (hNW_L LegOff.cachedMm (by decide)) fun x hx => by
              rw [hMc x (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hin)),
                  hMb x (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hin)),
                  mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)],
            hS4Mm]
      dsimp only [lp] at hS4Lock hGtN hRelN hLock' hMm' ⊢
      rw [hCapB, hS4Lock] at hRC
      change (s'.readU64 (fData + PflOff.capital)).toNat =
        (s.readU64 (fData + PflOff.capital)).toNat +
          (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) - newMm).toNat at hRC
      rw [hLock']
      refine ⟨hMm', by omega⟩
    · rcases ite_sol_cases_iff hok with ⟨hLt, hok⟩ | ⟨_, hok⟩
      · have hok := bind_loadU64_ok hok
        rcases ite_sol_cases_iff hok with ⟨hPos, hok⟩ | ⟨_, hok⟩
        · rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hSa, hok⟩; rw [storeU64_ok_iff] at hSa; subst sa
          rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hAdd, hEnd⟩; rw [storeU64_ok_iff] at hEnd
          have ⟨hMb, _, _⟩ := addU64At_step hf (by decide) hAdd
          have hCap' : s'.readU64 (fData + PflOff.capital) =
              s4.readU64 (fData + PflOff.capital) -
                (if newMm - s4.readU64 (lp + LegOff.lockedMm) < s4.readU64 (fData + PflOff.capital)
                 then newMm - s4.readU64 (lp + LegOff.lockedMm) else s4.readU64 (fData + PflOff.capital)) := by
            rw [hEnd, readU64_eq_of_memEqRange (s2 := s4.writeU64 (fData + PflOff.capital)
                  (s4.readU64 (fData + PflOff.capital) -
                    (if newMm - s4.readU64 (lp + LegOff.lockedMm) < s4.readU64 (fData + PflOff.capital)
                     then newMm - s4.readU64 (lp + LegOff.lockedMm) else s4.readU64 (fData + PflOff.capital))))
                  (hNW_F PflOff.capital (by decide)) fun x hx => by
                rw [mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx)),
                    hMb x (spanValid_field_disj hf (by decide) (by decide) (by decide) hx)],
                SvmState.readU64_writeU64_same]
          have hLock' : s'.readU64 (lp + LegOff.lockedMm) =
              s4.readU64 (lp + LegOff.lockedMm) +
                (if newMm - s4.readU64 (lp + LegOff.lockedMm) < s4.readU64 (fData + PflOff.capital)
                 then newMm - s4.readU64 (lp + LegOff.lockedMm) else s4.readU64 (fData + PflOff.capital)) := by
            rw [hEnd, SvmState.readU64_writeU64_same]
          have hMm' : s'.readU64 (lp + LegOff.cachedMm) = newMm := by
            rw [hEnd, readU64_eq_of_memEqRange (s2 := s4) (hNW_L LegOff.cachedMm (by decide)) fun x hx => by
                  rw [mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
                      hMb x (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hin)),
                      mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.capital (by decide)) (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hin))],
                hS4Mm]
          have hTopLe : (if newMm - s.readU64 (lp + LegOff.lockedMm) < s.readU64 (fData + PflOff.capital)
              then newMm - s.readU64 (lp + LegOff.lockedMm) else s.readU64 (fData + PflOff.capital)).toNat ≤ (s.readU64 (fData + PflOff.capital)).toNat := by
            rw [u64_min_ite_toNat]; exact Nat.min_le_right _ _
          have hAddEq : (s.readU64 (lp + LegOff.lockedMm) + (if newMm - s.readU64 (lp + LegOff.lockedMm) < s.readU64 (fData + PflOff.capital)
              then newMm - s.readU64 (lp + LegOff.lockedMm) else s.readU64 (fData + PflOff.capital))).toNat =
              (s.readU64 (lp + LegOff.lockedMm)).toNat + (if newMm - s.readU64 (lp + LegOff.lockedMm) < s.readU64 (fData + PflOff.capital)
              then newMm - s.readU64 (lp + LegOff.lockedMm) else s.readU64 (fData + PflOff.capital)).toNat := by
            have hLtN : (s4.readU64 (lp + LegOff.lockedMm)).toNat < newMm.toNat := UInt64.lt_iff_toNat_lt.mp hLt
            rw [hS4Lock] at hLtN
            have hSubN : (newMm - s.readU64 (lp + LegOff.lockedMm)).toNat = newMm.toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat :=
              u64_sub_toNat_noWrap (Nat.le_of_lt hLtN)
            have hLeN : (if newMm - s.readU64 (lp + LegOff.lockedMm) < s.readU64 (fData + PflOff.capital)
                then newMm - s.readU64 (lp + LegOff.lockedMm) else s.readU64 (fData + PflOff.capital)).toNat ≤ newMm.toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat := by
              rw [u64_min_ite_toNat, hSubN]; exact Nat.min_le_left _ _
            have := newMm.toNat_lt; exact u64_add_toNat_noWrap (by omega)
          dsimp only [lp] at hS4Cap hS4Lock hCap' hLock' hTopLe hAddEq hMm' ⊢
          rw [hS4Cap, hS4Lock] at hCap' hLock'
          rw [hCap', hLock', u64_sub_toNat_noWrap hTopLe, hAddEq]
          exact ⟨hMm', by omega⟩
        · rw [pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
          rw [hS4Mm, hS4Cap, hS4Lock]; exact ⟨rfl, rfl⟩
      · rw [pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
        rw [hS4Mm, hS4Cap, hS4Lock]; exact ⟨rfl, rfl⟩
  refine ⟨?_, hTail.2, hCapTot, hPosPnlUnch⟩
  rw [hTail.1, hNewMmNat, hEffNat]

private theorem realizeFrontedPnl_totalPosPnl_eq
    (dData mData fData posPnl rPool totPnl availIns remPnl : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hOk : Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns s = .ok remPnl s') :
    remPnl.toNat + ((s'.readU64 (fData + PflOff.capital)).toNat - (s.readU64 (fData + PflOff.capital)).toNat) = posPnl.toNat ∧
    (s'.readU64 (mData + MktOff.totalPosPnl)).toNat +
      ((s'.readU64 (fData + PflOff.capital)).toNat - (s.readU64 (fData + PflOff.capital)).toNat) =
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat := by
  have hK := kernel_realizeFrontedPnl_spec dData mData fData posPnl rPool totPnl availIns remPnl s s'
    hd hm hf hDM hDF hMF hOk
  rcases hK with ⟨_, _, hRetOr, hFCLe, hPayEq, _, _, _, _, _, _, _, hRetNe0, _, _⟩
  have hPay : remPnl.toNat + ((s'.readU64 (fData + PflOff.capital)).toNat - (s.readU64 (fData + PflOff.capital)).toNat) = posPnl.toNat := by
    have hZ : (0 : UInt64).toNat = 0 := rfl
    rcases hRetOr with rfl | rfl <;> omega
  refine ⟨hPay, ?_⟩
  by_cases hR0 : remPnl = 0
  · subst hR0
    have hZ : (0 : UInt64).toNat = 0 := rfl
    unfold Program.realizeFrontedPnl at hOk
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hOk with ⟨totAvail, _, hOk⟩
    by_cases hCond : (totAvail >= totPnl && posPnl <= totPnl) = true
    · simp only [hCond, ↓reduceIte] at hOk
      have hEqSub : ∀ {sA sB : SvmState},
          memEqOutside sB.mem sA.mem (fun x => inSpan (fData + PflOff.capital) 8 x ∨
            inSpan (mData + MktOff.realizedPool) 8 x ∨
            inSpan (dData + DexOff.totalResidual) 8 x ∨ inSpan (mData + MktOff.insurance) 8 x ∨
            inSpan (dData + DexOff.totalInsurance) 8 x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨
            inSpan (mData + MktOff.cumFronted) 8 x) →
          sB.readU64 (mData + MktOff.totalPosPnl) = sA.readU64 (mData + MktOff.totalPosPnl) := fun {sA sB} hM =>
        hm.memEqOutside_readU64 (R := fun x => inSpan (fData + PflOff.capital) 8 x ∨
            inSpan (mData + MktOff.realizedPool) 8 x ∨
            inSpan (dData + DexOff.totalResidual) 8 x ∨ inSpan (mData + MktOff.insurance) 8 x ∨
            inSpan (dData + DexOff.totalInsurance) 8 x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨
            inSpan (mData + MktOff.cumFronted) 8 x)
          (by decide) (memEqOutside_weaken hM fun _ h => Or.inr h) fun _ hx hr => by
          rcases hr with h | h | h | h | h | h | h
          · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      have hFinishTP : ∀ (s2 : SvmState),
          s2.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) →
          (do
            Program.addU64At fData PflOff.capital posPnl
            Program.addU64At dData DexOff.totalCapital posPnl
            Program.subU64At mData MktOff.totalPosPnl posPnl
            pure (0 : UInt64)) s2 = .ok (0 : UInt64) s' →
          (s'.readU64 (mData + MktOff.totalPosPnl)).toNat +
            ((s'.readU64 (fData + PflOff.capital)).toNat - (s.readU64 (fData + PflOff.capital)).toNat) =
            (s.readU64 (mData + MktOff.totalPosPnl)).toNat := fun s2 hS2TP hTail => by
        rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sg, hAF, hTail⟩
        rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sh, hAD, hTail⟩
        rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, si, hSubP, hRet⟩
        rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩
        have ⟨mAF, _, _⟩ := addU64At_step hf (by decide) hAF
        have ⟨mAD, _, _⟩ := addU64At_step hd (by decide) hAD
        have ⟨_, _, hTP⟩ := subU64At_step hm (by decide) hSubP
        have hSgTP : sg.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) := by
          rw [← hS2TP]
          exact hEqSub fun x hx => mAF x (fun h => hx (Or.inl h))
        have hShTP : sh.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) := by
          rw [← hSgTP]
          exact hm.memEqOutside_readU64 (R := fun x => inSpan (dData + DexOff.totalCapital) 8 x) (by decide)
            (fun x hx => mAD x (fun h => hx (Or.inr h)))
            (fun _ hx hr => spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx hr)
        have hZ : (0 : UInt64).toNat = 0 := rfl
        have hCapDelta : (s'.readU64 (fData + PflOff.capital)).toNat - (s.readU64 (fData + PflOff.capital)).toNat = posPnl.toNat := by
          rw [hZ] at hPay; omega
        rw [hShTP] at hTP
        omega
      have ⟨s1, hS1TP, hOk2⟩ : ∃ s1 : SvmState, s1.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) ∧
          (if (posPnl - if posPnl < rPool then posPnl else rPool) > 0 then do
              Program.subU64At mData MktOff.insurance (posPnl - if posPnl < rPool then posPnl else rPool)
              Program.subU64At dData DexOff.totalInsurance (posPnl - if posPnl < rPool then posPnl else rPool)
              Program.addU64At mData MktOff.insFronted (posPnl - if posPnl < rPool then posPnl else rPool)
              storeU64 mData MktOff.cumFronted ((← loadU64 mData MktOff.cumFronted) + (posPnl - if posPnl < rPool then posPnl else rPool))
              Program.addU64At fData PflOff.capital posPnl
              Program.addU64At dData DexOff.totalCapital posPnl
              Program.subU64At mData MktOff.totalPosPnl posPnl
              pure (0 : UInt64)
            else do
              Program.addU64At fData PflOff.capital posPnl
              Program.addU64At dData DexOff.totalCapital posPnl
              Program.subU64At mData MktOff.totalPosPnl posPnl
              pure (0 : UInt64)) s1 = .ok 0 s' := by
        by_cases hR : (if posPnl < rPool then posPnl else rPool) > 0
        · simp only [hR, ↓reduceIte] at hOk
          rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, sa, ha, hOk⟩
          rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, s1, hb, hOk⟩
          have ⟨ma, _, _⟩ := subU64At_step hm (by decide) ha
          have ⟨mb, _, _⟩ := subU64At_step hd (by decide) hb
          refine ⟨s1, hEqSub fun x hx => ?_, hOk⟩
          rw [mb x (fun h => hx (Or.inr (Or.inr (Or.inl h)))), ma x (fun h => hx (Or.inr (Or.inl h)))]
        · simp only [hR, ↓reduceIte] at hOk
          exact ⟨s, rfl, hOk⟩
      by_cases hIns : (posPnl - if posPnl < rPool then posPnl else rPool) > 0
      · simp only [hIns, ↓reduceIte] at hOk2
        rw [bind_ok_iff] at hOk2; rcases hOk2 with ⟨_, sc, hc, hOk2⟩
        rw [bind_ok_iff] at hOk2; rcases hOk2 with ⟨_, sd, hd', hOk2⟩
        rw [bind_ok_iff] at hOk2; rcases hOk2 with ⟨_, se, he, hOk2⟩
        have hOk2 := bind_loadU64_ok hOk2
        rw [bind_ok_iff] at hOk2; rcases hOk2 with ⟨_, sf, hf', hOk2⟩
        rw [storeU64_ok_iff] at hf'
        have ⟨mc, _, _⟩ := subU64At_step hm (by decide) hc
        have ⟨md, _, _⟩ := subU64At_step hd (by decide) hd'
        have ⟨me, _, _⟩ := addU64At_step hm (by decide) he
        have hS2TP : sf.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) := by
          rw [← hS1TP]
          exact hEqSub fun x hx => by
            rw [hf', mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.cumFronted) (w := 8) (by decide) (by decide)).2.1
                  (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))),
                me x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
                md x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
                mc x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h)))))]
        exact hFinishTP sf hS2TP hOk2
      · simp only [hIns, ↓reduceIte] at hOk2
        have hS1TP' : s1.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) := hS1TP
        exact hFinishTP s1 hS1TP' hOk2
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hOk
      rcases hOk with ⟨hPos0, rfl⟩; rw [← hPos0] at hPay; simp at hPay ⊢
  · rw [hRetNe0 hR0]; simp

private theorem realizeWinnerPnl_exact_eq
    (dData mData fData posPnl remPnl : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 16)
    (hOk : Program.realizeWinnerPnl dData mData fData posPnl s = .ok remPnl s') :
    let cap1 := (s.readU64 (fData + PflOff.capital)).toNat
    let cap2 := (s'.readU64 (fData + PflOff.capital)).toNat
    let pay := cap2 - cap1
    cap1 ≤ cap2 ∧
    (remPnl = 0 ∨ remPnl = posPnl) ∧
    remPnl.toNat + pay = posPnl.toNat ∧
    (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + pay = (s.readU64 (mData + MktOff.totalPosPnl)).toNat := by
  have hK := kernel_realizeWinnerPnl_spec dData mData fData posPnl remPnl s s' hd hm hf hDM hDF hMF (hSp.mono (by omega)) hOk
  rcases hK with ⟨_, _, hRetOr, hCapLe, _, _, _, _, hNonAct, _, hRetEq, _, _, _, _⟩
  suffices hEx : remPnl.toNat + ((s'.readU64 (fData + PflOff.capital)).toNat - (s.readU64 (fData + PflOff.capital)).toNat) = posPnl.toNat ∧
      (s'.readU64 (mData + MktOff.totalPosPnl)).toNat +
        ((s'.readU64 (fData + PflOff.capital)).toNat - (s.readU64 (fData + PflOff.capital)).toNat) =
        (s.readU64 (mData + MktOff.totalPosPnl)).toNat by
    exact ⟨hCapLe, hRetOr, hEx⟩
  by_cases hPp0 : posPnl = 0
  · rw [hPp0] at hOk; unfold Program.realizeWinnerPnl at hOk; simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hOk
    rcases hOk with ⟨rfl, rfl⟩; simp [hPp0]
  · by_cases hAct : s.readU8 (mData + MktOff.status) = STATUS_ACTIVE
    · unfold Program.realizeWinnerPnl at hOk
      have hPpB : (posPnl == 0) = false := beq_false_of_ne hPp0
      have hStB : (s.readU8 (mData + MktOff.status) != STATUS_ACTIVE) = false := by simp [hAct]
      simp only [hPpB, Bool.false_eq_true, ↓reduceIte] at hOk
      have hOk := bind_loadU64_ok hOk
      have hOk := bind_loadU64_ok hOk
      have hOk := bind_loadU8_ok hOk
      simp only [hStB, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hCov : (s.readU64 (mData + MktOff.realizedPool) >= s.readU64 (mData + MktOff.totalPosPnl) &&
          decide (s.readU64 (mData + MktOff.totalPosPnl) > 0)) = true
      · simp only [hCov, ↓reduceIte] at hOk
        rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, sa, ha, hOk⟩
        rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, sb, hb, hOk⟩
        rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, sc, hc, hOk⟩
        rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, sd, hd', hOk⟩
        rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, se, he, hRet⟩
        rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, hSe⟩; subst s'
        have ⟨hMa, _, _⟩ := subU64At_step hm (by decide) ha
        have ⟨hMb, _, _⟩ := subU64At_step hd (by decide) hb
        have ⟨hMc, _, hFC⟩ := addU64At_step hf (by decide) hc
        have ⟨hMd, _, _⟩ := addU64At_step hd (by decide) hd'
        have ⟨hMe, _, hTP⟩ := subU64At_step hm (by decide) he
        have hSbF : sb.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
          readU64_eq_of_memEqRange (hf.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1 fun x hx => by
            rw [hMb x (spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx),
                hMa x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)]
        have hSdTP : sd.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) :=
          readU64_eq_of_memEqRange (hm.off_noWrap (off := MktOff.totalPosPnl) (w := 8) (by decide) (by decide)).2.1 fun x hx => by
            rw [hMd x (spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx),
                hMc x (spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx),
                hMb x (spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx),
                hMa x (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)]
        have hSeF : se.readU64 (fData + PflOff.capital) = sd.readU64 (fData + PflOff.capital) :=
          readU64_eq_of_memEqRange (hf.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
            hMe x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)
        have hSdF : sd.readU64 (fData + PflOff.capital) = sc.readU64 (fData + PflOff.capital) :=
          readU64_eq_of_memEqRange (hf.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
            hMd x (spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx)
        rw [hSbF] at hFC; rw [hSdTP] at hTP; rw [hSeF, hSdF]
        have hZ : (0 : UInt64).toNat = 0 := rfl
        exact ⟨by omega, by omega⟩
      · simp only [hCov, Bool.false_eq_true, ↓reduceIte] at hOk
        have hOk := bind_loadU16_ok hOk
        by_cases hMf : (s.readU16 (mData + MktOff.maxFrontBps) > 0 && decide (s.readU64 (mData + MktOff.totalPosPnl) > 0)) = true
        · simp only [hMf, ↓reduceIte] at hOk
          have hOk := bind_loadU64_ok hOk
          have hOk := bind_loadU64_ok hOk
          rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hOk with ⟨nav, _, hOk⟩
          rcases do_if_val_jp_ok hOk with ⟨capIns, s1, hCap, hRF⟩
          have hAcc1 : AccMemUnchanged s s1 := by
            by_cases hEqD : ((s.readU16 (mData + MktOff.maxFrontBps)).toUInt64 == BPS_DEN) = true
            · simp only [hEqD, ↓reduceIte, pure_ok_iff] at hCap; rw [hCap.2]; exact AccMemUnchanged.refl _
            · simp only [hEqD, Bool.false_eq_true, ↓reduceIte] at hCap
              exact (mulDiv64_full_spec nav _ BPS_DEN capIns s s1 (hSp.mono (by omega)) hCap).2.2.2.2.2.1
          have hS1Cap : s1.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
            hf.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc1 fun _ h => Or.inl h) fun _ _ h => h
          have hS1Tp : s1.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) :=
            hm.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc1 fun _ h => Or.inl h) fun _ _ h => h
          have hFr := realizeFrontedPnl_totalPosPnl_eq dData mData fData posPnl _ _ _ remPnl s1 s' hd hm hf hDM hDF hMF hRF
          rwa [hS1Cap, hS1Tp] at hFr
        · simp only [hMf, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hOk
          rcases hOk with ⟨rfl, rfl⟩; simp
    · have hB := hNonAct hAct
      have hAcc := (hRetEq hB.1).2.2
      have hTp : s'.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) :=
        hm.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc fun _ h => Or.inl h) fun _ _ h => h
      rw [hB.1, hB.2.1, hTp]; exact ⟨by simp, rfl⟩

/-! ## Section 1: Rules 2 & 3 — `Op 12` (`handleLiquidate`) Trigger, Contrapositive & Flat Fee -/

private theorem loadOptU8_ok (ixPtr ixLen off : UInt64) (v : UInt8) (s s' : SvmState)
    (h : Program.loadOptU8 ixPtr ixLen off s = .ok v s') :
    s' = s ∧ v = (if ixLen > off then s.readU8 (ixPtr + off) else 0) := by
  unfold Program.loadOptU8 at h
  by_cases hc : ixLen > off <;> simp only [hc, ↓reduceIte] at h ⊢
  · rw [loadU8_ok_iff] at h; exact ⟨h.2, h.1⟩
  · rw [pure_ok_iff] at h; exact ⟨h.2, h.1⟩

private theorem loadOptU64_ok (ixPtr ixLen off : UInt64) (v : UInt64) (s s' : SvmState)
    (h : Program.loadOptU64 ixPtr ixLen off s = .ok v s') :
    s' = s ∧ v = (if ixLen >= off + 8 then s.readU64 (ixPtr + off) else 0) := by
  unfold Program.loadOptU64 at h
  by_cases hc : ixLen >= off + 8 <;> simp only [hc, ↓reduceIte] at h ⊢
  · rw [loadU64_ok_iff] at h; exact ⟨h.2, h.1⟩
  · rw [pure_ok_iff] at h; exact ⟨h.2, h.1⟩

private def SvmMetaEq (s s' : SvmState) : Prop :=
  s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot

private theorem SvmMetaEq.refl (s : SvmState) : SvmMetaEq s s := ⟨rfl, rfl, rfl⟩
private theorem SvmMetaEq.trans {s1 s2 s3 : SvmState} (h1 : SvmMetaEq s1 s2) (h2 : SvmMetaEq s2 s3) :
    SvmMetaEq s1 s3 := ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

private def SvmMetaPres {α : Type} (m : SolanaM α) : Prop := ∀ s r s', m s = .ok r s' → SvmMetaEq s s'
private theorem SvmMetaPres.of_pm {α} {m : SolanaM α} (hp : PreservesMeta m) : SvmMetaPres m :=
  fun s r s' h => let m := hp s r s' h; ⟨m.2.2.2.2.2.2.2, m.2.2.2.2.2.2.1, m.1⟩
private theorem SvmMetaPres.pure {α} (a : α) : SvmMetaPres (Pure.pure a) := fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl⟩
private theorem SvmMetaPres.fail {α} (e : UInt64) : SvmMetaPres (SolanaM.fail (α := α) e) := fun _ _ _ h => by cases h
private theorem SvmMetaPres.of_pureM {α} {m : SolanaM α} (hp : PureM m) : SvmMetaPres m :=
  fun s r s' h => by rw [hp s r s' h]; exact ⟨rfl, rfl, rfl⟩
private theorem SvmMetaPres.bind {α β} {m : SolanaM α} {f : α → SolanaM β}
    (hm : SvmMetaPres m) (hf : ∀ a, SvmMetaPres (f a)) : SvmMetaPres (m >>= f) :=
  fun s b s' h => by rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨a, s1, h1, h2⟩; exact (hm _ _ _ h1).trans (hf a _ _ _ h2)
private theorem SvmMetaPres.ite {α} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : SvmMetaPres a) (hb : SvmMetaPres b) : SvmMetaPres (if p then a else b) := by split <;> assumption
private theorem SvmMetaPres.ite_jp {α β} (p : Prop) [Decidable p] {a : SolanaM α} {b : α} {k : α → SolanaM β}
    (ha : SvmMetaPres a) (hk : ∀ x, SvmMetaPres (k x)) : SvmMetaPres (if p then a >>= k else k b) := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte]
  · exact SvmMetaPres.bind ha hk
  · exact hk b
private theorem SvmMetaPres.if_bind {α β} (p : Prop) [Decidable p] {a b : SolanaM α} {k : α → SolanaM β}
    (ha : SvmMetaPres a) (hb : SvmMetaPres b) (hk : ∀ x, SvmMetaPres (k x)) :
    SvmMetaPres (if p then a >>= k else b >>= k) := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte]
  · exact SvmMetaPres.bind ha hk
  · exact SvmMetaPres.bind hb hk
private theorem SvmMetaPres.storeU64 (p o v : UInt64) : SvmMetaPres (storeU64 p o v) := fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl⟩
private theorem SvmMetaPres.storeU8 (p o : UInt64) (v : UInt8) : SvmMetaPres (storeU8 p o v) := fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl⟩
private theorem SvmMetaPres.loadU64 (p o : UInt64) : SvmMetaPres (loadU64 p o) := SvmMetaPres.of_pureM (PureM.loadU64 p o)
private theorem SvmMetaPres.loadU32 (p o : UInt64) : SvmMetaPres (loadU32 p o) := SvmMetaPres.of_pureM (PureM.loadU32 p o)
private theorem SvmMetaPres.loadU16 (p o : UInt64) : SvmMetaPres (loadU16 p o) := SvmMetaPres.of_pureM (PureM.loadU16 p o)
private theorem SvmMetaPres.loadU8 (p o : UInt64) : SvmMetaPres (loadU8 p o) := SvmMetaPres.of_pureM (PureM.loadU8 p o)
private theorem SvmMetaPres.require (c : Bool) (e : UInt64) : SvmMetaPres (SolanaM.require c e) := SvmMetaPres.of_pureM (PureM.require c e)
private theorem SvmMetaPres.cadd (a b : UInt64) : SvmMetaPres (checkedAdd64 a b) := SvmMetaPres.of_pureM (PureM.checkedAdd64 a b)
private theorem SvmMetaPres.csub (a b : UInt64) : SvmMetaPres (checkedSub64 a b) := SvmMetaPres.of_pureM (PureM.checkedSub64 a b)
private theorem SvmMetaPres.md (a b d : UInt64) : SvmMetaPres (Math.mulDiv64 a b d) := SvmMetaPres.of_pm (MathSpecs.mulDiv64_preservesMeta a b d)
private theorem SvmMetaPres.mdc (a b d : UInt64) : SvmMetaPres (Math.mulDiv64Ceil a b d) := SvmMetaPres.of_pm (MathSpecs.mulDiv64Ceil_preservesMeta a b d)
private theorem SvmMetaPres.add64 (b o d : UInt64) : SvmMetaPres (Program.addU64At b o d) :=
  SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.cadd _ _) fun _ => SvmMetaPres.storeU64 _ _ _
private theorem SvmMetaPres.sub64 (b o d : UInt64) : SvmMetaPres (Program.subU64At b o d) :=
  SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.csub _ _) fun _ => SvmMetaPres.storeU64 _ _ _

private theorem computeMarginWithFloor_pres (effQty markPrice bps floor : UInt64) :
    SvmMetaPres (Program.computeMarginWithFloor effQty markPrice bps floor) := by
  unfold Program.computeMarginWithFloor Program.computeMarginReq
  exact SvmMetaPres.ite _ (SvmMetaPres.pure _) <|
    SvmMetaPres.bind (SvmMetaPres.ite _ (SvmMetaPres.pure _)
      (SvmMetaPres.bind (SvmMetaPres.mdc _ _ _) fun _ => SvmMetaPres.mdc _ _ _)) fun _ => SvmMetaPres.pure _

private theorem mulDiv64Sat_pres (a b d : UInt64) : SvmMetaPres (Program.mulDiv64Sat a b d) :=
  SvmMetaPres.ite _ (SvmMetaPres.pure _) (SvmMetaPres.md _ _ _)

private theorem mulDiv64CeilSat_pres (a b d : UInt64) : SvmMetaPres (Program.mulDiv64CeilSat a b d) := by
  unfold Program.mulDiv64CeilSat
  exact SvmMetaPres.ite _ (SvmMetaPres.pure _) (SvmMetaPres.bind (SvmMetaPres.md _ _ _) fun _ =>
    SvmMetaPres.ite _ (SvmMetaPres.pure _) (SvmMetaPres.ite _
      (SvmMetaPres.ite _ (SvmMetaPres.pure _) (SvmMetaPres.pure _))
      (SvmMetaPres.ite _ (SvmMetaPres.pure _) (SvmMetaPres.pure _))))

private theorem subU64At_meta {b o d : UInt64} {s s' : SvmState} (h : Program.subU64At b o d s = .ok () s') : SvmMetaEq s s' :=
  SvmMetaPres.sub64 b o d s () s' h
private theorem addU64At_meta {b o d : UInt64} {s s' : SvmState} (h : Program.addU64At b o d s = .ok () s') : SvmMetaEq s s' :=
  SvmMetaPres.add64 b o d s () s' h
private theorem mulDiv64_meta (a b d ret : UInt64) (s s' : SvmState) (h : Math.mulDiv64 a b d s = .ok ret s') : SvmMetaEq s s' :=
  SvmMetaPres.md a b d s ret s' h

private theorem realizeFrontedPnl_pres (dData mData fData posPnl rPool totPnl availIns : UInt64) :
    SvmMetaPres (Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns) := by
  intro s r s' h
  unfold Program.realizeFrontedPnl at h
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨_, _, h⟩
  rcases ite_sol_cases h with hDo | hRet
  · have h1Ex : ∃ s1, SvmMetaEq s s1 ∧
        (if (posPnl - if posPnl < rPool then posPnl else rPool) > 0 then do
            Program.subU64At mData MktOff.insurance (posPnl - if posPnl < rPool then posPnl else rPool)
            Program.subU64At dData DexOff.totalInsurance (posPnl - if posPnl < rPool then posPnl else rPool)
            Program.addU64At mData MktOff.insFronted (posPnl - if posPnl < rPool then posPnl else rPool)
            storeU64 mData MktOff.cumFronted ((← loadU64 mData MktOff.cumFronted) + (posPnl - if posPnl < rPool then posPnl else rPool))
            Program.addU64At fData PflOff.capital posPnl
            Program.addU64At dData DexOff.totalCapital posPnl
            Program.subU64At mData MktOff.totalPosPnl posPnl
            pure 0
          else do
            Program.addU64At fData PflOff.capital posPnl
            Program.addU64At dData DexOff.totalCapital posPnl
            Program.subU64At mData MktOff.totalPosPnl posPnl
            pure 0) s1 = .ok r s' := by
      by_cases hR : (if posPnl < rPool then posPnl else rPool) > 0
      · simp only [hR, ↓reduceIte] at hDo
        rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sa, ha, hDo⟩
        rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sb, hb, hDo⟩
        exact ⟨sb, (subU64At_meta ha).trans (subU64At_meta hb), hDo⟩
      · simp only [hR, ↓reduceIte] at hDo
        exact ⟨s, SvmMetaEq.refl _, hDo⟩
    rcases h1Ex with ⟨s1, m1, hDo⟩
    have h2 : ∃ s2, SvmMetaEq s1 s2 ∧
        (Program.addU64At fData PflOff.capital posPnl >>= fun _ =>
          Program.addU64At dData DexOff.totalCapital posPnl >>= fun _ =>
          Program.subU64At mData MktOff.totalPosPnl posPnl >>= fun _ => pure 0) s2 = .ok r s' := by
      by_cases hI : (posPnl - if posPnl < rPool then posPnl else rPool) > 0
      · simp only [hI, ↓reduceIte] at hDo
        rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sa, ha, hDo⟩
        rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sb, hb, hDo⟩
        rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sc, hc, hDo⟩
        have hDo := bind_loadU64_ok hDo
        rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sd, hd, ht⟩
        exact ⟨sd, (((subU64At_meta ha).trans (subU64At_meta hb)).trans (addU64At_meta hc)).trans (SvmMetaPres.storeU64 _ _ _ _ _ _ hd), ht⟩
      · simp only [hI, ↓reduceIte] at hDo
        exact ⟨s1, SvmMetaEq.refl _, hDo⟩
    rcases h2 with ⟨s2, m2, hDo⟩
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sa, ha, hDo⟩
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sb, hb, hDo⟩
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sc, hc, hR⟩
    rw [pure_ok_iff] at hR; rcases hR with ⟨_, rfl⟩
    exact (m1.trans m2).trans (((addU64At_meta ha).trans (addU64At_meta hb)).trans (subU64At_meta hc))
  · rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩; exact SvmMetaEq.refl _

private theorem realizeWinnerPnl_pres (dData mData fData posPnl : UInt64) :
    SvmMetaPres (Program.realizeWinnerPnl dData mData fData posPnl) := by
  intro s r s' h
  unfold Program.realizeWinnerPnl at h
  rcases ite_sol_cases h with h0 | h1
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, rfl⟩; exact SvmMetaEq.refl _
  · have h1 := bind_loadU64_ok h1; have h1 := bind_loadU64_ok h1; have h1 := bind_loadU8_ok h1
    rcases ite_sol_cases h1 with hNotAct | hNorm
    · rw [pure_ok_iff] at hNotAct; rcases hNotAct with ⟨_, rfl⟩; exact SvmMetaEq.refl _
    · rcases ite_sol_cases hNorm with hFull | hFront
      · rw [bind_ok_iff] at hFull; rcases hFull with ⟨_, a, ha, hFull⟩
        rw [bind_ok_iff] at hFull; rcases hFull with ⟨_, b, hb, hFull⟩
        rw [bind_ok_iff] at hFull; rcases hFull with ⟨_, c, hc, hFull⟩
        rw [bind_ok_iff] at hFull; rcases hFull with ⟨_, d, hd, hFull⟩
        rw [bind_ok_iff] at hFull; rcases hFull with ⟨_, e, he, hRet⟩
        rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩
        exact (((((subU64At_meta ha).trans (subU64At_meta hb)).trans (addU64At_meta hc)).trans
          (addU64At_meta hd)).trans (subU64At_meta he))
      · have hFront := bind_loadU16_ok hFront
        rcases ite_sol_cases hFront with hFr | hPend
        · have hFr := bind_loadU64_ok hFr; have hFr := bind_loadU64_ok hFr
          rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hFr with ⟨nav, _, hFr⟩
          by_cases hFullCap : ((s.readU16 (mData + MktOff.maxFrontBps)).toUInt64 == BPS_DEN) = true
          · simp only [hFullCap, ↓reduceIte] at hFr
            rw [pure_bind] at hFr; exact realizeFrontedPnl_pres _ _ _ _ _ _ _ _ _ _ hFr
          · simp only [hFullCap, Bool.false_eq_true, ↓reduceIte] at hFr
            rw [bind_ok_iff] at hFr; rcases hFr with ⟨capIns, s1, hMd, hRF⟩
            exact (mulDiv64_meta _ _ _ _ _ _ hMd).trans (realizeFrontedPnl_pres _ _ _ _ _ _ _ _ _ _ hRF)
        · rw [pure_ok_iff] at hPend; rcases hPend with ⟨_, rfl⟩; exact SvmMetaEq.refl _

private theorem syncLegMargins_pres (mData fData slotIdx curSlot : UInt64) :
    SvmMetaPres (Program.syncLegMargins mData fData slotIdx curSlot) := by
  unfold Program.syncLegMargins Program.legEffectiveQty
  exact SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
      SvmMetaPres.ite _ (SvmMetaPres.pure _) (SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.md _ _ _)) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (computeMarginWithFloor_pres _ _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (computeMarginWithFloor_pres _ _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.cadd _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.cadd _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.storeU8 _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.storeU8 _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.ite _
      (SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.sub64 _ _ _) fun _ => SvmMetaPres.add64 _ _ _)
      (SvmMetaPres.ite _
        (SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.ite _
          (SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.add64 _ _ _) fun _ => SvmMetaPres.storeU64 _ _ _)
          (SvmMetaPres.pure _))
        (SvmMetaPres.pure _))

private theorem settleAndRefreshLeg_meta (dData mData fData slotIdx curSlot : UInt64) (allowBankrupt : Bool) :
    SvmMetaPres (Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt) := by
  have hCr : ∀ a, SvmMetaPres (Program.creditMarketFromLoser dData mData a) := fun a st r st' hc => by
    unfold Program.creditMarketFromLoser at hc
    have hc := bind_loadU64_ok hc
    have h1 : ∃ s1, SvmMetaEq st s1 ∧
        (if a - (if a < st.readU64 (mData + MktOff.insFronted) then a else st.readU64 (mData + MktOff.insFronted)) > 0 then
          Program.addU64At mData MktOff.realizedPool (a - (if a < st.readU64 (mData + MktOff.insFronted) then a else st.readU64 (mData + MktOff.insFronted))) >>= fun _ =>
          Program.addU64At dData DexOff.totalResidual (a - (if a < st.readU64 (mData + MktOff.insFronted) then a else st.readU64 (mData + MktOff.insFronted)))
        else pure ()) s1 = .ok r st' := by
      by_cases hRep : (if a < st.readU64 (mData + MktOff.insFronted) then a else st.readU64 (mData + MktOff.insFronted)) > 0
      · simp only [hRep, ↓reduceIte] at hc
        rw [bind_ok_iff] at hc; rcases hc with ⟨_, s1, h1, hc⟩
        rw [bind_ok_iff] at hc; rcases hc with ⟨_, s2, h2, hc⟩
        rw [bind_ok_iff] at hc; rcases hc with ⟨_, s3, h3, hc⟩
        have hc := bind_loadU64_ok hc
        rw [bind_ok_iff] at hc; rcases hc with ⟨_, s4, h4, hTail⟩
        exact ⟨s4, (((subU64At_meta h1).trans (addU64At_meta h2)).trans (addU64At_meta h3)).trans
          (SvmMetaPres.storeU64 _ _ _ _ _ _ h4), hTail⟩
      · simp only [hRep, ↓reduceIte] at hc; exact ⟨st, SvmMetaEq.refl _, hc⟩
    rcases h1 with ⟨s1, hs1, hTail⟩
    by_cases hToR : a - (if a < st.readU64 (mData + MktOff.insFronted) then a else st.readU64 (mData + MktOff.insFronted)) > 0
    · simp only [hToR, ↓reduceIte] at hTail
      exact hs1.trans ((SvmMetaPres.bind (SvmMetaPres.add64 _ _ _) fun _ => SvmMetaPres.add64 _ _ _) s1 r st' hTail)
    · simp only [hToR, ↓reduceIte] at hTail; exact hs1.trans (SvmMetaPres.pure () s1 r st' hTail)
  have hWo : ∀ sf', SvmMetaPres (Program.writeOffShortfall dData mData sf' allowBankrupt) := fun sf' => by
    unfold Program.writeOffShortfall
    have hAfter : SvmMetaPres (do
        let buf ← loadU64 mData MktOff.buffer
        let c := if sf' < buf then sf' else buf
        if c > 0 then
          Program.subU64At mData MktOff.buffer c
          Program.subU64At dData DexOff.totalBuffer c
          storeU64 mData MktOff.cumBadDebtPaid ((← loadU64 mData MktOff.cumBadDebtPaid) + c)
          Program.creditMarketFromLoser dData mData c
        pure sf') :=
      SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun buf =>
      let c := if sf' < buf then sf' else buf
      SvmMetaPres.ite (c > 0)
        (SvmMetaPres.bind (SvmMetaPres.sub64 _ _ _) fun _ =>
         SvmMetaPres.bind (SvmMetaPres.sub64 _ _ _) fun _ =>
         SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
         SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ =>
         SvmMetaPres.bind (hCr _) fun _ => SvmMetaPres.pure _)
        (SvmMetaPres.pure _)
    exact SvmMetaPres.ite _ (SvmMetaPres.pure _) <|
      SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.fail _) fun _ => hAfter) hAfter
  have hCg : ∀ p g, SvmMetaPres (Program.creditSatGain mData p g) := fun _ _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.pure _
  have hFw : ∀ lp pp loss, SvmMetaPres (Program.settleFirewallLoss dData mData fData lp pp loss allowBankrupt) := fun lp pp loss => by
    unfold Program.settleFirewallLoss
    have hK3 : ∀ (capDeb sf' : UInt64), SvmMetaPres (if capDeb > 0 then (do
        Program.subU64At dData DexOff.totalCapital capDeb
        Program.creditMarketFromLoser dData mData capDeb
        pure (pp - if loss < pp then loss else pp, sf')) else pure (pp - if loss < pp then loss else pp, sf')) :=
      fun _ _ => SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.sub64 _ _ _) fun _ =>
        SvmMetaPres.bind (hCr _) fun _ => SvmMetaPres.pure _) (SvmMetaPres.pure _)
    have hK2 : ∀ (freeCap legLock : UInt64), SvmMetaPres (
        let pnlB := if loss < pp then loss else pp
        let rem1 := loss - pnlB
        let freeDeb := if rem1 < freeCap then rem1 else freeCap
        let rem2 := rem1 - freeDeb
        let lockDeb := if rem2 < legLock then rem2 else legLock
        let jp := fun (_ : Unit) => do
          let sf' ← Program.writeOffShortfall dData mData (rem2 - lockDeb) allowBankrupt
          let capDeb := freeDeb + lockDeb
          if capDeb > 0 then (do Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb; pure (pp - pnlB, sf'))
          else pure (pp - pnlB, sf')
        if lockDeb > 0 then (do storeU64 lp LegOff.lockedMm (legLock - lockDeb); let r ← Program.subU64At fData PflOff.totalLockedMm lockDeb; jp r)
        else jp ()) := fun _ _ =>
      let hjp : ∀ _ : Unit, SvmMetaPres _ := fun _ => SvmMetaPres.bind (hWo _) fun sf' => hK3 _ sf'
      SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.sub64 _ _ _) hjp) (hjp ())
    have hK1 : SvmMetaPres (
        let pnlB := if loss < pp then loss else pp
        let rem1 := loss - pnlB
        do let freeCap ← loadU64 fData PflOff.capital
           let freeDeb := if rem1 < freeCap then rem1 else freeCap
           let jp := fun (_ : Unit) => do
             let legLock ← loadU64 lp LegOff.lockedMm
             let rem2 := rem1 - freeDeb
             let lockDeb := if rem2 < legLock then rem2 else legLock
             let jp2 := fun (_ : Unit) => do
               let sf' ← Program.writeOffShortfall dData mData (rem2 - lockDeb) allowBankrupt
               let capDeb := freeDeb + lockDeb
               if capDeb > 0 then (do Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb; pure (pp - pnlB, sf'))
               else pure (pp - pnlB, sf')
             if lockDeb > 0 then (do storeU64 lp LegOff.lockedMm (legLock - lockDeb); let r ← Program.subU64At fData PflOff.totalLockedMm lockDeb; jp2 r)
             else jp2 ()
           if freeDeb > 0 then (do let r ← storeU64 fData PflOff.capital (freeCap - freeDeb); jp r) else jp ()) :=
      SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun freeCap =>
        let hjp : ∀ _ : Unit, SvmMetaPres _ := fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun legLock => hK2 freeCap legLock
        SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) hjp) (hjp ())
    exact SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.sub64 _ _ _) fun _ => hK1) hK1
  have hTail : ∀ pp sh : UInt64, SvmMetaPres (do
      let pp' ← Program.realizeWinnerPnl dData mData fData pp
      storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl pp'
      Program.syncLegMargins mData fData slotIdx curSlot
      pure sh) := fun _ _ =>
    SvmMetaPres.bind (realizeWinnerPnl_pres _ _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ =>
    SvmMetaPres.bind (syncLegMargins_pres _ _ _ _) fun _ => SvmMetaPres.pure _
  unfold Program.settleAndRefreshLeg
  exact SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.ite _
      (SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun kSide =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       let hJp2 := fun (_ : Unit) (pp sh : UInt64) => SvmMetaPres.bind (SvmMetaPres.storeU64 (Program.legPtrAt fData slotIdx) LegOff.entryK kSide) fun _ => hTail pp sh
       SvmMetaPres.ite _
         (SvmMetaPres.bind (mulDiv64Sat_pres _ _ _) fun _ => SvmMetaPres.bind (hCg _ _) fun pp => hJp2 () pp 0)
         (SvmMetaPres.ite _
           (SvmMetaPres.bind (mulDiv64CeilSat_pres _ _ _) fun _ =>
            SvmMetaPres.bind (hFw _ _ _) fun ⟨pp', sf'⟩ =>
            SvmMetaPres.ite _
              (SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ =>
               SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
               SvmMetaPres.ite _
                 (SvmMetaPres.bind (SvmMetaPres.storeU8 _ _ _) fun _ => hJp2 () pp' sf')
                 (hJp2 () pp' sf'))
              (hJp2 () pp' sf'))
           (hJp2 () _ 0)))
      (hTail _ 0)

private theorem checkAllLegsFreshLoop_meta (fData freshCtx curSlot idx : UInt64) (requireLocked : Bool) :
    SvmMetaPres (Program.checkAllLegsFreshLoop fData freshCtx curSlot idx requireLocked) := by
  have hDL : ∀ a, SvmMetaPres (AccountView.dataLen a) := fun _ _ _ _ hdl => by
    unfold AccountView.dataLen rawLoadU64 at hdl; cases hdl; exact ⟨rfl, rfl, rfl⟩
  have hVerMkt : ∀ lp mkt progId, SvmMetaPres (Program.verifyLegFreshAgainstMkt fData lp mkt progId curSlot requireLocked) := fun _ _ _ =>
    SvmMetaPres.bind (SvmMetaPres.of_pureM (pureM_prog_requireKeyEq _ _ _)) fun _ =>
    SvmMetaPres.bind (hDL _) fun _ => SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU32 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ =>
    SvmMetaPres.ite _
      (SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.md _ _ _) fun _ => SvmMetaPres.bind (computeMarginWithFloor_pres _ _ _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.require _ _)
      (SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (mulDiv64CeilSat_pres _ _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.cadd _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.cadd _ _) fun _ => SvmMetaPres.require _ _)
  have hVerCtx : ∀ lp, SvmMetaPres (Program.verifyLegMktFresh fData lp freshCtx curSlot requireLocked) := fun lp =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun progId => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun mktArr =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun nArr => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun trailStart =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun trailCnt =>
    let hJp2 : ∀ mFound : UInt64, SvmMetaPres (do SolanaM.require (mFound != 0) PErr.stalePortfolioLeg; Program.verifyLegFreshAgainstMkt fData lp mFound progId curSlot requireLocked) :=
      fun mFound => SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => hVerMkt lp mFound progId
    let hJp1 : ∀ m1 : UInt64, SvmMetaPres _ := fun m1 =>
      SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.pure m1) hJp2)
        (SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.of_pureM (findMktInTrailLoop_pure trailStart (lp + LegOff.market) trailCnt)) hJp2)
          (SvmMetaPres.bind (SvmMetaPres.pure 0) hJp2))
    SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.of_pureM (findMktInArrLoop_pure mktArr (lp + LegOff.market) 0 nArr)) hJp1)
      (SvmMetaPres.bind (SvmMetaPres.pure 0) hJp1)
  suffices ∀ n : Nat, ∀ i : UInt64, (MAX_LEGS - i).toNat = n → SvmMetaPres (Program.checkAllLegsFreshLoop fData freshCtx curSlot i requireLocked) from
    this (MAX_LEGS - idx).toNat idx rfl
  intro n; induction n with
  | zero =>
    intro i hn; unfold Program.checkAllLegsFreshLoop
    by_cases hge : i ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte]; exact SvmMetaPres.pure ()
    · exfalso; have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr h)
      rw [u64_sub_toNat_noWrap (by omega)] at hn; omega
  | succ k ih =>
    intro i hn; unfold Program.checkAllLegsFreshLoop
    by_cases hge : i ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte]; exact SvmMetaPres.pure ()
    · simp only [hge, ↓reduceDIte]
      have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr h)
      have hSub : (MAX_LEGS - (i + 1)).toNat = k := by
        have h1 : (1 : UInt64).toNat = 1 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl
        have hAdd : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
        rw [u64_sub_toNat_noWrap (by omega)] at hn; rw [u64_sub_toNat_noWrap (by omega), hAdd]; omega
      let hNext := ih (i + 1) hSub
      let hFresh := SvmMetaPres.ite (freshCtx != 0) (SvmMetaPres.bind (hVerCtx (Program.legPtrAt fData i)) fun _ => hNext) hNext
      exact SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ =>
        SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ => SvmMetaPres.ite _
          (SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ =>
           SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
             SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => hFresh) hFresh)
          hNext) hNext

private theorem getClockSlot_meta {curSlot : UInt64} {s s' : SvmState}
    (h : Program.getClockSlot s = .ok curSlot s') : SvmMetaEq s s' := by
  unfold Program.getClockSlot at h
  rw [bind_ok_iff] at h; rcases h with ⟨buf, s1, hAl, h⟩
  rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨_, rfl⟩
  rw [bind_ok_iff] at h; rcases h with ⟨rc, s2, hSys, h⟩
  rcases bind_require_ok h with ⟨_, hLd⟩
  rw [loadU64_ok_iff] at hLd; rcases hLd with ⟨_, rfl⟩
  unfold sysGetClock at hSys; split at hSys <;> (cases hSys; exact ⟨rfl, rfl, rfl⟩)

private theorem creditMarketFromLoser_writes (dData mData capDeb : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hOk : Program.creditMarketFromLoser dData mData capDeb s = .ok () s') :
    s'.stackSp = s.stackSp ∧
    memEqOutside s'.mem s.mem (fun x =>
      inSpan dData DexOff.size x ∨
      inSpan (mData + MktOff.insFronted) 8 x ∨
      inSpan (mData + MktOff.insurance) 8 x ∨
      inSpan (mData + MktOff.cumRepaid) 8 x ∨
      inSpan (mData + MktOff.realizedPool) 8 x) := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.creditMarketFromLoser at hOk
  have hOk := bind_loadU64_ok hOk
  have h1 : ∃ s1, s1.stackSp = s.stackSp ∧
      memEqOutside s1.mem s.mem (fun x =>
        inSpan dData DexOff.size x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨
        inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x) ∧
      (if capDeb - (if capDeb < s.readU64 (mData + MktOff.insFronted) then capDeb else s.readU64 (mData + MktOff.insFronted)) > 0 then
        Program.addU64At mData MktOff.realizedPool (capDeb - (if capDeb < s.readU64 (mData + MktOff.insFronted) then capDeb else s.readU64 (mData + MktOff.insFronted))) >>= fun _ =>
        Program.addU64At dData DexOff.totalResidual (capDeb - (if capDeb < s.readU64 (mData + MktOff.insFronted) then capDeb else s.readU64 (mData + MktOff.insFronted)))
      else pure ()) s1 = .ok () s' := by
    rcases ite_sol_cases hOk with hRep | hNo
    · rw [bind_ok_iff] at hRep; rcases hRep with ⟨_, s1, ha, hRep⟩
      rw [bind_ok_iff] at hRep; rcases hRep with ⟨_, s2, hb, hRep⟩
      rw [bind_ok_iff] at hRep; rcases hRep with ⟨_, s3, hc, hRep⟩
      have hRep := bind_loadU64_ok hRep
      rw [bind_ok_iff] at hRep; rcases hRep with ⟨_, s4, hSt, hTail⟩
      rw [storeU64_ok_iff] at hSt; subst s4
      have ⟨ma, spa, _⟩ := subU64At_step hm (by decide) ha
      have ⟨mb, spb, _⟩ := addU64At_step hm (by decide) hb
      have ⟨mc, spc, _⟩ := addU64At_step hd (by decide) hc
      refine ⟨s3.writeU64 (mData + MktOff.cumRepaid) _, ?_, fun x hx => ?_, hTail⟩
      · change s3.stackSp = s.stackSp; rw [spc, spb, spa]
      rw [mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.cumRepaid (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr h)))),
          mc x (fun h => hx (Or.inl (hd.inSpan_sub (by decide) h))),
          mb x (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
          ma x (fun h => hx (Or.inr (Or.inl h)))]
    · exact ⟨s, rfl, memEqOutside_refl _ _, hNo⟩
  rcases h1 with ⟨s1, sp1, m1, hOk⟩
  rcases ite_sol_cases hOk with hToR | hNo
  · rw [bind_ok_iff] at hToR; rcases hToR with ⟨_, s2, ha, hb⟩
    have ⟨ma, spa, _⟩ := addU64At_step hm (by decide) ha
    have ⟨mb, spb, _⟩ := addU64At_step hd (by decide) hb
    have hM1' : memEqOutside s1.mem s.mem (fun x =>
        inSpan dData DexOff.size x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨
        inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x ∨
        inSpan (mData + MktOff.realizedPool) 8 x) := fun x hx =>
      m1 x fun h => h.elim (fun h1 => hx (Or.inl h1)) fun h => h.elim (fun h2 => hx (Or.inr (Or.inl h2)))
        fun h => h.elim (fun h3 => hx (Or.inr (Or.inr (Or.inl h3)))) fun h4 => hx (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    refine ⟨by rw [spb, spa, sp1], fun x hx => ?_⟩
    rw [mb x (fun h => hx (Or.inl (hd.inSpan_sub (by decide) h))),
        ma x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr h))))),
        hM1' x hx]
  · rw [pure_ok_iff] at hNo; rcases hNo with ⟨_, rfl⟩
    exact ⟨sp1, fun x hx => m1 x fun h => h.elim (fun h1 => hx (Or.inl h1)) fun h => h.elim (fun h2 => hx (Or.inr (Or.inl h2)))
      fun h => h.elim (fun h3 => hx (Or.inr (Or.inr (Or.inl h3)))) fun h4 => hx (Or.inr (Or.inr (Or.inr (Or.inl h4))))⟩

private theorem writeOffShortfall_writes (dData mData sf ret : UInt64) (ab : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hOk : Program.writeOffShortfall dData mData sf ab s = .ok ret s') :
    ret = sf ∧ s'.stackSp = s.stackSp ∧
    memEqOutside s'.mem s.mem (fun x =>
      inSpan dData DexOff.size x ∨
      inSpan (mData + MktOff.buffer) 8 x ∨
      inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨
      inSpan (mData + MktOff.insFronted) 8 x ∨
      inSpan (mData + MktOff.insurance) 8 x ∨
      inSpan (mData + MktOff.cumRepaid) 8 x ∨
      inSpan (mData + MktOff.realizedPool) 8 x) := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.writeOffShortfall at hOk
  by_cases h0 : (sf == 0) = true
  · simp only [h0, ↓reduceIte, pure_ok_iff] at hOk; rcases hOk with ⟨hEq, rfl⟩
    have hSf0 : sf = 0 := beq_iff_eq.mp h0
    exact ⟨by rw [hEq, hSf0], rfl, memEqOutside_refl _ _⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hAb : (!ab) = true
    · simp only [hAb, ↓reduceIte] at hOk; unfold SolanaM.fail at hOk; cases hOk
    · simp only [hAb, Bool.false_eq_true, ↓reduceIte] at hOk
      have hOk := bind_loadU64_ok hOk
      by_cases hC : (if sf < s.readU64 (mData + MktOff.buffer) then sf else s.readU64 (mData + MktOff.buffer)) > 0
      · simp only [hC, ↓reduceIte] at hOk
        rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, sa, ha, hB⟩
        rw [bind_ok_iff] at hB; rcases hB with ⟨_, sb, hb, hc⟩
        have hc := bind_loadU64_ok hc
        rw [bind_ok_iff] at hc; rcases hc with ⟨_, sc, hSt, hB⟩
        rw [storeU64_ok_iff] at hSt; subst sc
        rw [bind_ok_iff] at hB; rcases hB with ⟨_, sd, hCr, hRet⟩
        rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, rfl⟩
        have ⟨ma, spa, _⟩ := subU64At_step hm (by decide) ha
        have ⟨mb, spb, _⟩ := subU64At_step hd (by decide) hb
        have ⟨spCr, mCr⟩ := creditMarketFromLoser_writes dData mData _ _ _ hd hm hCr
        refine ⟨rfl, ?_, fun x hx => ?_⟩
        · rw [spCr]; change (sb.writeU64 (mData + MktOff.cumBadDebtPaid) _).stackSp = s.stackSp
          simp only [writeU64_stackSp]; rw [spb, spa]
        · rw [mCr x (fun h => hx (h.elim Or.inl fun h2 => Or.inr (Or.inr (Or.inr h2)))),
              mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.cumBadDebtPaid (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
              mb x (fun h => hx (Or.inl (hd.inSpan_sub (by decide) h))),
              ma x (fun h => hx (Or.inr (Or.inl h)))]
      · simp only [hC, ↓reduceIte, pure_ok_iff] at hOk; rcases hOk with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, memEqOutside_refl _ _⟩

private theorem settleFirewallLoss_tail
    (dData mData fData lp posPnl1 freeDeb lockDeb rem3 pp' sf' : UInt64) (ab : Bool) (sc s1 : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hLpV : SpanValid lp PflOff.legStride) (_hDisjHdrLp : spansDisjoint fData PflOff.headerSize lp PflOff.legStride)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hDL : spansDisjoint dData DexOff.size lp PflOff.legStride)
    (hML : spansDisjoint mData MktOff.size lp PflOff.legStride)
    (hFw : (do
      let sf ← Program.writeOffShortfall dData mData rem3 ab
      let capDeb := freeDeb + lockDeb
      if capDeb > 0 then
        Program.subU64At dData DexOff.totalCapital capDeb
        Program.creditMarketFromLoser dData mData capDeb
      return (posPnl1, sf)) sc = .ok (pp', sf') s1) :
    pp' = posPnl1 ∧ sf' = rem3 ∧ s1.stackSp = sc.stackSp ∧
    s1.readU64 (fData + PflOff.capital) = sc.readU64 (fData + PflOff.capital) ∧
    s1.readU64 (lp + LegOff.lockedMm) = sc.readU64 (lp + LegOff.lockedMm) ∧
    memEqOutside s1.mem sc.mem (fun x =>
      inSpan dData DexOff.size x ∨ inSpan (mData + MktOff.buffer) 8 x ∨
      inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨
      inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x ∨
      inSpan (mData + MktOff.realizedPool) 8 x) := by
  rw [bind_ok_iff] at hFw; rcases hFw with ⟨sfW, sd, hWo, hFw⟩
  have ⟨hSfWEq, spWo, mWo⟩ := writeOffShortfall_writes dData mData rem3 sfW ab sc sd hd hm hWo
  subst sfW
  have hSdCap : sd.readU64 (fData + PflOff.capital) = sc.readU64 (fData + PflOff.capital) :=
    hf.memEqOutside_readU64 (by decide) (memEqOutside_weaken mWo fun _ h => Or.inr h) fun _ hx hr => by
      rcases hr with h | h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDF (hf.inSpan_sub (by decide) hx) h
      all_goals exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
  have hSdLock : sd.readU64 (lp + LegOff.lockedMm) = sc.readU64 (lp + LegOff.lockedMm) :=
    hLpV.memEqOutside_readU64 (by decide) (memEqOutside_weaken mWo fun _ h => Or.inr h) fun _ hx hr => by
      rcases hr with h | h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDL (hLpV.inSpan_sub (by decide) hx) h
      all_goals exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
  have ⟨hPpEq, hSfEq, mCap, spCap⟩ : pp' = posPnl1 ∧ sf' = rem3 ∧ memEqOutside s1.mem sd.mem (fun x =>
      inSpan dData DexOff.size x ∨ inSpan (mData + MktOff.buffer) 8 x ∨
      inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨
      inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x ∨
      inSpan (mData + MktOff.realizedPool) 8 x) ∧ s1.stackSp = sd.stackSp := by
    by_cases hCdPos : freeDeb + lockDeb > 0
    · simp only [hCdPos, ↓reduceIte, bind_ok_iff] at hFw
      rcases hFw with ⟨_, sa', ha', _, se, hb', hRet⟩
      rw [pure_ok_iff] at hRet; rcases hRet with ⟨hRetEq, rfl⟩
      have ⟨ma', spa', _⟩ := subU64At_step hd (by decide) ha'
      have ⟨spCr, mCr⟩ := creditMarketFromLoser_writes dData mData _ _ _ hd hm hb'
      refine ⟨congrArg Prod.fst hRetEq, congrArg Prod.snd hRetEq, fun x hx => ?_, by rw [spCr, ← spa']⟩
      rw [mCr x (fun h => hx (h.elim Or.inl fun h2 => Or.inr (Or.inr (Or.inr h2)))),
          ma' x (fun h => hx (Or.inl (hd.inSpan_sub (by decide) h)))]
    · simp only [hCdPos, ↓reduceIte, pure_ok_iff] at hFw
      rcases hFw with ⟨hRetEq, rfl⟩
      exact ⟨congrArg Prod.fst hRetEq, congrArg Prod.snd hRetEq, memEqOutside_refl _ _, rfl⟩
  refine ⟨hPpEq, hSfEq, by rw [spCap, spWo], ?_, ?_, fun x hx => ?_⟩
  · rw [← hSdCap]
    exact hf.memEqOutside_readU64 (by decide) (memEqOutside_weaken mCap fun _ h => Or.inr h) fun _ hx hr => by
      rcases hr with h | h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDF (hf.inSpan_sub (by decide) hx) h
      all_goals exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
  · rw [← hSdLock]
    exact hLpV.memEqOutside_readU64 (by decide) (memEqOutside_weaken mCap fun _ h => Or.inr h) fun _ hx hr => by
      rcases hr with h | h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDL (hLpV.inSpan_sub (by decide) hx) h
      all_goals exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
  · rw [mCap x hx, mWo x hx]

private theorem settleFirewallLoss_exact
    (dData mData fData lp posPnl loss pp' sf' : UInt64) (ab : Bool) (s s1 : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hLpV : SpanValid lp PflOff.legStride)
    (hDisjHdrLp : spansDisjoint fData PflOff.headerSize lp PflOff.legStride)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hDL : spansDisjoint dData DexOff.size lp PflOff.legStride)
    (hML : spansDisjoint mData MktOff.size lp PflOff.legStride)
    (hFw : Program.settleFirewallLoss dData mData fData lp posPnl loss ab s = .ok (pp', sf') s1) :
    s1.stackSp = s.stackSp ∧
    memEqOutside s1.mem s.mem (fun x =>
      inSpan dData DexOff.size x ∨
      inSpan (mData + MktOff.totalPosPnl) 8 x ∨
      inSpan (mData + MktOff.buffer) 8 x ∨
      inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨
      inSpan (mData + MktOff.insFronted) 8 x ∨
      inSpan (mData + MktOff.insurance) 8 x ∨
      inSpan (mData + MktOff.cumRepaid) 8 x ∨
      inSpan (mData + MktOff.realizedPool) 8 x ∨
      inSpan (fData + PflOff.capital) 8 x ∨
      inSpan (fData + PflOff.totalLockedMm) 8 x ∨
      inSpan (lp + LegOff.lockedMm) 8 x) ∧
    (loss.toNat ≤ (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat + posPnl.toNat →
      sf' = 0 ∧
      (s1.readU64 (fData + PflOff.capital)).toNat + (s1.readU64 (lp + LegOff.lockedMm)).toNat + pp'.toNat =
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat + posPnl.toNat - loss.toNat) := by
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  let pnlBurned := if loss < posPnl then loss else posPnl
  let posPnl1 := posPnl - pnlBurned
  let rem1 := loss - pnlBurned
  have hPnlB : pnlBurned.toNat = min loss.toNat posPnl.toNat := u64_min_ite_toNat loss posPnl
  have hPosPnl1 : posPnl1.toNat = posPnl.toNat - pnlBurned.toNat := u64_sub_toNat_noWrap (by rw [hPnlB]; exact Nat.min_le_right _ _)
  have hRem1 : rem1.toNat = loss.toNat - pnlBurned.toNat := u64_sub_toNat_noWrap (by rw [hPnlB]; exact Nat.min_le_left _ _)
  unfold Program.settleFirewallLoss at hFw
  rcases if_unit2_jp_elim hFw with ⟨sa, hSa, hFw⟩
  have ⟨ma, spa, hSaCap, hSaLock⟩ : memEqOutside sa.mem s.mem (fun x => inSpan (mData + MktOff.totalPosPnl) 8 x) ∧ sa.stackSp = s.stackSp ∧
      sa.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) ∧
      sa.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) := by
    rcases hSa with ⟨_, ha⟩ | ⟨_, rfl⟩
    · have ⟨ma', spa', _⟩ := subU64At_step hm (by decide) ha
      exact ⟨ma', spa',
        hf.memEqOutside_readU64 (by decide) (memEqOutside_weaken ma' fun _ h => Or.inr h)
          (fun _ hx hm' => spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx hm'),
        hLpV.memEqOutside_readU64 (by decide) (memEqOutside_weaken ma' fun _ h => Or.inr h)
          (fun _ hx hm' => spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx hm')⟩
    · exact ⟨memEqOutside_refl _ _, rfl, rfl, rfl⟩
  have hFw := bind_loadU64_ok hFw
  let freeCap := s.readU64 (fData + PflOff.capital)
  let freeDeb := if rem1 < freeCap then rem1 else freeCap
  let rem2 := rem1 - freeDeb
  have hFreeB : freeDeb.toNat = min rem1.toNat freeCap.toNat := by
    change (if rem1 < freeCap then rem1 else freeCap).toNat = _; exact u64_min_ite_toNat rem1 freeCap
  have hRem2 : rem2.toNat = rem1.toNat - freeDeb.toNat := u64_sub_toNat_noWrap (by rw [hFreeB]; exact Nat.min_le_left _ _)
  have hCapDebNoW : freeDeb.toNat ≤ freeCap.toNat := by rw [hFreeB]; exact Nat.min_le_right _ _
  rcases if_unit2_jp_elim hFw with ⟨sb, hSb, hFw⟩
  have hIfC : (if rem1 < sa.readU64 (fData + PflOff.capital) then rem1 else sa.readU64 (fData + PflOff.capital)) = freeDeb := by
    change (if rem1 < sa.readU64 (fData + PflOff.capital) then rem1 else sa.readU64 (fData + PflOff.capital)) =
      (if rem1 < freeCap then rem1 else freeCap)
    rw [hSaCap]
  have ⟨mb, spb, hSbCap, hSbLock⟩ :
      memEqOutside sb.mem sa.mem (fun x => inSpan (fData + PflOff.capital) 8 x) ∧ sb.stackSp = sa.stackSp ∧
      (sb.readU64 (fData + PflOff.capital)).toNat = freeCap.toNat - freeDeb.toNat ∧
      sb.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) := by
    rcases hSb with ⟨_, hb⟩ | ⟨hFdNeg, rfl⟩
    · rw [storeU64_ok_iff] at hb; subst sb
      refine ⟨fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.capital (by decide)) hx, rfl, ?_, ?_⟩
      · rw [hIfC, hSaCap, SvmState.readU64_writeU64_same]; exact u64_sub_toNat_noWrap hCapDebNoW
      · rw [← hSaLock]; exact hLpV.memEqOutside_readU64 (by decide)
          (fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.capital (by decide)) (fun h => hx (Or.inr h)))
          (fun _ hx hf' => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hf'))
    · have hFdPos' : ¬ freeDeb > 0 := by rwa [← hIfC]
      have hFd0 : freeDeb.toNat = 0 :=
        Classical.byContradiction fun hne => hFdPos' (UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero hne))
      refine ⟨memEqOutside_refl _ _, rfl, ?_, hSaLock⟩
      rw [hSaCap, hFd0]; exact (Nat.sub_zero _).symm
  have hFw := bind_loadU64_ok hFw
  let legLock := s.readU64 (lp + LegOff.lockedMm)
  let lockDeb := if rem2 < legLock then rem2 else legLock
  let rem3 := rem2 - lockDeb
  have hLockB : lockDeb.toNat = min rem2.toNat legLock.toNat := u64_min_ite_toNat rem2 legLock
  have hRem3 : rem3.toNat = rem2.toNat - lockDeb.toNat := u64_sub_toNat_noWrap (by rw [hLockB]; exact Nat.min_le_left _ _)
  have hLockDebNoW : lockDeb.toNat ≤ legLock.toNat := by rw [hLockB]; exact Nat.min_le_right _ _
  have hIfL : (if rem2 < sb.readU64 (lp + LegOff.lockedMm) then rem2 else sb.readU64 (lp + LegOff.lockedMm)) = lockDeb := by
    rw [hSbLock]
  have hRem2Eq : rem1 - (if rem1 < sa.readU64 (fData + PflOff.capital) then rem1 else sa.readU64 (fData + PflOff.capital)) = rem2 := by
    rw [hIfC]
  have hRem3Eq : rem2 - (if rem2 < sb.readU64 (lp + LegOff.lockedMm) then rem2 else sb.readU64 (lp + LegOff.lockedMm)) = rem3 := by
    rw [hIfL]
  have hRem1Def : loss - (if loss < posPnl then loss else posPnl) = rem1 := rfl
  have ⟨sc, mc, spc, hScCap, hScLock, hPpEq, hSfEq, spTail, hS1Cap, hS1Lock, mTail⟩ : ∃ sc : SvmState,
      memEqOutside sc.mem sb.mem (fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) ∧
      sc.stackSp = sb.stackSp ∧
      (sc.readU64 (fData + PflOff.capital)).toNat = freeCap.toNat - freeDeb.toNat ∧
      (sc.readU64 (lp + LegOff.lockedMm)).toNat = legLock.toNat - lockDeb.toNat ∧
      pp' = posPnl1 ∧ sf' = rem3 ∧ s1.stackSp = sc.stackSp ∧
      s1.readU64 (fData + PflOff.capital) = sc.readU64 (fData + PflOff.capital) ∧
      s1.readU64 (lp + LegOff.lockedMm) = sc.readU64 (lp + LegOff.lockedMm) ∧
      memEqOutside s1.mem sc.mem (fun x =>
        inSpan dData DexOff.size x ∨ inSpan (mData + MktOff.buffer) 8 x ∨
        inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨
        inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x ∨
        inSpan (mData + MktOff.realizedPool) 8 x) := by
    rw [hRem1Def, hRem2Eq, hIfL] at hFw
    rcases ite_sol_cases_iff hFw with ⟨_, hFw⟩ | ⟨hLdPos, hFw⟩
    · rw [bind_ok_iff] at hFw; rcases hFw with ⟨_, sa', hStL, hFw⟩; rw [storeU64_ok_iff] at hStL; subst sa'
      rw [bind_ok_iff] at hFw; rcases hFw with ⟨_, sc, hSubT, hTail⟩
      have ⟨mSub, spSub, _⟩ := subU64At_step hf (by decide) hSubT
      rw [hIfC] at hTail; dsimp only at hTail
      have hTailRes := settleFirewallLoss_tail dData mData fData lp posPnl1 freeDeb lockDeb rem3 pp' sf' ab sc s1
        hd hm hf hLpV hDisjHdrLp hDF hMF hDL hML hTail
      refine ⟨sc, fun x hx => by
          rw [mSub x (fun h => hx (Or.inr h)),
              mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inl h))],
        spSub, ?_, ?_, hTailRes⟩
      · rw [← hSbCap]
        exact congrArg UInt64.toNat (hf.memEqOutside_readU64 (off := PflOff.capital)
          (R := fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) (by decide)
          (fun x hx => by rw [mSub x (fun h => hx (Or.inr (Or.inr h))), mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inl h)))])
          (fun x hx hr => hr.elim
            (fun hL => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hL) (hHdrV.inSpan_sub (by decide) hx))
            (fun hT => spanValid_field_disj hf (by decide) (by decide) (by decide) hx hT)))
      · have hRdL : sc.readU64 (lp + LegOff.lockedMm) = (sb.writeU64 (lp + LegOff.lockedMm) (sb.readU64 (lp + LegOff.lockedMm) - lockDeb)).readU64 (lp + LegOff.lockedMm) :=
          hLpV.memEqOutside_readU64 (R := fun x => inSpan (fData + PflOff.totalLockedMm) 8 x) (by decide)
            (fun x hx => mSub x (fun h => hx (Or.inr h)))
            fun x hx hT => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hT)
        rw [hRdL, SvmState.readU64_writeU64_same, hSbLock]; exact u64_sub_toNat_noWrap hLockDebNoW
    · have hLd0 : lockDeb.toNat = 0 :=
        Classical.byContradiction fun hne => hLdPos (UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero hne))
      rw [hIfC] at hFw; dsimp only at hFw
      have hTailRes := settleFirewallLoss_tail dData mData fData lp posPnl1 freeDeb lockDeb rem3 pp' sf' ab sb s1
        hd hm hf hLpV hDisjHdrLp hDF hMF hDL hML hFw
      refine ⟨sb, memEqOutside_refl _ _, rfl, hSbCap, ?_, hTailRes⟩
      rw [hSbLock, hLd0]; exact (Nat.sub_zero _).symm
  refine ⟨by rw [spTail, spc, spb, spa], fun x hx => ?_, fun hLe => ?_⟩
  · have hMTx : memEqOutside s1.mem sc.mem (fun y =>
        inSpan dData DexOff.size y ∨ inSpan (mData + MktOff.totalPosPnl) 8 y ∨
        inSpan (mData + MktOff.buffer) 8 y ∨ inSpan (mData + MktOff.cumBadDebtPaid) 8 y ∨
        inSpan (mData + MktOff.insFronted) 8 y ∨ inSpan (mData + MktOff.insurance) 8 y ∨
        inSpan (mData + MktOff.cumRepaid) 8 y ∨ inSpan (mData + MktOff.realizedPool) 8 y ∨
        inSpan (fData + PflOff.capital) 8 y ∨ inSpan (fData + PflOff.totalLockedMm) 8 y ∨
        inSpan (lp + LegOff.lockedMm) 8 y) :=
      memEqOutside_weaken mTail fun _ h => by
        rcases h with h | h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    rw [hMTx x hx,
        mc x (fun h => hx (h.elim (fun hl => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hl))))))))))
          (fun ht => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht)))))))))))),
        mb x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))),
        ma x (fun h => hx (Or.inr (Or.inl h)))]
  · have hRem3Z : rem3.toNat = 0 := by
      dsimp only [freeCap, legLock] at *
      rw [hRem3, hLockB, hRem2, hFreeB, hRem1, hPnlB]; omega
    refine ⟨by rw [hSfEq]; exact UInt64.toNat_inj.mp hRem3Z, ?_⟩
    rw [hS1Cap, hScCap, hS1Lock, hScLock, hPpEq]
    dsimp only [freeCap, legLock] at *
    rw [hPosPnl1, hPnlB, hRem1, hFreeB, hRem2, hLockB] at *
    omega

private theorem settleAndRefreshLeg_health_lower_bound
    (dData mData fData slotIdx curSlot sf : UInt64) (ab : Bool) (s sSet : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hSet : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot ab s = .ok sf sSet) :
    let lp := Program.legPtrAt fData slotIdx
    let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let entryK := s.readU64 (lp + LegOff.entryK)
    let kSide := s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
    let adlSide := s.readU64 (mData + if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
    let effQty := if side == SIDE_FLAT || rawB == 0 then 0 else floorMulDiv rawB.toNat adlSide.toNat ADL_ONE.toNat
    let mmReq := marginWithFloorActiveNat side rawB.toNat effQty
      (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.mmBps)).toNat (s.readU64 (mData + MktOff.minMm)).toNat
    let loss := if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat
      then mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) (POS_SCALE * K_SCALE).toNat else 0
    let preAvail := (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat + (s.readU64 (lp + LegOff.posPnl)).toNat
    let postAvail := (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (lp + LegOff.lockedMm)).toNat + (sSet.readU64 (lp + LegOff.posPnl)).toNat
    (sSet.readU64 (lp + LegOff.cachedMm)).toNat = mmReq ∧
    (loss ≤ preAvail → sf = 0 ∧ preAvail - loss ≤ postAvail) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hDL : spansDisjoint dData DexOff.size lp PflOff.legStride := by
    have hLp := legPtrAt_toNat hf hIdx; have : PflOff.legStride.toNat = 104 := rfl
    have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl
    unfold spansDisjoint at hDF ⊢; dsimp only [lp]; omega
  have hML : spansDisjoint mData MktOff.size lp PflOff.legStride := by
    have hLp := legPtrAt_toNat hf hIdx; have : PflOff.legStride.toNat = 104 := rfl
    have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl
    unfold spansDisjoint at hMF ⊢; dsimp only [lp]; omega
  unfold Program.settleAndRefreshLeg at hSet
  have hSet := bind_loadU8_ok hSet
  stepLoad64 hSet; stepLoad64 hSet
  let loss := if s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
        (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat < (s.readU64 (lp + LegOff.entryK)).toNat
      then mulDivCeilSatNat (s.readU64 (lp + LegOff.rawBasis)).toNat
        ((s.readU64 (lp + LegOff.entryK)).toNat - (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat)
        (POS_SCALE * K_SCALE).toNat else 0
  let preAvail := (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat + (s.readU64 (lp + LegOff.posPnl)).toNat
  have hTailSpec : ∀ (ppMid sf' : UInt64) (s1 : SvmState),
      StackStep s s1 8 →
      memEqOutside s1.mem s.mem (MemStackOr fun x =>
        inSpan dData DexOff.size x ∨ inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (mData + MktOff.buffer) 8 x ∨
        inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨
        inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x ∨
        inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (mData + MktOff.status) 1 x ∨
        inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
        inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (lp + LegOff.entryK) 8 x) →
      (loss ≤ preAvail → sf' = 0 ∧
        preAvail - loss ≤ (s1.readU64 (fData + PflOff.capital)).toNat + (s1.readU64 (lp + LegOff.lockedMm)).toNat + ppMid.toNat) →
      (do let posPnl2 ← Program.realizeWinnerPnl dData mData fData ppMid
          storeU64 lp LegOff.posPnl posPnl2
          Program.syncLegMargins mData fData slotIdx curSlot
          return sf') s1 = .ok sf sSet →
      (sSet.readU64 (lp + LegOff.cachedMm)).toNat =
        marginWithFloorActiveNat (s.readU8 (lp + LegOff.side)) (s.readU64 (lp + LegOff.rawBasis)).toNat
          (if s.readU8 (lp + LegOff.side) == SIDE_FLAT || s.readU64 (lp + LegOff.rawBasis) == 0 then 0
           else floorMulDiv (s.readU64 (lp + LegOff.rawBasis)).toNat
             (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)).toNat ADL_ONE.toNat)
          (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.mmBps)).toNat (s.readU64 (mData + MktOff.minMm)).toNat ∧
      (loss ≤ preAvail → sf = 0 ∧
        preAvail - loss ≤ (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (lp + LegOff.lockedMm)).toNat + (sSet.readU64 (lp + LegOff.posPnl)).toNat) := by
    intro ppMid sf' s1 hSt1 hM1 hAv1 hTail
    have hSp1 : StackRoom s1 48 := hSt1.room_after (need := 48) hSp
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨posPnl2, s2, hReal, hTail⟩
    stepStore64 hTail
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s4, hSync, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, rfl⟩
    have hRealK := kernel_realizeWinnerPnl_spec dData mData fData ppMid posPnl2 s1 s2 hd hm hf hDM hDF hMF (hSp1.mono (by omega)) hReal
    have ⟨hCap12, _, hPayEq, _⟩ := realizeWinnerPnl_exact_eq dData mData fData ppMid posPnl2 s1 s2 hd hm hf hDM hDF hMF (hSp1.mono (by omega)) hReal
    have hM2 := hRealK.1
    have hSt2 := hRealK.2.1
    have hLock21 : s2.readU64 (lp + LegOff.lockedMm) = s1.readU64 (lp + LegOff.lockedMm) :=
      hLpV.memEqOutside_readU64 (by decide) hM2 fun _ hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDL) hx h
        · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
        · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
        · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
        · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDL) hx h
        · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDL) hx h
        · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
        · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
    have hS3Cap : (s2.writeU64 (lp + LegOff.posPnl) posPnl2).readU64 (fData + PflOff.capital) = s2.readU64 (fData + PflOff.capital) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
        mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.posPnl (by decide)) fun hl =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hl)
            (hHdrV.inSpan_sub (by decide) hx)
    have hS3Lock : (s2.writeU64 (lp + LegOff.posPnl) posPnl2).readU64 (lp + LegOff.lockedMm) = s2.readU64 (lp + LegOff.lockedMm) :=
      readU64_eq_of_memEqRange (hNW_L LegOff.lockedMm (by decide)) fun x hx =>
        mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.posPnl (by decide))
          (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)
    have hS3Pp : (s2.writeU64 (lp + LegOff.posPnl) posPnl2).readU64 (lp + LegOff.posPnl) = posPnl2 :=
      SvmState.readU64_writeU64_same _ _ _
    have hSp3 : StackRoom (s2.writeU64 (lp + LegOff.posPnl) posPnl2) 40 := hSt2.room_after (need := 40) hSp1
    have ⟨hMmSync, hCapLockSync, _, hPpSync⟩ := syncLegMargins_exact_mm_and_cap_lock mData fData slotIdx curSlot _ sSet hm hf hIdx hMF hSp3 hSync
    have hS1NotLp : ∀ x, inSpan (lp + LegOff.side) 1 x ∨ inSpan (lp + LegOff.rawBasis) 8 x →
        ¬ (inSpan dData DexOff.size x ∨
          inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (mData + MktOff.buffer) 8 x ∨ inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨
          inSpan (mData + MktOff.insFronted) 8 x ∨ inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x ∨
          inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (mData + MktOff.status) 1 x ∨
          inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
          inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (lp + LegOff.entryK) 8 x) := by
      intro x hIn hr
      have hLpX : inSpan lp PflOff.legStride x := hIn.elim (hLpV.inSpan_sub (by decide)) (hLpV.inSpan_sub (by decide))
      rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDL hLpX h
      · exact not_inSpan_of_spansDisjoint hML hLpX (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hML hLpX (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hML hLpX (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hML hLpX (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hML hLpX (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hML hLpX (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hML hLpX (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hML hLpX (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjHdrLp hLpX (hHdrV.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjHdrLp hLpX (hHdrV.inSpan_sub (by decide) h)
      · exact hIn.elim (fun hs => spanValid_field_disj hLpV (by decide) (by decide) (by decide) hs h)
          (fun hr' => spanValid_field_disj hLpV (by decide) (by decide) (by decide) hr' h)
      · exact hIn.elim (fun hs => spanValid_field_disj hLpV (by decide) (by decide) (by decide) hs h)
          (fun hr' => spanValid_field_disj hLpV (by decide) (by decide) (by decide) hr' h)
    have hS3Side : (s2.writeU64 (lp + LegOff.posPnl) posPnl2).readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) := by
      unfold SvmState.readU8
      have hSideNW := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1
      have hInS : inSpan (lp + LegOff.side) 1 (lp + LegOff.side) := ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
      have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      rw [mem_writeU64_outside_span _ _ _ _ (hNW_L LegOff.posPnl (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hInS),
          hM2 _ (fun hr => hr.elim (fun hSt => by rw [hSideNW] at hSt; have := hLpV.1; omega) fun hr => by
            rcases hr with h | h | h | h | h | h | h | h | h
            · exact not_inSpan_of_spansDisjoint hDL (hLpV.inSpan_sub (by decide) hInS) (hd.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hML (hLpV.inSpan_sub (by decide) hInS) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hML (hLpV.inSpan_sub (by decide) hInS) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hML (hLpV.inSpan_sub (by decide) hInS) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hDL (hLpV.inSpan_sub (by decide) hInS) (hd.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hDL (hLpV.inSpan_sub (by decide) hInS) (hd.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hML (hLpV.inSpan_sub (by decide) hInS) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hML (hLpV.inSpan_sub (by decide) hInS) (hm.inSpan_sub (by decide) h)
            · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hInS) (hHdrV.inSpan_sub (by decide) h)),
          hM1 _ (fun hr => hr.elim (fun hSt => by rw [hSideNW] at hSt; have := hLpV.1; omega) (hS1NotLp _ (Or.inl hInS)))]
    have hS3Raw : (s2.writeU64 (lp + LegOff.posPnl) posPnl2).readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) := by
      rw [readU64_eq_of_memEqRange (hNW_L LegOff.rawBasis (by decide)) fun x hx =>
            mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.posPnl (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx),
          hLpV.memEqOutside_readU64 (by decide) hM2 fun _ hx hr => by
            rcases hr with h | h | h | h | h | h | h | h | h
            · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDL) hx h
            · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
            · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
            · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
            · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDL) hx h
            · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDL) hx h
            · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
            · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx h
            · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h),
          hLpV.memEqOutside_readU64 (by decide) hM1 fun _ hx hr => hS1NotLp _ (Or.inr hx) hr]
    have hS3Mkt : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.totalPosPnl, 8⟩ = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.buffer, 8⟩ = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.cumBadDebtPaid, 8⟩ = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.insFronted, 8⟩ = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.insurance, 8⟩ = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.cumRepaid, 8⟩ = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.realizedPool, 8⟩ = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.cumFronted, 8⟩ = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint ⟨MktOff.status, 1⟩ = true →
        (s2.writeU64 (lp + LegOff.posPnl) posPnl2).readU64 (mData + o) = s.readU64 (mData + o) := fun o ho d1 d2 d3 d4 d5 d6 d7 d8 d9 => by
      rw [readU64_eq_of_memEqRange (hm.off_noWrap ho (by decide)).2.1 fun x hx =>
            mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.posPnl (by decide)) fun hl =>
              not_inSpan_of_spansDisjoint hML (hLpV.inSpan_sub (by decide) hl) (hm.inSpan_sub ho hx),
          hm.memEqOutside_readU64 ho hM2 fun _ hx hr => by
            rcases hr with h | h | h | h | h | h | h | h | h
            · exact spanValid_disj_other_acct hm hd ho (by decide) (spansDisjoint_symm hDM) hx h
            · exact spanValid_field_disj hm ho (by decide) d5 hx h
            · exact spanValid_field_disj hm ho (by decide) d4 hx h
            · exact spanValid_field_disj hm ho (by decide) d8 hx h
            · exact spanValid_disj_other_acct hm hd ho (by decide) (spansDisjoint_symm hDM) hx h
            · exact spanValid_disj_other_acct hm hd ho (by decide) (spansDisjoint_symm hDM) hx h
            · exact spanValid_field_disj hm ho (by decide) d7 hx h
            · exact spanValid_field_disj hm ho (by decide) d1 hx h
            · exact spanValid_disj_other_acct hm hf ho (by decide) hMF hx h,
          hm.memEqOutside_readU64 ho hM1 fun _ hx hr => by
            rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h
            · exact not_inSpan_of_spansDisjoint hDM (hm.inSpan_sub ho hx) h
            · exact spanValid_field_disj hm ho (by decide) d1 hx h
            · exact spanValid_field_disj hm ho (by decide) d2 hx h
            · exact spanValid_field_disj hm ho (by decide) d3 hx h
            · exact spanValid_field_disj hm ho (by decide) d4 hx h
            · exact spanValid_field_disj hm ho (by decide) d5 hx h
            · exact spanValid_field_disj hm ho (by decide) d6 hx h
            · exact spanValid_field_disj hm ho (by decide) d7 hx h
            · exact spanValid_field_disj hm ho (by decide) d9 hx h
            · exact spanValid_disj_other_acct hm hf ho (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf ho (by decide) hMF hx h
            · exact not_inSpan_of_spansDisjoint hML (hLpV.inSpan_sub (by decide) h) (hm.inSpan_sub ho hx)
            · exact not_inSpan_of_spansDisjoint hML (hLpV.inSpan_sub (by decide) h) (hm.inSpan_sub ho hx)]
    have hS3Adl : (s2.writeU64 (lp + LegOff.posPnl) posPnl2).readU64
          (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) =
        s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.adlLong else MktOff.adlShort) := by
      split <;> exact hS3Mkt _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨?_, fun hLe => ?_⟩
    · dsimp only [lp] at hMmSync hS3Side hS3Raw ⊢
      rw [hMmSync, hS3Side, hS3Raw, hS3Adl,
          hS3Mkt MktOff.markPrice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hS3Mkt MktOff.mmBps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hS3Mkt MktOff.minMm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rcases hAv1 hLe with ⟨hSf0, hAv1'⟩
      refine ⟨hSf0, ?_⟩
      rw [hCapLockSync, hPpSync, hS3Cap, hS3Lock, hS3Pp, hLock21]
      omega
  by_cases hAct : (s.readU8 (lp + LegOff.side) != SIDE_FLAT && decide (s.readU64 (lp + LegOff.rawBasis) > 0)) = true
  · dsimp only [lp] at hAct
    simp only [hAct, ↓reduceIte] at hSet
    stepLoad64 hSet; stepLoad64 hSet
    by_cases hWin : s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) > s.readU64 (lp + LegOff.entryK)
    · dsimp only [lp] at hWin
      simp only [hWin, ↓reduceIte] at hSet
      rw [bind_ok_iff] at hSet; rcases hSet with ⟨rg, sa, hRg, hSet⟩
      have hAccA : AccMemUnchanged s sa := by
        unfold Program.mulDiv64Sat at hRg
        rcases ite_sol_cases hRg with hSat | hNo
        · rw [pure_ok_iff] at hSat; rw [hSat.2]; exact AccMemUnchanged.refl _
        · exact (MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ (hSp.mono (by omega)) hNo).2.2.2.2.2.1
      have hStA : StackStep s sa 8 := by
        unfold Program.mulDiv64Sat at hRg
        rcases ite_sol_cases hRg with hSat | hNo
        · rw [pure_ok_iff] at hSat; rw [hSat.2]; exact StackStep.refl _ _
        · exact (MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ (hSp.mono (by omega)) hNo).2.2.2.2.1
      rw [bind_ok_iff] at hSet; rcases hSet with ⟨pp1, sb, hCr, hSet⟩
      unfold Program.creditSatGain at hCr; stepLoad64 hCr; rw [bind_ok_iff] at hCr; rcases hCr with ⟨_, sc, hWm, hRet⟩
      rw [storeU64_ok_iff] at hWm; rw [pure_ok_iff] at hRet; rcases hRet with ⟨hPp1Eq, hSbEq⟩
      rw [bind_ok_iff] at hSet; rcases hSet with ⟨_, s1, hW1, hSet⟩; rw [storeU64_ok_iff] at hW1
      have hF1 : memEqOutside s1.mem s.mem (MemStackOr fun x =>
          inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (lp + LegOff.entryK) 8 x) := fun x hx => by
        rw [hW1, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) (fun h => hx (Or.inr (Or.inr h))),
            hSbEq, hWm, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.totalPosPnl) (w := 8) (by decide) (by decide)).2.1
              (fun h => hx (Or.inr (Or.inl h))),
            hAccA x (fun h => hx (Or.inl h))]
      have hNotK : ¬ (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat < (s.readU64 (lp + LegOff.entryK)).toNat := by
        dsimp only [lp]
        have := UInt64.lt_iff_toNat_lt.mp hWin; omega
      have hLoss0 : loss = 0 := by
        dsimp only [loss]
        by_cases hL : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
            (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat < (s.readU64 (lp + LegOff.entryK)).toNat
        · exact absurd hL.2.2 hNotK
        · simp only [hL, ↓reduceIte]
      have hCap1 : s1.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
        hf.memEqOutside_readU64 (by decide) hF1 fun _ hx hr => hr.elim
          (fun hm' => spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx hm')
          (fun hl => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hl) (hHdrV.inSpan_sub (by decide) hx))
      have hLock1 : s1.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) :=
        hLpV.memEqOutside_readU64 (by decide) hF1 fun _ hx hr => hr.elim
          (fun hm' => spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx hm')
          (fun hl => spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx hl)
      have hSatGe : (s.readU64 (lp + LegOff.posPnl)).toNat ≤ pp1.toNat := by
        rw [hPp1Eq]; dsimp only [lp]
        have hMaxN : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
        have hPnlLe : (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat ≤ (0xFFFFFFFFFFFFFFFF : UInt64).toNat := by
          have := (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat_lt; omega
        have hSatLe : (Program.satAddGain rg (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)) (sa.readU64 (mData + MktOff.totalPosPnl))).toNat ≤
            (0xFFFFFFFFFFFFFFFF : UInt64).toNat - (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat := by
          unfold Program.satAddGain
          rw [u64_min_ite_toNat, u64_min_ite_toNat, u64_sub_toNat_noWrap hPnlLe]
          exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
        rw [u64_add_toNat_noWrap (by omega)]; omega
      have hF1Weak : memEqOutside s1.mem s.mem (MemStackOr fun x =>
          inSpan dData DexOff.size x ∨ inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (mData + MktOff.buffer) 8 x ∨
          inSpan (mData + MktOff.cumBadDebtPaid) 8 x ∨ inSpan (mData + MktOff.insFronted) 8 x ∨
          inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.cumRepaid) 8 x ∨
          inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (mData + MktOff.status) 1 x ∨
          inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
          inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (lp + LegOff.entryK) 8 x) :=
        memEqOutside_weaken hF1 fun _ h => by
          rcases h with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))
      have hStS1 : StackStep s s1 8 := by
        refine ⟨Nat.le_trans hStA.1 ?_, ?_⟩
        · rw [hW1, writeU64_stackSp, hSbEq, hWm, writeU64_stackSp]; exact Nat.le_refl _
        · rw [hW1, writeU64_stackSp, hSbEq, hWm, writeU64_stackSp]; exact hStA.2
      refine hTailSpec pp1 0 s1 hStS1 hF1Weak (fun _ => ⟨rfl, ?_⟩) (by dsimp only [lp] at hSet ⊢; exact hSet)
      dsimp only [preAvail]; rw [hLoss0, hCap1, hLock1, Nat.sub_zero]
      exact Nat.add_le_add_left hSatGe ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat)
    · dsimp only [lp] at hWin
      simp only [hWin, ↓reduceIte] at hSet
      by_cases hLoss : s.readU64 (lp + LegOff.entryK) > s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)
      · dsimp only [lp] at hLoss
        simp only [hLoss, ↓reduceIte] at hSet
        rw [bind_ok_iff] at hSet; rcases hSet with ⟨lossU, sa, hMulC, hSet⟩
        have ⟨hLossNat, hAccA, hStA⟩ := mulDiv64CeilSat_spec _ _ (POS_SCALE * K_SCALE) lossU s sa (hSp.mono (by omega)) (by decide) hMulC
        rw [bind_ok_iff] at hSet; rcases hSet with ⟨⟨pp1, sf1⟩, sb, hFw, hSet⟩
        have hSaCap : sa.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
          hf.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccA fun _ h => Or.inl h) (fun _ _ h => h)
        have hSaLock : sa.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) :=
          hLpV.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccA fun _ h => Or.inl h) (fun _ _ h => h)
        have ⟨spFw, mFw, hFwEx⟩ := settleFirewallLoss_exact dData mData fData lp (s.readU64 (lp + LegOff.posPnl)) lossU pp1 sf1 ab sa sb hd hm hf hLpV hDisjHdrLp hDF hMF hDL hML hFw
        rw [hSaCap, hSaLock] at hFwEx
        have hSaKS : sa.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) =
            s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) := by
          refine hm.memEqOutside_readU64 (R := fun _ => False) ?_ (memEqOutside_weaken hAccA fun _ h => Or.inl h) (fun _ _ h => h)
          split <;> decide
        have ⟨sc, mSc, spSc, hScCap, hScLock, hSetTail⟩ : ∃ sc : SvmState,
            memEqOutside sc.mem sb.mem (inSpan (mData + MktOff.status) 1) ∧ sc.stackSp = sb.stackSp ∧
            sc.readU64 (fData + PflOff.capital) = sb.readU64 (fData + PflOff.capital) ∧
            sc.readU64 (lp + LegOff.lockedMm) = sb.readU64 (lp + LegOff.lockedMm) ∧
            (do
              storeU64 (Program.legPtrAt fData slotIdx) LegOff.entryK (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
              let __x ← Program.realizeWinnerPnl dData mData fData pp1
              storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl __x
              Program.syncLegMargins mData fData slotIdx curSlot
              pure sf1) sc = .ok sf sSet := by
          dsimp only [lp] at hSet ⊢
          by_cases hSfPos : sf1 > 0
          · simp only [hSfPos, ↓reduceIte] at hSet
            have hSet := bind_loadU8_ok hSet
            have hSet := bind_loadU64_ok hSet
            by_cases hFlip : (sb.readU8 (mData + MktOff.status) == STATUS_ACTIVE && sb.readU64 (mData + MktOff.buffer) == 0) = true
            · simp only [hFlip, ↓reduceIte] at hSet
              rw [bind_ok_iff] at hSet; rcases hSet with ⟨_, sc, hWst, hSet⟩; rw [storeU8_ok_iff] at hWst; subst sc
              refine ⟨sb.writeU8 (mData + MktOff.status) STATUS_WINDDOWN, fun x hx => mem_writeU8_outside _ _ x _ hx, rfl, ?_, ?_, hSet⟩
              · exact hf.memEqOutside_readU64 (by decide)
                  (memEqOutside_weaken (fun x hx => mem_writeU8_outside _ _ x _ hx) fun _ h => Or.inr h)
                  fun _ hx hm' => spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx hm'
              · exact hLpV.memEqOutside_readU64 (by decide)
                  (memEqOutside_weaken (fun x hx => mem_writeU8_outside _ _ x _ hx) fun _ h => Or.inr h)
                  fun _ hx hm' => spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hML) hx hm'
            · simp only [hFlip, Bool.false_eq_true, ↓reduceIte] at hSet
              exact ⟨sb, memEqOutside_refl _ _, rfl, rfl, rfl, hSet⟩
          · simp only [hSfPos, ↓reduceIte] at hSet
            exact ⟨sb, memEqOutside_refl _ _, rfl, rfl, rfl, hSet⟩
        stepStore64 hSetTail
        let s1 := sc.writeU64 (lp + LegOff.entryK) (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
        have hCap1 : s1.readU64 (fData + PflOff.capital) = sc.readU64 (fData + PflOff.capital) :=
          hf.memEqOutside_readU64 (by decide)
            (memEqOutside_weaken (fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) hx) fun _ h => Or.inr h)
            fun _ hx hl => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hl) (hHdrV.inSpan_sub (by decide) hx)
        have hLock1 : s1.readU64 (lp + LegOff.lockedMm) = sc.readU64 (lp + LegOff.lockedMm) :=
          hLpV.memEqOutside_readU64 (by decide)
            (memEqOutside_weaken (fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) hx) fun _ h => Or.inr h)
            fun _ hx hl => spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx hl
        have hActT : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat := by
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hAct
          exact ⟨hAct.1, UInt64.lt_iff_toNat_lt.mp hAct.2⟩
        have hLossLt : (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat <
            (s.readU64 (lp + LegOff.entryK)).toNat := UInt64.lt_iff_toNat_lt.mp hLoss
        have hLossEq : lossU.toNat = loss := by
          dsimp only [loss]
          have hCond : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
              (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat <
                (s.readU64 (lp + LegOff.entryK)).toNat := ⟨hActT.1, hActT.2, hLossLt⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hCond), hLossNat]
          dsimp only [lp] at hLossLt ⊢
          rw [u64_sub_toNat_noWrap (by omega)]
        exact hTailSpec pp1 sf1 s1
          ⟨Nat.le_trans hStA.1 (by rw [writeU64_stackSp, spSc, spFw]; exact Nat.le_refl _),
           by rw [writeU64_stackSp, spSc, spFw]; exact hStA.2⟩
          (fun x hx => by
            rw [mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))))),
                mSc x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))),
                mFw x (fun h => hx (Or.inr (by
                  rcases h with h | h | h | h | h | h | h | h | h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))),
                hAccA x (fun h => hx (Or.inl h))])
          (fun hLe => by
            rcases hFwEx (by rw [hLossEq]; exact hLe) with ⟨hSf0, hAvEq⟩
            rw [hCap1, hScCap, hLock1, hScLock]; exact ⟨hSf0, by rw [← hLossEq]; omega⟩) hSetTail
      · dsimp only [lp] at hLoss
        simp only [hLoss, ↓reduceIte] at hSet
        stepStore64 hSet
        let s1 := s.writeU64 (lp + LegOff.entryK) (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
        have hNotLt : ¬ (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat < (s.readU64 (lp + LegOff.entryK)).toNat := by
          intro hlt; exact hLoss (UInt64.lt_iff_toNat_lt.mpr hlt)
        have hLoss0 : loss = 0 := by
          dsimp only [loss]
          by_cases h : (s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
              (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat < (s.readU64 (lp + LegOff.entryK)).toNat)
          · exact absurd h.2.2 hNotLt
          · simp only [h, ↓reduceIte]
        have hCap1 : s1.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
          hf.memEqOutside_readU64 (by decide)
            (memEqOutside_weaken (fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) hx) fun _ h => Or.inr h)
            fun _ hx hl => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hl) (hHdrV.inSpan_sub (by decide) hx)
        have hLock1 : s1.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) :=
          hLpV.memEqOutside_readU64 (by decide)
            (memEqOutside_weaken (fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) hx) fun _ h => Or.inr h)
            fun _ hx hl => spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx hl
        exact hTailSpec (s.readU64 (lp + LegOff.posPnl)) 0 s1 (StackStep.refl _ _)
          (fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide))
            (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))))))
          (fun _ => ⟨rfl, by rw [hLoss0, hCap1, hLock1]; omega⟩) hSet
  · dsimp only [lp] at hAct
    simp only [hAct, Bool.false_eq_true, ↓reduceIte] at hSet
    have hNotAct : ¬ (s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat) := fun ⟨hs, hr⟩ => by
      have hT : (s.readU8 (lp + LegOff.side) != SIDE_FLAT && decide (s.readU64 (lp + LegOff.rawBasis) > 0)) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]; exact ⟨hs, UInt64.lt_iff_toNat_lt.mpr hr⟩
      dsimp only [lp] at hT; exact hAct hT
    have hLoss0 : loss = 0 := by
      dsimp only [loss]
      by_cases h : (s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
          (s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat < (s.readU64 (lp + LegOff.entryK)).toNat)
      · exact absurd ⟨h.1, h.2.1⟩ hNotAct
      · simp only [h, ↓reduceIte]
    exact hTailSpec (s.readU64 (lp + LegOff.posPnl)) 0 s (StackStep.refl _ _) (memEqOutside_refl _ _)
      (fun _ => ⟨rfl, by rw [hLoss0]; omega⟩) hSet


/-- **Proof A, Rule 5 (`proofA_settle_exact_gain_credited_k_scale`)**:
    Function-level theorem directly on compiled `Program.settleAndRefreshLeg` (no `forceHaircut`):
    whenever `side ≠ SIDE_FLAT ∧ 0 < rawB ∧ entryK < kSide` and no `u64` saturation occurs
    (`posPnl0 + exactGain < 2^64 ∧ curTot + exactGain < 2^64`):
    1. Exact `rawGain = ⌊rawB * (kSide - entryK) / (POS_SCALE * K_SCALE)⌋` is credited (`=`, both `≤` and `≥`)
       to `posPnl` and `Mkt.totalPosPnl` right before `realizeWinnerPnl` (`sMid`),
    2. Across the full `settleAndRefreshLeg` call (`s → s'`), `sf = 0`, `lp.entryK' = kSide`, and total gain
       is conserved exact (`posPnl' + realized = posPnl0 + exactGain` and `totalPosPnl' + realized = curTot + exactGain`),
    3. When non-active (`status ≠ STATUS_ACTIVE`), `realized = 0`, `posPnl' = posPnl0 + exactGain`,
       and `totalPosPnl' = curTot + exactGain`; when active with pot covering claims (`curTot + exactGain ≤ rPool`),
       `posPnl' = 0`, `realized = posPnl0 + exactGain`, and `totalPosPnl' + (posPnl0 + exactGain) = curTot + exactGain`,
    4. Exact rational floor sandwich and `T10.change3_k_scale_unreduced_exact` unreduced equivalence. -/
theorem proofA_settle_exact_gain_credited_k_scale
    (dData mData fData slotIdx curSlot sf : UInt64) (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hSet : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s') :
    let lp := Program.legPtrAt fData slotIdx
    let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let entryK := s.readU64 (lp + LegOff.entryK)
    let kSide := s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
    let posPnl0 := (s.readU64 (lp + LegOff.posPnl)).toNat
    let curTot := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let rPool := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let dK := kSide.toNat - entryK.toNat
    let exactGain := floorMulDiv rawB.toNat dK (POS_SCALE.toNat * K_SCALE.toNat)
    let realized := ((s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat) -
                    ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat)
    (side ≠ SIDE_FLAT → 0 < rawB.toNat → entryK.toNat < kSide.toNat →
      posPnl0 + exactGain < 2 ^ 64 → curTot + exactGain < 2 ^ 64 →
      sf = 0 ∧
      s'.readU64 (lp + LegOff.entryK) = kSide ∧
      (s'.readU64 (lp + LegOff.posPnl)).toNat + realized = posPnl0 + exactGain ∧
      (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + realized = curTot + exactGain ∧
      (∃ (posPnlMid : UInt64) (sMid : SvmState),
        posPnlMid.toNat = posPnl0 + exactGain ∧
        (sMid.readU64 (mData + MktOff.totalPosPnl)).toNat = curTot + exactGain ∧
        (do let posPnl2 ← Program.realizeWinnerPnl dData mData fData posPnlMid
            storeU64 lp LegOff.posPnl posPnl2
            Program.syncLegMargins mData fData slotIdx curSlot
            return (0 : UInt64)) sMid = .ok sf s') ∧
      (s.readU8 (mData + MktOff.status) ≠ STATUS_ACTIVE →
        realized = 0 ∧
        (s'.readU64 (lp + LegOff.posPnl)).toNat = posPnl0 + exactGain ∧
        (s'.readU64 (mData + MktOff.totalPosPnl)).toNat = curTot + exactGain) ∧
      (s.readU8 (mData + MktOff.status) = STATUS_ACTIVE → posPnl0 ≤ curTot → curTot + exactGain ≤ rPool →
        (s'.readU64 (lp + LegOff.posPnl)).toNat = 0 ∧
        realized = posPnl0 + exactGain ∧
        (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + (posPnl0 + exactGain) = curTot + exactGain) ∧
       (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
         (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat) ∧
    (entryK.toNat < kSide.toNat →
      exactGain * (POS_SCALE.toNat * K_SCALE.toNat) ≤ rawB.toNat * dK ∧
      rawB.toNat * dK < (exactGain + 1) * (POS_SCALE.toNat * K_SCALE.toNat)) ∧
    (∀ deltaP : Nat, floorMulDiv rawB.toNat (deltaP * K_SCALE.toNat) (POS_SCALE.toNat * K_SCALE.toNat) =
      floorMulDiv rawB.toNat deltaP POS_SCALE.toNat) ∧
    (∀ oi rSide deltaP : Nat, 0 < oi → oi ≤ rSide →
      let dKWin  := (deltaP * K_SCALE.toNat * oi) / rSide
      let dKLose := (deltaP * K_SCALE.toNat * oi + rSide - 1) / rSide
      dKWin ≤ dKLose ∧ dKLose ≤ dKWin + 1) := by
  intro lp side rawB entryK kSide posPnl0 curTot rPool dK exactGain realized
  refine ⟨fun hSide hRaw hWin hNoSatP hNoSatT => ?_, fun _ => ?_,
    fun deltaP => (T10.change3_k_scale_unreduced_exact rawB.toNat 1 deltaP).2.2.1,
    fun oi rSide deltaP hOi hLe => ?_⟩
  · have hLpV := legPtrAt_spanValid hf hIdx
    have hHdrV : SpanValid fData PflOff.headerSize :=
      ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
    have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
    have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
    have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
    have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
    have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
    have hOpenB : (side != SIDE_FLAT && decide (rawB > 0)) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]; exact ⟨hSide, UInt64.lt_iff_toNat_lt.mp hRaw⟩
    have hWinB : kSide > entryK := UInt64.lt_iff_toNat_lt.mpr hWin
    have hPeel := hSet
    unfold Program.settleAndRefreshLeg at hPeel
    have hPeel := bind_loadU8_ok hPeel
    have hPeel := bind_loadU64_ok hPeel
    have hPeel := bind_loadU64_ok hPeel
    dsimp only [side, rawB, kSide, entryK, lp] at hOpenB hWinB
    simp only [hOpenB, ↓reduceIte] at hPeel
    have hPeel := bind_loadU64_ok hPeel
    have hPeel := bind_loadU64_ok hPeel
    simp only [hWinB, ↓reduceIte] at hPeel
    rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨rawGain, sA, hMul, hPeel⟩
    rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨ppMid, sB, hCred, hPeel⟩
    rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sMid, hWek, hTail⟩
    rw [storeU64_ok_iff] at hWek; subst sMid
    let posPnlMid := ppMid
    have hPpMidEq : ppMid = posPnlMid := rfl
    have hSubNat : (kSide - entryK).toNat = dK := u64_sub_toNat_noWrap (by omega)
    have hGainCombined : (do
        let rg ← Program.mulDiv64Sat rawB (kSide - entryK) (POS_SCALE * K_SCALE)
        Program.creditSatGain mData (s.readU64 (lp + LegOff.posPnl)) rg) s = .ok ppMid sB := by
      rw [bind_ok_iff]; exact ⟨rawGain, sA, hMul, hCred⟩
    have hT10 := T10.compiled_settleGain_k_scale_exact mData (s.readU64 (lp + LegOff.posPnl)) rawB (kSide - entryK) ppMid s sB
      (by have := hSp.1; omega) (by have := hm.2; omega) (by have := hm.1; have := hSp.2; omega) hGainCombined
    rw [hSubNat] at hT10
    have ⟨hPpMid, hTotMid⟩ := hT10.2.2 hNoSatP hNoSatT
    have hScaleMul : (POS_SCALE * K_SCALE).toNat = POS_SCALE.toNat * K_SCALE.toNat := by decide
    try rw [hScaleMul] at hPpMid
    try rw [hScaleMul] at hTotMid
    change ppMid.toNat = posPnl0 + exactGain at hPpMid
    change (sB.readU64 (mData + MktOff.totalPosPnl)).toNat = curTot + exactGain at hTotMid
    have ⟨_, hAccA, hStA⟩ := mulDiv64Sat_spec rawB (kSide - entryK) (POS_SCALE * K_SCALE) rawGain s sA (hSp.mono (by omega)) (by decide) hMul
    have ⟨_, _, _, hSpB, hMemB⟩ := creditSatGain_spec mData (s.readU64 (lp + LegOff.posPnl)) rawGain ppMid sA sB hm hCred
    have hSpMid : StackRoom (sB.writeU64 (lp + LegOff.entryK) kSide) 48 := by
      have h1 : StackStep s sB 8 := by unfold StackStep at hStA ⊢; rw [hSpB]; exact hStA
      exact h1.room_after (need := 48) hSp
    have hOutB : memEqOutside sB.mem s.mem (MemStackOr (inSpan (mData + MktOff.totalPosPnl) 8)) := fun x hx => by
      rw [hMemB x (fun hin => hx (Or.inr hin)), hAccA x (fun hin => hx (Or.inl hin))]
    have hOutMid : memEqOutside (sB.writeU64 (lp + LegOff.entryK) kSide).mem s.mem
        (MemStackOr (fun x => inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (lp + LegOff.entryK) 8 x)) := fun x hx => by
      rw [mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) (fun hin => hx (Or.inr (Or.inr hin))),
          hOutB x (fun hin => hx (hin.elim Or.inl (fun hr => Or.inr (Or.inl hr))))]
    have hEqMidM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
        (sB.writeU64 (lp + LegOff.entryK) kSide).readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' hdj =>
      hm.memEqOutside_readU64 hf' hOutMid fun x hx hr => hr.elim (spanValid_field_disj hm hf' (by decide) hdj hx)
        (fun hin => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hin)) (hm.inSpan_sub hf' hx))
    have hMidTot : ((sB.writeU64 (lp + LegOff.entryK) kSide).readU64 (mData + MktOff.totalPosPnl)).toNat = curTot + exactGain := by
      rw [readU64_eq_of_memEqRange (hNW_M MktOff.totalPosPnl (by decide)) fun x hx =>
            mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.entryK (by decide)) fun hin =>
              not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hin)) (hm.inSpan_sub (by decide) hx)]
      exact hTotMid
    have hMidSt : (sB.writeU64 (lp + LegOff.entryK) kSide).readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := by
      have hInSt : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) := ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
      exact hm.memEqOutside_readU8 (by decide) hOutMid fun hr => hr.elim
        (spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt)
        (fun hin => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hin)) (hm.inSpan_sub (by decide) hInSt))
    have hMidCap : (sB.writeU64 (lp + LegOff.entryK) kSide).readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
      hf.memEqOutside_readU64 (by decide) hOutMid fun x hx hr => hr.elim
        (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)
        (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx))
    have hMidLock : (sB.writeU64 (lp + LegOff.entryK) kSide).readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
      hf.memEqOutside_readU64 (by decide) hOutMid fun x hx hr => hr.elim
        (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)
        (fun hin => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx))
    have hMidEK : (sB.writeU64 (lp + LegOff.entryK) kSide).readU64 (lp + LegOff.entryK) = kSide := SvmState.readU64_writeU64_same _ _ _
    -- Peel tail: `realizeWinnerPnl` → `storeU64 posPnl` → `syncLegMargins` → `return 0`
    have hTail' := hTail
    rw [bind_ok_iff] at hTail'; rcases hTail' with ⟨pp2, sR, hReal, hTail'⟩
    rw [bind_ok_iff] at hTail'; rcases hTail' with ⟨_, sW, hStW, hTail'⟩
    rw [storeU64_ok_iff] at hStW; subst sW
    rw [bind_ok_iff] at hTail'; rcases hTail' with ⟨_, sSy, hSync, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, rfl⟩
    have hRSpec := kernel_realizeWinnerPnl_spec dData mData fData ppMid pp2 (sB.writeU64 (lp + LegOff.entryK) kSide) sR
      hd hm hf hDM hDF hMF (hSpMid.mono (by omega)) hReal
    rcases hRSpec with ⟨hMR, hStR, _, _, _, _, _, _, hNonActR, _, _, _, _, _, _⟩
    have hRT10 := T10.compiled_realizeWinnerPnl_exact_payout_and_fronting_guards dData mData fData ppMid pp2
      (sB.writeU64 (lp + LegOff.entryK) kSide) sR
      (by have := hSpMid.1; omega) (by have := hd.1; have := hSpMid.2; omega)
      (by have := hm.1; have := hSpMid.2; omega) (by have := hf.1; have := hSpMid.2; omega)
      (by have := hd.2; omega) (by have := hm.2; omega) (by have := hf.2; omega)
      (by unfold spansDisjoint at hDM; exact hDM)
      (by unfold spansDisjoint at hDF; exact hDF)
      (by unfold spansDisjoint at hMF; exact hMF) hReal
    have hSpR : StackRoom (sR.writeU64 (lp + LegOff.posPnl) pp2) 40 := hStR.room_after (need := 40) hSpMid
    have ⟨hMSy, _, hCapSy⟩ := kernel_syncLegMargins_spec mData fData slotIdx curSlot _ s' hf hIdx (hSpR.mono (by omega)) hSync
    have hIdSy := kernel_syncLegMargins_preserves_leg_id mData fData slotIdx curSlot _ s' hf hIdx (hSpR.mono (by omega)) hSync
    have hPosPnlSy := (syncLegMargins_exact_mm_and_cap_lock mData fData slotIdx curSlot _ s' hm hf hIdx hMF (hSpR.mono (by omega)) hSync).2.2.2
    -- Preserve `entryK` across `realizeWinnerPnl` → `storeU64 posPnl` → `syncLegMargins`
    have hREK : sR.readU64 (lp + LegOff.entryK) = kSide := by
      rw [← hMidEK]
      exact hLpV.memEqOutside_readU64 (by decide) hMR fun x hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hd.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hx)) (hm.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
    have hEK' : s'.readU64 (lp + LegOff.entryK) = kSide := by
      rw [hIdSy.2.2.2.2, readU64_eq_of_memEqRange (hNW_L LegOff.entryK (by decide)) fun x hx =>
            mem_writeU64_outside_span sR _ x _ (hNW_L LegOff.posPnl (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx), hREK]
    -- Preserve `mData.totalPosPnl` from `sR` to `s'`
    have hTotR_to_s' : s'.readU64 (mData + MktOff.totalPosPnl) = sR.readU64 (mData + MktOff.totalPosPnl) := by
      rw [hm.memEqOutside_readU64 (by decide) hMSy fun x hx hr => by
            rcases hr with h | h | h | h | h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub (by decide) hx),
          readU64_eq_of_memEqRange (hNW_M MktOff.totalPosPnl (by decide)) fun x hx =>
            mem_writeU64_outside_span sR _ x _ (hNW_L LegOff.posPnl (by decide)) fun hxL =>
              not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hxL)) (hm.inSpan_sub (by decide) hx)]
    have hRLock : sR.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) := by
      rw [← hMidLock]
      exact hf.memEqOutside_readU64 (by decide) hMR fun x hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
        · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
    have hWCap : (sR.writeU64 (lp + LegOff.posPnl) pp2).readU64 (fData + PflOff.capital) = sR.readU64 (fData + PflOff.capital) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
        mem_writeU64_outside_span sR _ x _ (hNW_L LegOff.posPnl (by decide)) fun hin =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx)
    have hWLock : (sR.writeU64 (lp + LegOff.posPnl) pp2).readU64 (fData + PflOff.totalLockedMm) = sR.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        mem_writeU64_outside_span sR _ x _ (hNW_L LegOff.posPnl (by decide)) fun hin =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx)
    have hRealizedEq : realized = (sR.readU64 (fData + PflOff.capital)).toNat - (s.readU64 (fData + PflOff.capital)).toNat := by
      dsimp only [realized]; rw [hCapSy, hWCap, hWLock, hRLock]; omega
    have hPosPnl' : s'.readU64 (lp + LegOff.posPnl) = pp2 := by
      rw [hPosPnlSy, readU64_eq_of_memEqRange (hNW_L LegOff.posPnl (by decide)) fun x hx => rfl, SvmState.readU64_writeU64_same]
    have ⟨hCapLeR, _, hRealPay, hRealTot⟩ := realizeWinnerPnl_exact_eq dData mData fData ppMid pp2
      (sB.writeU64 (lp + LegOff.entryK) kSide) sR hd hm hf hDM hDF hMF (hSpMid.mono (by omega)) hReal
    rw [hMidCap] at hCapLeR hRealPay hRealTot
    rw [hMidTot] at hRealTot
    have hRP_eq : (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + realized = curTot + exactGain := by
      rw [hTotR_to_s', hRealizedEq]; omega
    have hPP_eq : (s'.readU64 (lp + LegOff.posPnl)).toNat + realized = posPnl0 + exactGain := by
      rw [hPosPnl', hRealizedEq, ← hPpMid]; exact hRealPay
    refine ⟨rfl, hEK', hPP_eq, hRP_eq, ⟨ppMid, sB.writeU64 (lp + LegOff.entryK) kSide, hPpMid, hMidTot, hTail⟩, ?_, ?_, ?_⟩
    · intro hNonAct
      have hNA := hNonActR (by rw [hMidSt]; exact hNonAct)
      rw [hMidCap] at hNA
      have hRz0 : realized = 0 := by rw [hRealizedEq]; exact hNA.2.1
      refine ⟨hRz0, by rw [hPosPnl', hNA.1]; exact hPpMid, by rw [← hRP_eq, hRz0]; omega⟩
    · intro hAct hPosLe hCov
      by_cases hPpZ : posPnl0 + exactGain = 0
      · have hPpMid0 : ppMid = 0 := UInt64.toNat_inj.mp (by rw [hPpMid, hPpZ]; rfl)
        have hReal0 := hRealPay
        rw [hPpMid0] at hReal0
        have hPp0' : (s'.readU64 (lp + LegOff.posPnl)).toNat = 0 := by
          rw [hPosPnl', hPpMid0] at *; rw [hPosPnl']; have hZ : (0 : UInt64).toNat = 0 := rfl; rw [hZ] at hReal0; omega
        have hRz : realized = posPnl0 + exactGain := by rw [← hPP_eq, hPp0']; omega
        exact ⟨hPp0', hRz, by rw [← hRP_eq, hRz]⟩
      · have hRPoolMid : ((sB.writeU64 (lp + LegOff.entryK) kSide).readU64 (mData + MktOff.realizedPool)).toNat = rPool := by
          rw [hEqMidM MktOff.realizedPool (by decide) (by decide)]
        have hA := hRT10.1 ⟨by rw [hMidSt]; exact hAct, by rw [hMidTot, hRPoolMid]; exact hCov,
          by rw [hMidTot]; omega, by rw [hPpMid]; omega⟩
        rw [hMidCap] at hA
        have hPp0' : (s'.readU64 (lp + LegOff.posPnl)).toNat = 0 := by rw [hPosPnl', hA.1]; rfl
        have hRz : realized = posPnl0 + exactGain := by rw [← hPP_eq, hPp0']; omega
        exact ⟨hPp0', hRz, by rw [← hRP_eq, hRz]⟩
    · rw [hCapSy, hWCap, hWLock, hRLock]; exact Nat.add_le_add_right hCapLeR _
  · exact MathSpecs.floorMulDiv_exact_sandwich rawB.toNat dK (POS_SCALE.toNat * K_SCALE.toNat) (by decide)
  · have hrPos : 0 < rSide := Nat.lt_of_lt_of_le hOi hLe
    dsimp only
    exact ⟨Nat.div_le_div_right (by omega),
      Nat.le_trans (Nat.div_le_div_right (by omega) : _ ≤ (deltaP * K_SCALE.toNat * oi + rSide) / rSide)
        (by rw [Nat.add_div_right _ hrPos]; exact Nat.le_refl _)⟩

/-- **Proof A, Rule 5 Chain-State (`proofA_op10_refreshLeg_exact_gain_chain`)**:
    Directly on compiled `Program.handleRefreshLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost`
    with `cPost := commitTx c metas signers sPost`:
    pins `dAcct1, mAcct1, pAcct1` (`metas[0..2]`) and `slotIdx < 8` (`acctLegActive pAcct1 slotIdx ≠ 0 ∧ acctLegMarket pAcct1 slotIdx = metas[1].key`),
    enforces `optFlag ∈ {0, 2}`, and whenever `optFlag = 0 ∧ side ≠ SIDE_FLAT ∧ 0 < rawB ∧ entryK < kSide`
    with no `u64` saturation (`posPnl0 + exactGain < 2^64 ∧ curTot + exactGain < 2^64`):
    1. `acctLegEntryK pAcct2 slotIdx = kSide`,
    2. Exact gain conservation on `cPost` (`acctLegPosPnl pAcct2 slotIdx + (acctPflTotalCap pAcct2 - acctPflTotalCap pAcct1) = posPnl0 + exactGain` and `totalPosPnl2 + (acctPflTotalCap pAcct2 - acctPflTotalCap pAcct1) = curTot + exactGain`),
    3. Non-active (`status ≠ STATUS_ACTIVE`): `acctPflTotalCap pAcct2 = acctPflTotalCap pAcct1`, `acctLegPosPnl pAcct2 slotIdx = posPnl0 + exactGain`, `totalPosPnl2 = curTot + exactGain`,
    4. Active with pot covering claims (`curTot + exactGain ≤ rPool1`): `acctLegPosPnl pAcct2 slotIdx = 0`, `acctPflTotalCap pAcct2 = acctPflTotalCap pAcct1 + posPnl0 + exactGain`, `totalPosPnl2 + (posPnl0 + exactGain) = curTot + exactGain`. -/
theorem proofA_op10_refreshLeg_exact_gain_chain
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleRefreshLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    let optFlag : UInt8 := if 2 ≤ ix.size then byteArrayRead ix 1 else 0
    let cPost := commitTx c metas signers sPost
    3 ≤ metas.length ∧ (optFlag = 0 ∨ optFlag = 2) ∧
    ∀ (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length),
      ∃ (dAcct1 mAcct1 pAcct1 mAcct2 pAcct2 : ChainAcct) (slotIdx : Nat),
        (metas[0]'h0).key ≠ (metas[1]'h1).key ∧ (metas[0]'h0).key ≠ (metas[2]'h2).key ∧ (metas[1]'h1).key ≠ (metas[2]'h2).key ∧
      c.accts (metas[0]'h0).key = some dAcct1 ∧ c.accts (metas[1]'h1).key = some mAcct1 ∧ c.accts (metas[2]'h2).key = some pAcct1 ∧
      cPost.accts (metas[1]'h1).key = some mAcct2 ∧ cPost.accts (metas[2]'h2).key = some pAcct2 ∧
      isLiveDexAcct df.percProgId dAcct1 ∧ isLiveMktAcct df.percProgId mAcct1 ∧ isLivePflAcct df.percProgId pAcct1 ∧
      acctMktDex mAcct1 = (metas[0]'h0).key ∧ acctPflDex pAcct1 = (metas[0]'h0).key ∧
      ((metas[0]'h0).key = df.dexKey →
      ((acctMktStatus mAcct1 = STATUS_ACTIVE ∨ acctMktStatus mAcct1 = STATUS_WINDDOWN) ∧
       slotIdx < MAX_LEGS.toNat ∧
       acctLegActive pAcct1 slotIdx ≠ 0 ∧ acctLegMarket pAcct1 slotIdx = (metas[1]'h1).key ∧
       (optFlag = 0 →
         isLiveMktAcct df.percProgId mAcct2 ∧ isLivePflAcct df.percProgId pAcct2 ∧
         let side := acctLegSide pAcct1 slotIdx
         let rawB := (acctLegRawBasis pAcct1 slotIdx).toNat
         let entryK := (acctLegEntryK pAcct1 slotIdx).toNat
         let kSide := (if side == SIDE_LONG then acctMktKLong mAcct1 else acctMktKShort mAcct1).toNat
         let posPnl0 := (acctLegPosPnl pAcct1 slotIdx).toNat
         let curTot := (acctMktTotalPosPnl mAcct1).toNat
         let rPool := (acctMktRealizedPool mAcct1).toNat
         let exactGain := floorMulDiv rawB (kSide - entryK) (POS_SCALE.toNat * K_SCALE.toNat)
         let realized := acctPflTotalCap pAcct2 - acctPflTotalCap pAcct1
         side ≠ SIDE_FLAT → 0 < rawB → entryK < kSide →
         posPnl0 + exactGain < 2 ^ 64 → curTot + exactGain < 2 ^ 64 →
         acctPflTotalCap pAcct1 ≤ acctPflTotalCap pAcct2 ∧
         acctLegEntryK pAcct2 slotIdx = (if side == SIDE_LONG then acctMktKLong mAcct1 else acctMktKShort mAcct1) ∧
         (acctLegPosPnl pAcct2 slotIdx).toNat + realized = posPnl0 + exactGain ∧
         (acctMktTotalPosPnl mAcct2).toNat + realized = curTot + exactGain ∧
         (acctMktStatus mAcct1 ≠ STATUS_ACTIVE →
           realized = 0 ∧ (acctLegPosPnl pAcct2 slotIdx).toNat = posPnl0 + exactGain ∧
           (acctMktTotalPosPnl mAcct2).toNat = curTot + exactGain) ∧
         (acctMktStatus mAcct1 = STATUS_ACTIVE → posPnl0 ≤ curTot → curTot + exactGain ≤ rPool →
           (acctLegPosPnl pAcct2 slotIdx).toNat = 0 ∧ realized = posPnl0 + exactGain ∧
           (acctMktTotalPosPnl mAcct2).toNat + (posPnl0 + exactGain) = curTot + exactGain)))) := by
  intro optFlag cPost
  let sPre := serializeTx c metas signers ix df.percProgId; let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId
  have hPeel := hCall; unfold Program.handleRefreshLeg at hPeel
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨⟨n, dex, ixS, progId⟩, sP, hP0, hPeel⟩
  have hP0' := hP0; rw [hv.parseIxOnly_valid] at hP0'
  rcases Prod.mk.inj (SvmStep.ok.inj hP0').1 with ⟨rfl, rfl, rfl, rfl⟩
  cases (SvmStep.ok.inj hP0').2
  have ⟨hN3B, hPeel⟩ := bind_require_ok hPeel
  have hLen3 : 3 ≤ metas.length := by
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN3B)
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    rw [UInt64.toNat_ofNat_of_lt' (by rw [txAccSpecs_length]; have := hB.1; omega), txAccSpecs_length] at hGe
    exact hGe
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨mkt, hN1, hPeel⟩
  have hMktEq : mkt = accPtr ACC_MEM_LO specs 1 := by
    have h := hv.nextCursor_at (k := 0) (by rw [txAccSpecs_length]; omega); rw [h] at hN1; cases hN1; rfl
  subst hMktEq
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨pfl, hN2, hPeel⟩
  have hPflEq : pfl = accPtr ACC_MEM_LO specs 2 := by
    have h := hv.nextCursor_at (k := 1) (by rw [txAccSpecs_length]; omega); rw [h] at hN2; cases hN2; rfl
  subst hPflEq
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd2, hPeel⟩
  have hnd0 := nonDup_of_requireNonDup hB h0 hNd0
  have hnd1 := nonDup_of_requireNonDup hB h1 hNd1
  have hnd2 := nonDup_of_requireNonDup hB h2 hNd2
  have hNe01 : (metas[0]'h0).key ≠ (metas[1]'h1).key := txAccSpecs_nonDup_key_ne c metas signers h0 h1 (by omega) hnd0 hnd1
  have hNe02 : (metas[0]'h0).key ≠ (metas[2]'h2).key := txAccSpecs_nonDup_key_ne c metas signers h0 h2 (by omega) hnd0 hnd2
  have hNe12 : (metas[1]'h1).key ≠ (metas[2]'h2).key := txAccSpecs_nonDup_key_ne c metas signers h1 h2 (by omega) hnd1 hnd2
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr2, hPeel⟩
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hWr1).1
  have hWrt2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 ((prog_requireWritable_ok_iff ..).mp hWr2).1
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk2, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hDexM, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hDexP, hPeel⟩
  obtain ⟨dAcct1, hd1, hdOwn, hdSz, hdMag, hdSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  obtain ⟨mAcct1, hm1, hmLive, hmDexRaw, hmSpan, _, _, _⟩ := Spec.requireMktAcct_ok rfl hB h0 h1 hnd0 hnd1 hChk1 hDexM
  obtain ⟨pAcct1, hp1, hpLive, hpDexRaw, hpSpan, _, _, _⟩ := Spec.requirePflAcct_ok rfl hB h0 h2 hnd0 hnd2 hChk2 hDexP
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := ⟨hdSpan.1, hdSpan.2⟩
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) := ⟨hmSpan.1, hmSpan.2⟩
  have hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) := ⟨hpSpan.1, hpSpan.2⟩
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dAcct1 := by unfold Chain.acctOrEmpty; rw [hd1]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hm1]
  have hOr2 : c.acctOrEmpty (metas[2]'h2).key = pAcct1 := by unfold Chain.acctOrEmpty; rw [hp1]
  have hDM := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr0, hdSz]; exact Nat.le_refl _) (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _)
  have hDF := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h2 (by omega) hnd0 hnd2 (by rw [hOr0, hdSz]; exact Nat.le_refl _) (by rw [hOr2, hpLive.2.1]; exact Nat.le_refl _)
  have hMF := slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _) (by rw [hOr2, hpLive.2.1]; exact Nat.le_refl _)
  have hDM' : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size := hDM
  have hDF' : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size := hDF
  have hMF' : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size := hMF
  have hPeel := bind_loadU8_ok hPeel
  have ⟨hStReqB, hPeel⟩ := bind_require_ok hPeel
  have hStPre : acctMktStatus mAcct1 = STATUS_ACTIVE ∨ acctMktStatus mAcct1 = STATUS_WINDDOWN := by
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.status.toNat) (by rw [hOr1, hmLive.2.1]; decide)
    rw [hOr1] at hR; simp only [Bool.or_eq_true, beq_iff_eq] at hStReqB
    unfold acctMktStatus; rw [← hR]; exact hStReqB
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨curSlot, sClk, hCk, hPeel⟩
  have hSpPre : StackRoom sPre 4096 := ⟨by change 4096 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  have ⟨_, hAccCk, hStCk⟩ := getClockSlot_step curSlot sPre sClk (hSpPre.mono (by omega)) hCk
  have hSpCk : StackRoom sClk 128 := hStCk.room_after (need := 128) (hSpPre.mono (by omega))
  have hPeel := bind_loadU64_ok hPeel
  rcases bind_pureM_ok (findLegLoop_pure _ _ _) hPeel with ⟨slotIdxU, hFind, hPeel⟩
  have ⟨hSlotLtB, hPeel⟩ := bind_require_ok hPeel
  have hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotLtB)
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hLegMkt, hPeel⟩
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hEqM_Clk : ∀ (p : Ptr) (w : Nat), ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + w ≤ 2 ^ 64 →
      ∀ x, inSpanNat p w x → sClk.mem x = sPre.mem x := fun _ _ hL _ x hx =>
    hAccCk x (by unfold inSpanNat at hx; omega)
  have ⟨_, hActCk, _⟩ := findLegLoop_found_active _ _ 0 hFind hSlotLt
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hActPre : sPre.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.active) ≠ 0 := by
    change sClk.mem _ ≠ 0 at hActCk
    rw [hAccCk _ (by have := (hLpV.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).1; have := hLpV.1; have := hfV.1; omega)] at hActCk
    exact hActCk
  have hMktCk : readPubkey sClk (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.market) =
      (metas[1]'h1).key := by
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ sClk sClk).mp hLegMkt).1
    have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
    have hK1Ck : readPubkey sClk (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) = (metas[1]'h1).key := by
      have h8 : ABI.accKeyOffset.toNat = 8 := rfl
      have hSz64 : UInt64.size = 2 ^ 64 := rfl
      have hMaxI : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hK8 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 8 :=
        ptr_add_nat ABI.accKeyOffset 8 (by dsimp only [specs]; have := hI1.2.1; omega) h8
      have hK32 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)).toNat + 32 ≤ 2 ^ 64 := by
        rw [hK8]; dsimp only [specs] at hI1 ⊢; have := hI1.2.1; omega
      rw [readPubkey_eq_of_mem_agree (s2 := sPre) hK32 fun x hx =>
        hEqM_Clk _ 32 (by dsimp only [specs] at hI1 hK8 ⊢; unfold inSpanNat at hx; rw [hK8] at hx; have := hI1.1; omega) hK32 x hx]
      exact hI1.2.2.2.1
    rw [← hK1Ck, hEq]
  have hMktPre : readPubkey sPre (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.market) =
      (metas[1]'h1).key := by
    have hM32 := hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)
    rw [← hMktCk]; symm
    exact readPubkey_eq_of_mem_agree hM32.2.1 fun x hx =>
      hAccCk x (by unfold inSpanNat at hx; have := hM32.1; have := hLpV.1; have := hfV.1; omega)
  have ⟨hLegAct1, hLegMkt1⟩ := slot_leg_active_and_market (progId := df.percProgId) hB h2 hnd2 hp1 hpLive.2.1 hfV hSlotLt hActPre hMktPre
  -- Now peel `optFlag`
  have hIxB := ixPtr_bounds (progId := df.percProgId) hB
  have hOptEq : (if UInt64.ofNat ix.size ≥ 2 then sClk.readU8 ((afterAccsPtr ACC_MEM_LO specs + 8) + 1) else 0) = optFlag := by
    dsimp only [optFlag]
    have h1u : (1 : UInt64).toNat = 1 := rfl
    have h8u : (8 : UInt64).toNat = 8 := rfl
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    by_cases h2le : 2 ≤ ix.size
    · have hGeU : UInt64.ofNat ix.size ≥ 2 := UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_ofNat_of_lt' (by have := hB.2.2; omega)]; exact h2le)
      simp only [hGeU, h2le, ↓reduceIte]
      have hCk1 : sClk.mem ((afterAccsPtr ACC_MEM_LO specs + 8) + 1) = sPre.mem ((afterAccsPtr ACC_MEM_LO specs + 8) + 1) :=
        hAccCk _ (by dsimp only [specs]; have := hIxB.1; have := hIxB.2; rw [u64_add_toNat_noWrap (by omega)]; omega)
      change sClk.mem ((afterAccsPtr ACC_MEM_LO specs + 8) + 1) = byteArrayRead ix 1
      rw [hCk1]; exact serializeTx_ix_readU8 c metas signers ix df.percProgId hB 1 (by omega)
    · have hLtU : ¬ UInt64.ofNat ix.size ≥ 2 := fun h => h2le (by have := UInt64.le_iff_toNat_le.mp h; rwa [UInt64.toNat_ofNat_of_lt' (by have := hB.2.2; omega)] at this)
      simp only [hLtU, h2le, ↓reduceIte]
  have hOf2 : ∃ ofv sOpt, (if UInt64.ofNat ix.size ≥ 2 then loadU8 (afterAccsPtr ACC_MEM_LO specs + 8) 1 else pure 0) sClk = .ok ofv sOpt ∧
      (if (ofv == 2) = true then do
          let lp := Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU
          let side ← loadU8 lp LegOff.side
          let rawB ← loadU64 lp LegOff.rawBasis
          SolanaM.require (side != SIDE_FLAT && decide (rawB > 0)) PErr.positionHealthy
          let kSide ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
          let entryK ← loadU64 lp LegOff.entryK
          SolanaM.require (decide (entryK > kSide)) PErr.positionHealthy
          let loss ← Program.mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
          let avail1 ← checkedAdd64 (← loadU64 lp LegOff.posPnl) (← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.capital)
          let availTot ← checkedAdd64 avail1 (← loadU64 lp LegOff.lockedMm)
          SolanaM.require (decide (loss > availTot)) PErr.positionHealthy
          storeU8 lp LegOff.bankruptMark 1
          storeU64 lp LegOff.lastRefreshSlot curSlot
        else do
          SolanaM.require (ofv == 0) PErr.invalidParams
          let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
              (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2))
              slotIdxU curSlot false
          Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU) sOpt = .ok () sPost := by
    by_cases hGe : UInt64.ofNat ix.size ≥ 2
    · simp only [hGe, ↓reduceIte, bind_ok_iff] at hPeel ⊢
      rcases hPeel with ⟨ofv, sOpt, hOf, hRest⟩
      exact ⟨ofv, sOpt, hOf, hRest⟩
    · simp only [hGe, ↓reduceIte, bind_ok_iff, pure_ok_iff] at hPeel ⊢
      rcases hPeel with ⟨ofv, sOpt, ⟨rfl, rfl⟩, hRest⟩
      exact ⟨0, sOpt, ⟨rfl, rfl⟩, hRest⟩
  rcases hOf2 with ⟨ofv, sOpt, hOf, hPeelOpt⟩
  have hOfEq : ofv = optFlag := by
    by_cases h2le : UInt64.ofNat ix.size ≥ 2
    · simp only [h2le, ↓reduceIte, loadU8_ok_iff] at hOf; rcases hOf with ⟨rfl, rfl⟩; simpa [h2le] using hOptEq
    · simp only [h2le, ↓reduceIte, pure_ok_iff] at hOf; rcases hOf with ⟨rfl, rfl⟩; simpa [h2le] using hOptEq
  have hOptS : sOpt = sClk := by
    by_cases h2le : UInt64.ofNat ix.size ≥ 2
    · simp only [h2le, ↓reduceIte, loadU8_ok_iff] at hOf; exact hOf.2
    · simp only [h2le, ↓reduceIte, pure_ok_iff] at hOf; exact hOf.2
  have hOptVals : optFlag = 0 ∨ optFlag = 2 := by
    rw [hOfEq] at hPeelOpt
    by_cases hOpt2B : (optFlag == 2) = true
    · exact Or.inr (beq_iff_eq.mp hOpt2B)
    · have hF2' : (optFlag == 2) = false := Bool.eq_false_iff.mpr hOpt2B
      simp only [hF2', Bool.false_eq_true, ↓reduceIte] at hPeelOpt
      have ⟨hReq0, _⟩ := bind_require_ok hPeelOpt
      exact Or.inl (beq_iff_eq.mp hReq0)
  have hC2M := commitTx_writable_at_slot c metas signers sPost hWrt1 h1 rfl hnd1
  have hC2P := commitTx_writable_at_slot c metas signers sPost hWrt2 h2 rfl hnd2
  refine ⟨hLen3, hOptVals, fun _ _ _ => ⟨dAcct1, mAcct1, pAcct1,
    readChainAcctFromSlot sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty (metas[1]'h1).key).executable,
    readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2) (c.acctOrEmpty (metas[2]'h2).key).executable,
    slotIdxU.toNat, hNe01, hNe02, hNe12, hd1, hm1, hp1, hC2M, hC2P,
    ⟨hdOwn, hdSz, hdMag⟩, hmLive, hpLive, hmDexRaw, hpDexRaw, fun hDexIsKey => ?_⟩⟩
  refine ⟨hStPre, hSlotLt, hLegAct1, hLegMkt1, fun hOpt0 => ?_⟩
  rw [hOfEq, hOpt0, hOptS] at hPeelOpt
  have hOpt0F : ((0 : UInt8) == 2) = false := rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hOpt0F]; decide))] at hPeelOpt
  have ⟨_, hPeel⟩ := bind_require_ok hPeelOpt
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨sf, sSet, hSet, hFree⟩
  -- `settleAndRefreshLeg` preserves outside `d/m/f` + `magic` + `side` + `rawBasis`
  have ⟨hOutSet, _, hMagMSet, hMagPSet, hSideSet, hRawSet⟩ :=
    settleRefresh_preserves_outside_data4 hdV hmV hfV hSlotLt hDM' hDF' hMF' (hSpCk.mono (by omega)) hSet
  have ⟨hFrMem, _, _, _⟩ := kernel_freeLegIfEmpty_spec _ slotIdxU sSet sPost hfV hSlotLt hFree
  have hFreeSt := kernel_freeLegIfEmpty_state _ slotIdxU sSet sPost hfV hSlotLt hFree
  -- `sPost` preserves slot headers (`< dataPtr j`) for `mAcct` and `pAcct` (outside `d/m/f`)
  have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hOutAllPost : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size x →
      sPost.mem x = sPre.mem x := fun x hx hd' hm' hf' => by
    rw [hFrMem x (fun h => hf' (legPtrAt_inSpan_pfl hfV hSlotLt h)),
        hOutSet x hx hd' hm' hf',
        hAccCk x (by omega)]
  have hHdrM := readChainAcct_live_pres_of_hdr_agree hB h1 hnd1 hm1 hmLive.2.1 fun x hLo hHi =>
    hOutAllPost x (by have := (serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1).1; omega)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h0 hnd1 hnd0 (by rw [hOr0, hdSz]; exact Nat.le_refl _) hLo hHi)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _) hLo hHi)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h2 hnd1 hnd2 (by rw [hOr2, hpLive.2.1]; exact Nat.le_refl _) hLo hHi)
  have hHdrP := readChainAcct_live_pres_of_hdr_agree hB h2 hnd2 hp1 hpLive.2.1 fun x hLo hHi =>
    hOutAllPost x (by have := (serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2).1; omega)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h2 h0 hnd2 hnd0 (by rw [hOr0, hdSz]; exact Nat.le_refl _) hLo hHi)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h2 h1 hnd2 hnd1 (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _) hLo hHi)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h2 h2 hnd2 hnd2 (by rw [hOr2, hpLive.2.1]; exact Nat.le_refl _) hLo hHi)
  have hDisjHdrLp := legPtrAt_disj_hdr hfV hSlotLt
  have hHdrV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.headerSize :=
    ⟨hfV.1, by have := hfV.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hU0 : UInt64.ofNat 0 = (0 : UInt64) := rfl
  have hMagM2 : acctMagic (readChainAcctFromSlot sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1)
      (c.acctOrEmpty (metas[1]'h1).key).executable) = MAGIC_MARKET := by
    unfold acctMagic
    rw [readChainAcctFromSlot_readU32 _ _ _ _ 0 (by rw [hHdrM.2.2.1]; decide) (by rw [hHdrM.2.2.1]; exact hHdrM.2.2.2)]
    rw [hU0, u64_add_0]
    have hFrM0 : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) =
        sSet.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) :=
      readU32_eq_of_mem_agree (by have := hmV.2; have : MktOff.size.toNat = 464 := rfl; omega) fun x hx =>
        hFrMem x fun hL => not_inSpan_of_spansDisjoint hMF' (legPtrAt_inSpan_pfl hfV hSlotLt hL)
          (hmV.inSpan_sub (off := 0) (w := 4) (by decide) (by rw [u64_add_0]; exact ⟨hx.1, hx.2⟩))
    have hPreM0 : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) = MAGIC_MARKET := by
      have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h1 hnd1 (off := 0) (by rw [hOr1, hmLive.2.1]; decide)
      dsimp only [specs]
      rw [hOr1] at hR; change _ = acctMagic mAcct1 at hR; rw [hU0, u64_add_0] at hR; rw [hR, hmLive.2.2]
    have hClkM0 : sClk.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) =
        sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) :=
      readU32_eq_of_mem_agree (by have := hmV.2; have : MktOff.size.toNat = 464 := rfl; omega) fun x hx =>
        hAccCk x (by have := hmV.1; unfold inSpanNat at hx; omega)
    rw [hFrM0, hMagMSet, hClkM0, hPreM0]
  have hMagP2 : acctMagic (readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable) = MAGIC_PORTFOLIO := by
    unfold acctMagic
    rw [readChainAcctFromSlot_readU32 _ _ _ _ 0 (by rw [hHdrP.2.2.1]; decide) (by rw [hHdrP.2.2.1]; exact hHdrP.2.2.2)]
    rw [hU0, u64_add_0]
    have hFrP0 : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) =
        sSet.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) :=
      readU32_eq_of_mem_agree (by have := hfV.2; have : PflOff.size.toNat = 976 := rfl; omega) fun x hx =>
        hFrMem x fun hL => not_inSpan_of_spansDisjoint hDisjHdrLp hL
          (hHdrV.inSpan_sub (off := 0) (w := 4) (by decide) (by rw [u64_add_0]; exact ⟨hx.1, hx.2⟩))
    have hPreP0 : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) = MAGIC_PORTFOLIO := by
      have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h2 hnd2 (off := 0) (by rw [hOr2, hpLive.2.1]; decide)
      dsimp only [specs]
      rw [hOr2] at hR; change _ = acctMagic pAcct1 at hR; rw [hU0, u64_add_0] at hR; rw [hR, hpLive.2.2]
    have hClkP0 : sClk.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) =
        sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) :=
      readU32_eq_of_mem_agree (by have := hfV.2; have : PflOff.size.toNat = 976 := rfl; omega) fun x hx =>
        hAccCk x (by have := hfV.1; unfold inSpanNat at hx; omega)
    rw [hFrP0, hMagPSet, hClkP0, hPreP0]
  refine ⟨⟨hmLive.1.symm ▸ hHdrM.1, hHdrM.2.1, hMagM2⟩, ⟨hpLive.1.symm ▸ hHdrP.1, hHdrP.2.1, hMagP2⟩, ?_⟩
  dsimp only
  intro hSide hRaw hWin hNoSatP hNoSatT
  have hPreEq : ∀ (a : ChainAcct) (j : Nat) (hj : j < metas.length)
      (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      c.accts (metas[j]'hj).key = some a →
      ∀ (off : UInt64), off.toNat + 8 ≤ a.data.size →
      sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs j) + off) = byteArrayReadU64 a.data off.toNat := by
    intro a j hj hnd ha off ho
    have hD := hB.valid_input df.percProgId
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [ha]
    have hMaxI : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    dsimp only [specs] at hI ⊢
    have hDP : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 :=
      ptr_add_nat ABI.accDataOffset 88 (by have := hI.2.1; rw [hOr] at this; omega) rfl
    have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by rw [hDP]; have := hI.2.1; rw [hOr] at this; omega), hDP]; have := hI.2.1; rw [hOr] at this; omega
    rw [readU64_eq_of_mem_agree (s2 := sPre) hNW fun x hx =>
      hAccCk x (by unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by rw [hDP]; have := hI.2.1; rw [hOr] at this; omega), hDP] at hx; have := hI.1; omega)]
    exact slot_rdU64 hB hj hnd ha off ho
  have hPreM := hPreEq mAcct1 1 h1 hnd1 hm1
  have hPreP := hPreEq pAcct1 2 h2 hnd2 hp1
  have hPreL64 : ∀ (off : UInt64), off.toNat + 8 ≤ PflOff.legStride.toNat →
      sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + off) =
        byteArrayReadU64 pAcct1.data (legOffNat slotIdxU.toNat + off.toNat) := fun off ho => by
    have hSlotLt8 : slotIdxU.toNat < 8 := hSlotLt
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    have h976 : PflOff.size.toNat = 976 := rfl
    have hHo : off.toNat + 8 ≤ 104 := by rw [← h104]; exact ho
    have hLegSz : legOffNat slotIdxU.toNat + off.toNat + 8 ≤ 976 := by
      unfold legOffNat; rw [h144, h104]; omega
    have hLegBound : legOffNat slotIdxU.toNat + off.toNat < 2 ^ 64 := by omega
    have hAdd : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + off =
        AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + UInt64.ofNat (legOffNat slotIdxU.toNat + off.toNat) := by
      apply UInt64.toNat_inj.mp
      dsimp only [specs] at hfV ⊢
      have hf976 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat + 976 < 2 ^ 64 := by
        have := hfV.2; rw [h976] at this; exact this
      have hMul : (slotIdxU * PflOff.legStride).toNat = slotIdxU.toNat * 104 := by rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
      have hA1 : (PflOff.headerSize + slotIdxU * PflOff.legStride).toNat = 144 + slotIdxU.toNat * 104 := by
        rw [u64_add_toNat_noWrap (by rw [h144, hMul]; omega), h144, hMul]
      have hBase : (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU).toNat =
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat + (144 + slotIdxU.toNat * 104) := by
        unfold Program.legPtrAt; rw [u64_add_assoc, u64_add_toNat_noWrap (by rw [hA1]; omega), hA1]
      have hL := (hLpV.off_noWrap (off := off) (w := 8) ho (by decide)).1
      dsimp only [specs] at hL
      have hOffNoW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat +
          (legOffNat slotIdxU.toNat + off.toNat) < 2 ^ 64 := by omega
      rw [hL, hBase, u64_add_ofNat_toNat_noWrap hOffNoW]
      unfold legOffNat; rw [h144, h104]; omega
    rw [hAdd]; exact hPreP (UInt64.ofNat (legOffNat slotIdxU.toNat + off.toNat))
      (by rw [UInt64.toNat_ofNat_of_lt' hLegBound, hpLive.2.1]; exact hLegSz)
      |>.trans (by rw [UInt64.toNat_ofNat_of_lt' hLegBound])
  have hPreSide : sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.side) =
      acctLegSide pAcct1 slotIdxU.toNat := by
    have hSlotLt8 : slotIdxU.toNat < 8 := hSlotLt
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    have h976 : PflOff.size.toNat = 976 := rfl; have hS1 : LegOff.side.toNat = 1 := rfl
    dsimp only [specs] at hfV ⊢
    have hf976 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat + 976 < 2 ^ 64 := by
      have := hfV.2; rw [h976] at this; exact this
    have hMul : (slotIdxU * PflOff.legStride).toNat = slotIdxU.toNat * 104 := by rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
    have hA1 : (PflOff.headerSize + slotIdxU * PflOff.legStride).toNat = 144 + slotIdxU.toNat * 104 := by
      rw [u64_add_toNat_noWrap (by rw [h144, hMul]; omega), h144, hMul]
    have hBase : (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU).toNat =
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat + (144 + slotIdxU.toNat * 104) := by
      unfold Program.legPtrAt; rw [u64_add_assoc, u64_add_toNat_noWrap (by rw [hA1]; omega), hA1]
    have hLegSz : legOffNat slotIdxU.toNat + LegOff.side.toNat + 1 ≤ 976 := by
      unfold legOffNat; rw [h144, h104, hS1]; omega
    have hAdd : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side =
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + UInt64.ofNat (legOffNat slotIdxU.toNat + LegOff.side.toNat) := by
      apply UInt64.toNat_inj.mp
      have hL := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1
      dsimp only [specs] at hL
      have hOffNoW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat +
          (legOffNat slotIdxU.toNat + LegOff.side.toNat) < 2 ^ 64 := by omega
      rw [hL, hBase, u64_add_ofNat_toNat_noWrap hOffNoW]
      unfold legOffNat; rw [h144, h104, hS1]; omega
    rw [hAdd]
    change sClk.mem _ = byteArrayRead pAcct1.data (legOffNat slotIdxU.toNat + LegOff.side.toNat)
    have hNW1 := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1
    dsimp only [specs] at hNW1
    have hSideGe : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + UInt64.ofNat (legOffNat slotIdxU.toNat + LegOff.side.toNat)).toNat := by
      rw [← hAdd, hNW1]; have := hLpV.1; omega
    rw [hAccCk _ (by omega)]
    have hOffOk : legOffNat slotIdxU.toNat + LegOff.side.toNat + 1 ≤ (c.acctOrEmpty (metas[2]'h2).key).data.size := by
      rw [hOr2, hpLive.2.1]; omega
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h2 hnd2 (off := legOffNat slotIdxU.toNat + LegOff.side.toNat) hOffOk
    rw [hOr2] at hR; exact hR
  have hPreRaw : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.rawBasis) =
      acctLegRawBasis pAcct1 slotIdxU.toNat := by simpa [acctLegRawBasis] using hPreL64 LegOff.rawBasis (by decide)
  have hPreEK : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.entryK) =
      acctLegEntryK pAcct1 slotIdxU.toNat := by simpa [acctLegEntryK] using hPreL64 LegOff.entryK (by decide)
  have hPrePP : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.posPnl) =
      acctLegPosPnl pAcct1 slotIdxU.toNat := by simpa [acctLegPosPnl] using hPreL64 LegOff.posPnl (by decide)
  have hPreCap : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + PflOff.capital) = acctPflCapital pAcct1 := by
    simpa [acctPflCapital] using hPreP PflOff.capital (by rw [hpLive.2.1]; decide)
  have hPreLock : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + PflOff.totalLockedMm) = acctPflTotalLockedMm pAcct1 := by
    simpa [acctPflTotalLockedMm] using hPreP PflOff.totalLockedMm (by rw [hpLive.2.1]; decide)
  have hPreKS : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) +
      if sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.side) == SIDE_LONG
      then MktOff.kLong else MktOff.kShort) =
      if acctLegSide pAcct1 slotIdxU.toNat == SIDE_LONG then acctMktKLong mAcct1 else acctMktKShort mAcct1 := by
    rw [hPreSide]; split
    · simpa [acctMktKLong] using hPreM MktOff.kLong (by rw [hmLive.2.1]; decide)
    · simpa [acctMktKShort] using hPreM MktOff.kShort (by rw [hmLive.2.1]; decide)
  have hPreTot : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.totalPosPnl) = acctMktTotalPosPnl mAcct1 := by
    simpa [acctMktTotalPosPnl] using hPreM MktOff.totalPosPnl (by rw [hmLive.2.1]; decide)
  have hPrePool : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.realizedPool) = acctMktRealizedPool mAcct1 := by
    simpa [acctMktRealizedPool] using hPreM MktOff.realizedPool (by rw [hmLive.2.1]; decide)
  have hPreSt : sClk.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.status) = acctMktStatus mAcct1 := by
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.status.toNat) (by rw [hOr1, hmLive.2.1]; decide)
    rw [hOr1] at hR; change _ = acctMktStatus mAcct1 at hR
    dsimp only [specs] at hmV ⊢
    have hStEq : MktOff.status = UInt64.ofNat MktOff.status.toNat := rfl
    have hInGe : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + UInt64.ofNat MktOff.status.toNat).toNat := by
      rw [← hStEq]
      have := (hmV.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).1
      have := hmV.1; omega
    change sClk.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status) = _
    rw [hStEq]; change sClk.mem _ = _; rw [hAccCk _ (by have := hInGe; omega)]; exact hR
  -- Since `rawB > 0` and `settleAndRefreshLeg` preserves `rawBasis`, `freeLegIfEmpty` leaves `sPost = sSet`!
  have hSetEq := (proofA_settle_exact_gain_credited_k_scale
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU curSlot sf false sClk sSet
    hdV hmV hfV hSlotLt hDM' hDF' hMF' (hSpCk.mono (by omega)) hSet).1
  rw [hPreKS, hPreSide, hPreRaw, hPreEK, hPrePP, hPreTot, hPrePool] at hSetEq
  have hSetOk := hSetEq hSide hRaw hWin hNoSatP hNoSatT
  have hRawSetPos : 0 < (sSet.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.rawBasis)).toNat := by
    rw [hRawSet, hPreRaw]; exact hRaw
  have hsPostEq : sPost = sSet := by
    rcases hFreeSt with rfl | ⟨_, hR0, _⟩
    · rfl
    · exact absurd (by rw [hR0]; rfl) (Nat.ne_of_gt hRawSetPos)
  subst hsPostEq
  -- Readback of `cPost` fields from `sPost`
  have hPostP64 : ∀ (off : UInt64), off.toNat + 8 ≤ PflOff.size.toNat →
      byteArrayReadU64 (readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
        (c.acctOrEmpty (metas[2]'h2).key).executable).data off.toNat =
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + off) := fun off ho => by
    have := readChainAcctFromSlot_readU64 sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable off.toNat (by rw [hHdrP.2.2.1]; exact ho)
      (by have := (hfV.off_noWrap (off := off) (w := 8) ho (by decide)).2.1; rw [u64_add_toNat_noWrap (by have := hfV.2; omega)] at this; exact this)
    simpa [UInt64.ofNat_toNat] using this
  have hPostM64 : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
      byteArrayReadU64 (readChainAcctFromSlot sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1)
        (c.acctOrEmpty (metas[1]'h1).key).executable).data off.toNat =
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + off) := fun off ho => by
    have := readChainAcctFromSlot_readU64 sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1)
      (c.acctOrEmpty (metas[1]'h1).key).executable off.toNat (by rw [hHdrM.2.2.1]; exact ho)
      (by have := (hmV.off_noWrap (off := off) (w := 8) ho (by decide)).2.1; rw [u64_add_toNat_noWrap (by have := hmV.2; omega)] at this; exact this)
    simpa [UInt64.ofNat_toNat] using this
  have hPostL64 : ∀ (off : UInt64), off.toNat + 8 ≤ PflOff.legStride.toNat →
      byteArrayReadU64 (readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
        (c.acctOrEmpty (metas[2]'h2).key).executable).data (legOffNat slotIdxU.toNat + off.toNat) =
      sPost.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + off) := fun off ho => by
    have hSlotLt8 : slotIdxU.toNat < 8 := hSlotLt
    dsimp only [specs]
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    have h976 : PflOff.size.toNat = 976 := rfl
    have hHo : off.toNat + 8 ≤ 104 := by rw [← h104]; exact ho
    have hLegSz : legOffNat slotIdxU.toNat + off.toNat + 8 ≤ 976 := by
      unfold legOffNat; rw [h144, h104]; omega
    have hLegBound : legOffNat slotIdxU.toNat + off.toNat < 2 ^ 64 := by omega
    have hf976 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat + 976 < 2 ^ 64 := by
      have := hfV.2; rw [h976] at this; exact this
    have hMul : (slotIdxU * PflOff.legStride).toNat = slotIdxU.toNat * 104 := by rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
    have hA1 : (PflOff.headerSize + slotIdxU * PflOff.legStride).toNat = 144 + slotIdxU.toNat * 104 := by
      rw [u64_add_toNat_noWrap (by rw [h144, hMul]; omega), h144, hMul]
    have hBase : (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU).toNat =
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat + (144 + slotIdxU.toNat * 104) := by
      unfold Program.legPtrAt; rw [u64_add_assoc, u64_add_toNat_noWrap (by rw [hA1]; omega), hA1]
    have hAdd : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + off =
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + UInt64.ofNat (legOffNat slotIdxU.toNat + off.toNat) := by
      apply UInt64.toNat_inj.mp
      have hL := (hLpV.off_noWrap (off := off) (w := 8) ho (by decide)).1
      dsimp only [specs] at hL
      have hOffNoW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat +
          (legOffNat slotIdxU.toNat + off.toNat) < 2 ^ 64 := by omega
      rw [hL, hBase, u64_add_ofNat_toNat_noWrap hOffNoW]
      unfold legOffNat; rw [h144, h104]; omega
    have hR := hPostP64 (UInt64.ofNat (legOffNat slotIdxU.toNat + off.toNat))
      (by rw [UInt64.toNat_ofNat_of_lt' hLegBound, h976]; exact hLegSz)
    dsimp only [specs] at hR
    rw [UInt64.toNat_ofNat_of_lt' hLegBound, ← hAdd] at hR
    exact hR
  have hCap2 : acctPflTotalCap (readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable) =
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + PflOff.capital)).toNat +
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + PflOff.totalLockedMm)).toNat := by
    unfold acctPflTotalCap acctPflCapital acctPflTotalLockedMm
    rw [hPostP64 PflOff.capital (by decide), hPostP64 PflOff.totalLockedMm (by decide)]
  have hCap1 : acctPflTotalCap pAcct1 =
      (sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + PflOff.capital)).toNat +
      (sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + PflOff.totalLockedMm)).toNat := by
    unfold acctPflTotalCap; rw [hPreCap, hPreLock]
  have hEK2 : acctLegEntryK (readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable) slotIdxU.toNat =
      sPost.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.entryK) := by
    simpa [acctLegEntryK] using hPostL64 LegOff.entryK (by decide)
  have hPP2 : acctLegPosPnl (readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable) slotIdxU.toNat =
      sPost.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.posPnl) := by
    simpa [acctLegPosPnl] using hPostL64 LegOff.posPnl (by decide)
  have hTot2 : acctMktTotalPosPnl (readChainAcctFromSlot sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1)
      (c.acctOrEmpty (metas[1]'h1).key).executable) =
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.totalPosPnl) := by
    simpa [acctMktTotalPosPnl] using hPostM64 MktOff.totalPosPnl (by decide)
  have hCapLe : acctPflTotalCap pAcct1 ≤ acctPflTotalCap (readChainAcctFromSlot sPost (metas[2]'h2).key
      (accPtr ACC_MEM_LO specs 2) (c.acctOrEmpty (metas[2]'h2).key).executable) := by
    rw [hCap2, hCap1]; exact hSetOk.2.2.2.2.2.2.2
  rw [hCap2, hCap1, hEK2, hPP2, hTot2] at *
  rcases hSetOk with ⟨_, hEK', hPP', hRP', _, hNonAct', hAct', _⟩
  refine ⟨hCapLe, hEK', hPP', hRP', ?_, ?_⟩
  · intro hNA; exact hNonAct' (by rw [hPreSt]; exact hNA)
  · intro hA hPosLe hCov; exact hAct' (by rw [hPreSt]; exact hA) hPosLe hCov

/-! ### Op 12 (`handleLiquidate`) Rules 2 & 3 — Non-Vacuous Trigger, Contrapositive & Cut 9b Flat Fee -/

private theorem zeroWordsLoop_zero_u64 (base : Ptr) :
    ∀ (k : Nat) (o nw i : UInt64) (s s' : SvmState),
      nw.toNat = k → i.toNat < k →
      (base + o).toNat + k * 8 ≤ 2 ^ 64 → o.toNat + k * 8 < 2 ^ 64 →
      Program.zeroWordsLoop base o nw s = .ok () s' →
      s'.readU64 (base + o + i * 8) = 0 := by
  intro k; induction k with
  | zero => intro _ _ i _ _ _ hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k' ih =>
    intro o nw i s s' hnw hi hBNW hONW hok
    have hne : (nw == 0) = false := beq_false_of_ne fun h => by rw [h] at hnw; cases hnw
    unfold Program.zeroWordsLoop at hok; simp only [hne] at hok
    rcases (bind_ok_iff ..).mp hok with ⟨_, s1, hst, hrec⟩
    rw [storeU64_ok_iff] at hst; subst s1
    have hnw1 : (nw - 1).toNat = k' := by rw [u64_sub_toNat_noWrap (by change 1 ≤ nw.toNat; omega)]; change nw.toNat - 1 = k'; omega
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have ho8 : (o + 8).toNat = o.toNat + 8 := u64_add_toNat_noWrap (by omega)
    have hbo8 : base + (o + 8) = base + o + 8 := (u64_add_assoc base o 8).symm
    by_cases hi0 : i = 0
    · subst hi0; rw [show (0 : UInt64) * 8 = 0 from rfl, u64_add_0]
      have hOut : s'.mem = (s.writeU64 (base + o) 0).mem → s'.readU64 (base + o) = 0 := fun heq => by
        have hR := readU64_eq_of_mem_agree (p := base + o) (s1 := s') (s2 := s.writeU64 (base + o) 0)
          (by rw [Nat.succ_mul] at hBNW; omega) fun x _ => congrFun heq x
        rw [hR, SvmState.readU64_writeU64_same]
      cases k' with
      | zero =>
        unfold Program.zeroWordsLoop at hrec
        have hnw0 : nw - 1 = 0 := UInt64.toNat_inj.mp hnw1
        simp only [hnw0, beq_self_eq_true, ↓reduceDIte, pure_ok_iff] at hrec
        exact hOut (by rw [hrec.2])
      | succ k'' =>
        have hbo8N : (base + (o + 8)).toNat = (base + o).toNat + 8 := by
          rw [hbo8]; exact u64_add_toNat_noWrap (by rw [Nat.succ_mul] at hBNW; omega)
        have hW := zeroWordsLoop_writesWithin base (o + 8) (nw - 1)
          (by rw [hbo8N, hnw1]; rw [Nat.succ_mul] at hBNW; omega)
          (by rw [ho8, hnw1]; rw [Nat.succ_mul] at hONW; omega)
          (s.writeU64 (base + o) 0) () s' hrec
        have hR := readU64_eq_of_mem_agree (p := base + o) (s1 := s') (s2 := s.writeU64 (base + o) 0)
          (by rw [Nat.succ_mul] at hBNW; omega) fun x hx =>
          hW x (fun hin => by unfold inSpanNat at hx hin; rw [hbo8N] at hin; omega)
        rw [hR, SvmState.readU64_writeU64_same]
    · have hiPos : 0 < i.toNat := UInt64.lt_iff_toNat_lt.mp (UInt64.pos_iff_ne_zero.mpr hi0)
      have hkPos : 1 ≤ k' := by omega
      have hbo8N : (base + (o + 8)).toNat = (base + o).toNat + 8 := by
        rw [hbo8]; exact u64_add_toNat_noWrap (by rw [Nat.succ_mul] at hBNW; omega)
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have him1 : (i - 1).toNat = i.toNat - 1 := u64_sub_toNat_noWrap (by omega)
      have hEqPtr : base + (o + 8) + (i - 1) * 8 = base + o + i * 8 := by
        apply UInt64.toNat_inj.mp
        have hi8 : (i * 8).toNat = i.toNat * 8 := by
          rw [UInt64.toNat_mul, h8, Nat.mod_eq_of_lt (by rw [Nat.succ_mul] at hONW; have := Nat.mul_le_mul_right 8 hi; rw [Nat.succ_mul] at this; omega)]
        have him18 : ((i - 1) * 8).toNat = (i.toNat - 1) * 8 := by
          rw [UInt64.toNat_mul, him1, h8, Nat.mod_eq_of_lt (by rw [Nat.succ_mul] at hONW; have := Nat.mul_le_mul_right 8 hi; rw [Nat.succ_mul] at this; omega)]
        have hSub8 : (i.toNat - 1) * 8 = i.toNat * 8 - 8 := Nat.sub_mul i.toNat 1 8
        have hMulLe : i.toNat * 8 ≤ k' * 8 := Nat.mul_le_mul_right 8 (by omega)
        have hAddA : (base + (o + 8) + (i - 1) * 8).toNat = (base + (o + 8)).toNat + ((i - 1) * 8).toNat :=
          u64_add_toNat_noWrap (by rw [hbo8N, him18, hSub8]; rw [Nat.succ_mul] at hBNW; omega)
        have hAddB : (base + o + i * 8).toNat = (base + o).toNat + (i * 8).toNat :=
          u64_add_toNat_noWrap (by rw [hi8]; rw [Nat.succ_mul] at hBNW; omega)
        rw [hAddA, hbo8N, him18, hSub8, hAddB, hi8]; omega
      rw [← hEqPtr]
      exact ih (o + 8) (nw - 1) (i - 1) (s.writeU64 (base + o) 0) s' hnw1 (by rw [him1]; omega)
        (by rw [hbo8N]; rw [Nat.succ_mul] at hBNW; omega) (by rw [ho8]; rw [Nat.succ_mul] at hONW; omega) hrec

private theorem mulDiv64Ceil_meta (a b d ret : UInt64) (s s' : SvmState)
    (h : Math.mulDiv64Ceil a b d s = .ok ret s') : SvmMetaEq s s' :=
  SvmMetaPres.mdc a b d s ret s' h

private theorem computeMarginWithFloor_meta (effQty markPrice bps floor ret : UInt64) (s s' : SvmState)
    (h : Program.computeMarginWithFloor effQty markPrice bps floor s = .ok ret s') : SvmMetaEq s s' :=
  computeMarginWithFloor_pres effQty markPrice bps floor s ret s' h

private theorem cpi_ptr_add_A {b : UInt64} (c : UInt64) (n : Nat) (h : b.toNat + n < 2 ^ 64) (hc : c.toNat = n) :
    (b + c).toNat = b.toNat + n := by
  rw [u64_add_toNat_noWrap (by rw [hc]; exact h), hc]

private theorem defaultCpiHandler_splTransferChecked_bal_A
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hNotSelf : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hSrcDNW : (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64) (hDstDNW : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hSrcLNW : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64) (hDstLNW : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hDisjSD : spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8)
    (hDisjSL_SD : spansDisjoint src.lamportsPtr 8 (src.dataPtr + 64) 8)
    (hDisjSL_DD : spansDisjoint src.lamportsPtr 8 (dst.dataPtr + 64) 8)
    (hDisjDL_SD : spansDisjoint dst.lamportsPtr 8 (src.dataPtr + 64) 8)
    (hDisjDL_DD : spansDisjoint dst.lamportsPtr 8 (dst.dataPtr + 64) 8)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    cpiCalleeIsWritable mem inv 0 src = true ∧ cpiCalleeIsWritable mem inv 2 dst = true ∧
    memEq32 mem src.ownerPtr inv.progKeyPtr = true ∧ memEq32 mem dst.ownerPtr inv.progKeyPtr = true ∧
    src.dataLen = 165 ∧ dst.dataLen = 165 ∧
    amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
    memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
    (∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
      ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) := by
  have hBase := defaultCpiHandler_splTransferChecked_ok mem mem' inv src mint dst auth rest hProg hLen hOp hInfos hOk
  have hGen := defaultCpiHandler_splTransferChecked_general_frame mem mem' inv src mint dst auth rest hProg hLen hOp hInfos hOk hSrcDNW hDstDNW hSrcLNW hDstLNW
  rcases hBase with ⟨hW0, hW2, _, hSrcOwn, _, hDstOwn, hSrcSz, hDstSz, _, _, _, _, _, _, _, hAmtLe, _, hNonNatSpec⟩
  rcases hGen with ⟨_, _, hGenFrame⟩
  have hNatSpec :
      (memReadU64 mem (dst.dataPtr + 64)).toNat + (memReadU64 mem (inv.dataPtr + 1)).toNat < 2 ^ 64 ∧
      memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1) ∧
      memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + memReadU64 mem (inv.dataPtr + 1) := by
    by_cases hNN : memReadU32 mem (src.dataPtr + 109) = 0
    · rcases hNonNatSpec hNotSelf hNN hDisjSD hSrcDNW hDstDNW with ⟨hOv, hS', hD', _⟩
      exact ⟨hOv, hS', hD'⟩
    · have hNatT : (memReadU32 mem (src.dataPtr + 109) != 0) = true := bne_iff_ne.mpr hNN
      rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
      have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
          memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by rw [hw0, hw1, hw2, hw3]; decide
      have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 && memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
          memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c && memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by rw [hw0, hw1, hw2, hw3]; decide
      have hLen1 : ¬ (inv.dataLen < 1) := fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; have : (1 : UInt64).toNat = 1 := rfl; have : (10 : UInt64).toNat = 10 := rfl; omega
      have hLen10 : ¬ (inv.dataLen < 10) := fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
      unfold defaultCpiHandler at hOk
      simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
        show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
      by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) ||
          mem (mint.dataPtr + 45) != 1 || mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
          !memEq32 mem src.dataPtr mint.keyPtr) = true
      · simp only [hMintBad, ↓reduceIte] at hOk; cases hOk
      simp only [hMintBad, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hVABad : (!(cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
          cpiCalleeIsSigner mem inv 3 auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
          memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
          (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
          memEq32 mem src.dataPtr dst.dataPtr)) = true
      · simp only [hVABad, ↓reduceIte] at hOk; cases hOk
      simp only [hVABad, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hNatMis : ((memReadU32 mem (src.dataPtr + 109) != 0) != (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
      · simp only [hNatMis, ↓reduceIte] at hOk; cases hOk
      simp only [hNatMis, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hNoAuth : (!memEq32 mem (src.dataPtr + 32) auth.keyPtr &&
          !(!memEq32 mem (src.dataPtr + 32) auth.keyPtr && memReadU32 mem (src.dataPtr + 72) == 1 &&
            memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1)))) = true
      · simp only [hNoAuth, ↓reduceIte] at hOk; cases hOk
      simp only [hNoAuth, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hLowBal : memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)
      · simp only [hLowBal, ↓reduceIte] at hOk; cases hOk
      simp only [hLowBal, hNotSelf, Bool.false_eq_true, ↓reduceIte] at hOk
      let amt := memReadU64 mem (inv.dataPtr + 1)
      let isDel := !memEq32 mem (src.dataPtr + 32) auth.keyPtr && (memReadU32 mem (src.dataPtr + 72) == 1) &&
        memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ amt)
      let m0 := if isDel then
          let newDel := memReadU64 mem (src.dataPtr + 121) - amt
          let md := memWriteU64 mem (src.dataPtr + 121) newDel
          if newDel == 0 then memZeroBytes md (src.dataPtr + 72) 36 else md
        else mem
      let m1 := memWriteU64 m0 (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt)
      let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
      let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt)
      change (if dstAmt + amt < dstAmt then (1, mem)
        else if (memReadU32 mem (src.dataPtr + 109) != 0) = true then
          if (decide (memReadU64 m2 src.lamportsPtr < amt) || decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true then (1, mem)
          else (0, memWriteU64 (memWriteU64 m2 src.lamportsPtr (memReadU64 m2 src.lamportsPtr - amt)) dst.lamportsPtr (memReadU64 m2 dst.lamportsPtr + amt))
        else (0, m2)) = (0, mem') at hOk
      by_cases hOv : dstAmt + amt < dstAmt
      · simp -zeta only [hOv, ↓reduceIte] at hOk; cases hOk
      · simp -zeta only [hOv, hNatT, ↓reduceIte] at hOk
        by_cases hLamBad : (decide (memReadU64 m2 src.lamportsPtr < amt) ||
            decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true
        · simp -zeta only [hLamBad, ↓reduceIte] at hOk; cases hOk
        simp -zeta only [hLamBad, Bool.false_eq_true, ↓reduceIte] at hOk
        injection hOk with _ hm'; subst hm'
        have h8 : (8 : UInt64).toNat = 8 := rfl; have h57 : (57 : UInt64).toNat = 57 := rfl; have h65 : (65 : UInt64).toNat = 65 := rfl
        have h72Eq : src.dataPtr + 72 = src.dataPtr + 64 + 8 := by rw [u64_add_assoc]; rfl
        have h121Eq : src.dataPtr + 121 = src.dataPtr + 64 + 57 := by rw [u64_add_assoc]; rfl
        have h72NW : (src.dataPtr + 72).toNat + 36 ≤ 2 ^ 64 := by rw [h72Eq, u64_add_toNat_noWrap (by omega), h8]; omega
        have h121NW : (src.dataPtr + 121).toNat + 8 ≤ 2 ^ 64 := by rw [h121Eq, u64_add_toNat_noWrap (by omega), h57]; omega
        have hm0_out : ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → m0 x = mem x := fun x hx => by
          dsimp only [m0]; split
          · have hx121 : ¬ inSpan (src.dataPtr + 121) 8 x := fun hin => hx <| by unfold inSpan at hin ⊢; rw [h121Eq, u64_add_toNat_noWrap (by omega), h57] at hin; omega
            have hx72 : ¬ inSpanNat (src.dataPtr + 72) 36 x := fun hin => hx <| by unfold inSpanNat at hin; unfold inSpan; rw [h72Eq, u64_add_toNat_noWrap (by omega), h8] at hin; omega
            split
            · rw [memZeroBytes_outside _ _ x 36 h72NW hx72, memWriteU64_outside mem _ x _ h121NW hx121]
            · exact memWriteU64_outside mem _ x _ h121NW hx121
          · rfl
        have hSubDisj : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8 := by
          unfold spansDisjoint at hDisjSD ⊢; exact hDisjSD.elim (fun h1 => Or.inl (by omega)) (fun h2 => Or.inr (by omega))
        have hDstEq : dstAmt = memReadU64 mem (dst.dataPtr + 64) := by
          dsimp only [dstAmt, m1]
          rw [memReadU64_writeU64_disjoint m0 (src.dataPtr + 64) (dst.dataPtr + 64) _ (by omega) hDstDNW hSubDisj]
          exact readU64_eq_of_memEqRange (s1 := { SvmState.empty with mem := m0 }) (s2 := { SvmState.empty with mem := mem }) hDstDNW
            (fun x hx => hm0_out x (not_inSpan_of_spansDisjoint hDisjSD hx))
        refine ⟨by rw [hDstEq] at hOv; exact (u64_add_ge_self_iff _ _).mp (UInt64.not_lt.mp hOv), ?_, ?_⟩
        · rw [memReadU64_writeU64_disjoint _ _ _ _ hDstLNW (by omega) hDisjDL_SD,
              memReadU64_writeU64_disjoint _ _ _ _ hSrcLNW (by omega) hDisjSL_SD,
              memReadU64_writeU64_disjoint _ _ _ _ hDstDNW (by omega) (spansDisjoint_symm hSubDisj), memReadU64_writeU64_same]
        · rw [memReadU64_writeU64_disjoint _ _ _ _ hDstLNW hDstDNW hDisjDL_DD,
              memReadU64_writeU64_disjoint _ _ _ _ hSrcLNW hDstDNW hDisjSL_DD, memReadU64_writeU64_same, hDstEq]
  exact ⟨hW0, hW2, hSrcOwn, hDstOwn, hSrcSz, hDstSz, hAmtLe, hNatSpec.1, hNatSpec.2.1, hNatSpec.2.2, hGenFrame⟩

private theorem spl_decodeInfo_eq_A {sPrep sInfo s0 : SvmState} {ptr : Ptr} {acc : AccountView}
    (hNW : ptr.toNat + 51 < 2 ^ 64) (hEq : ∀ x, inSpanNat ptr 51 x → sPrep.mem x = sInfo.mem x)
    (h0 : sInfo.readU64 ptr = AccountView.keyPtr acc) (h1 : sInfo.readU64 (ptr + 8) = acc + ABI.accLamportsOffset)
    (h2 : sInfo.readU64 (ptr + 16) = s0.readU64 (acc + ABI.accDataLenOffset))
    (h3 : sInfo.readU64 (ptr + 24) = AccountView.dataPtr acc) (h4 : sInfo.readU64 (ptr + 32) = AccountView.ownerPtr acc)
    (h5 : sInfo.mem (ptr + 48) = s0.mem (acc + ABI.accIsSignerOffset))
    (h6 : sInfo.mem (ptr + 49) = s0.mem (acc + ABI.accIsWritableOffset)) :
    ({ infoPtr := ptr, keyPtr := memReadU64 sPrep.mem ptr, lamportsPtr := memReadU64 sPrep.mem (ptr + 8),
       dataLen := memReadU64 sPrep.mem (ptr + 16), dataPtr := memReadU64 sPrep.mem (ptr + 24),
       ownerPtr := memReadU64 sPrep.mem (ptr + 32), isSigner := sPrep.mem (ptr + 48) != 0,
       isWritable := sPrep.mem (ptr + 49) != 0 } : CpiAccountInfo) =
    { infoPtr := ptr, keyPtr := AccountView.keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
      dataLen := s0.readU64 (acc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr acc,
      ownerPtr := AccountView.ownerPtr acc, isSigner := s0.mem (acc + ABI.accIsSignerOffset) != 0,
      isWritable := s0.mem (acc + ABI.accIsWritableOffset) != 0 } := by
  have hR64 : ∀ off : UInt64, off.toNat + 8 ≤ 51 → memReadU64 sPrep.mem (ptr + off) = sInfo.readU64 (ptr + off) := fun off ho => by
    have hO := u64_add_toNat_noWrap (a := ptr) (b := off) (by omega); rw [memReadU64_eq_readU64]
    exact readU64_eq_of_mem_agree (by omega) fun x hx => hEq x ⟨by unfold inSpanNat at hx; omega, by unfold inSpanNat at hx; omega⟩
  have hR8 : ∀ off : UInt64, off.toNat < 51 → sPrep.mem (ptr + off) = sInfo.mem (ptr + off) := fun off ho =>
    hEq _ ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega, by rw [u64_add_toNat_noWrap (by omega)]; omega⟩
  rw [show memReadU64 sPrep.mem ptr = sInfo.readU64 ptr from by simpa [u64_add_0] using hR64 0 (by decide),
      hR64 8 (by decide), hR64 16 (by decide), hR64 24 (by decide), hR64 32 (by decide),
      hR8 48 (by decide), hR8 49 (by decide), h0, h1, h2, h3, h4, h5, h6]

private theorem pda3_stores_bind_ok_A {k : SolanaM Unit} {sbuf keySeedPtr : Ptr} {tagU32 : UInt32} {bump : UInt8}
    {s0 s' : SvmState} (hNW : sbuf.toNat + 72 < 2 ^ 64)
    (h : (do storeU32 sbuf 0 tagU32
             storeU8  sbuf 4 bump
             storeU64 (sbuf + 8)  0 sbuf
             storeU64 (sbuf + 8)  8 4
             storeU64 (sbuf + 8)  16 keySeedPtr
             storeU64 (sbuf + 8)  24 32
             storeU64 (sbuf + 8)  32 (sbuf + 4)
             storeU64 (sbuf + 8)  40 1
             storeU64 (sbuf + 56) 0 (sbuf + 8)
             storeU64 (sbuf + 56) 8 3
             k) s0 = .ok () s') :
    ∃ sA : SvmState,
      sA.stackSp = s0.stackSp ∧ sA.cpiHandler = s0.cpiHandler ∧
      sA.callerProgramId = s0.callerProgramId ∧ sA.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat sbuf 72 x → sA.mem x = s0.mem x) ∧ k sA = .ok () s' := by
  rcases (bind_ok_iff ..).mp h with ⟨_, s1, h1, h⟩; rw [storeU32_ok_iff] at h1
  rcases (bind_ok_iff ..).mp h with ⟨_, s2, h2, h⟩; rw [storeU8_ok_iff] at h2
  rcases (bind_ok_iff ..).mp h with ⟨_, s3, h3, h⟩; rw [storeU64_ok_iff] at h3
  rcases (bind_ok_iff ..).mp h with ⟨_, s4, h4, h⟩; rw [storeU64_ok_iff] at h4
  rcases (bind_ok_iff ..).mp h with ⟨_, s5, h5, h⟩; rw [storeU64_ok_iff] at h5
  rcases (bind_ok_iff ..).mp h with ⟨_, s6, h6, h⟩; rw [storeU64_ok_iff] at h6
  rcases (bind_ok_iff ..).mp h with ⟨_, s7, h7, h⟩; rw [storeU64_ok_iff] at h7
  rcases (bind_ok_iff ..).mp h with ⟨_, s8, h8, h⟩; rw [storeU64_ok_iff] at h8
  rcases (bind_ok_iff ..).mp h with ⟨_, s9, h9, h⟩; rw [storeU64_ok_iff] at h9
  rcases (bind_ok_iff ..).mp h with ⟨_, s10, h10, hK⟩; rw [storeU64_ok_iff] at h10
  simp only [u64_add_0, u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl, show (8 : UInt64) + 16 = 24 from rfl,
    show (8 : UInt64) + 24 = 32 from rfl, show (8 : UInt64) + 32 = 40 from rfl,
    show (8 : UInt64) + 40 = 48 from rfl, show (56 : UInt64) + 8 = 64 from rfl] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hO : ∀ (st : SvmState) (off v x : UInt64), off.toNat + 8 ≤ 72 → ¬ inSpanNat sbuf 72 x → (st.writeU64 (sbuf + off) v).mem x = st.mem x :=
    fun st off v x hf hx => by
      have ho := u64_add_toNat_noWrap (a := sbuf) (b := off) (by omega)
      exact mem_writeU64_outside_span st _ x v (by omega) fun hin => hx ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩
  have h4p : (sbuf + 4).toNat = sbuf.toNat + 4 := u64_add_toNat_noWrap (by have : (4 : UInt64).toNat = 4 := rfl; omega)
  refine ⟨s10, by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl, fun x hx => ?_, hK⟩
  rw [h10, hO _ 64 _ x (by decide) hx, h9, hO _ 56 _ x (by decide) hx, h8, hO _ 48 _ x (by decide) hx,
      h7, hO _ 40 _ x (by decide) hx, h6, hO _ 32 _ x (by decide) hx, h5, hO _ 24 _ x (by decide) hx,
      h4, hO _ 16 _ x (by decide) hx, h3, hO _ 8 _ x (by decide) hx,
      h2, mem_writeU8_ne _ _ x _ (fun heq => hx ⟨by rw [heq, h4p]; omega, by rw [heq, h4p]; omega⟩),
      h1, mem_writeU32_outside _ _ x _ (by omega) (fun hin => hx ⟨hin.1, by have := hin.2; have : (4 : UInt64).toNat = 4 := rfl; omega⟩)]

private theorem tokenTransferCheckedSigned_ok_A
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hTok : accKey s tokProg = splTokenProgId)
    (hSrcNeDst : accKey s src ≠ accKey s dst)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + SPL_TOKEN_SIZE.toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + SPL_TOKEN_SIZE.toNat < 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 < 2 ^ 64)
    (hPdaOk : ACC_MEM_LO.toNat ≤ pda.toNat ∧ pda.toNat + 88 < 2 ^ 64)
    (hSrcDstDisj : src.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ dst.toNat ∨
                   dst.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ src.toNat)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    SvmMetaEq s s' ∧
    StackStep s s' 448 ∧
    accOwner s src = splTokenProgId ∧ accOwner s dst = splTokenProgId ∧
    s.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    s.mem (src + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (dst + ABI.accIsWritableOffset) ≠ 0 ∧
    amt.toNat ≤ (s.readU64 (AccountView.dataPtr src + 64)).toNat ∧
    (s.readU64 (AccountView.dataPtr dst + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    s'.readU64 (AccountView.dataPtr src + 64) = s.readU64 (AccountView.dataPtr src + 64) - amt ∧
    s'.readU64 (AccountView.dataPtr dst + 64) = s.readU64 (AccountView.dataPtr dst + 64) + amt ∧
    (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
      s'.mem x = s.mem x) := by
  have hDef : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump =
      (do let sbuf ← stackAlloc 104
          storeU64 sbuf 0 src; storeU64 sbuf 8 mint; storeU64 sbuf 16 dst; storeU64 sbuf 24 pda
          storeU32 (sbuf + 32) 0 tagU32; storeU8 (sbuf + 32) 4 bump
          storeU64 (sbuf + 40) 0 (sbuf + 32); storeU64 (sbuf + 40) 8 4; storeU64 (sbuf + 40) 16 keySeedPtr
          storeU64 (sbuf + 40) 24 32; storeU64 (sbuf + 40) 32 (sbuf + 32 + 4); storeU64 (sbuf + 40) 40 1
          storeU64 (sbuf + 88) 0 (sbuf + 40); storeU64 (sbuf + 88) 8 3
          let source ← loadU64 sbuf 0; let m ← loadU64 sbuf 8; let dest ← loadU64 sbuf 16; let auth ← loadU64 sbuf 24
          let buf ← stackAlloc 344; let metas := buf + 40; let infos := buf + 104; let data := buf + 328
          storeU8 data 0 12; storeU64 data 1 amt; storeU8 data 9 dec
          CPI.writeMeta metas source 1 0; CPI.writeMeta (metas + 16) m 0 0
          CPI.writeMeta (metas + 32) dest 1 0; CPI.writeMeta (metas + 48) auth 0 1
          CPI.writeAccountInfo infos source; CPI.writeAccountInfo (infos + 56) m
          CPI.writeAccountInfo (infos + 112) dest; CPI.writeAccountInfo (infos + 168) auth
          CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
          let signersLen : UInt64 := if (sbuf + 88) == 0 then 0 else 1
          let rc ← sysInvokeSignedC buf infos 4 (sbuf + 88) signersLen; SolanaM.require (rc == 0) rc) := rfl
  rw [hDef] at hOk
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, s1, hAl1, hOk⟩
  rw [stackAlloc_ok_iff, show ((104 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 104 by decide] at hAl1
  rcases hAl1 with ⟨hAEq, hs1⟩; subst hs1
  have hANat : a.toNat = s.stackSp.toNat - 104 := by rw [hAEq]; exact u64_sub_toNat_noWrap (by change 104 ≤ s.stackSp.toNat; omega)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sW0, hW0, hOk⟩; rw [storeU64_ok_iff] at hW0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sW1, hW1, hOk⟩; rw [storeU64_ok_iff] at hW1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sW2, hW2, hOk⟩; rw [storeU64_ok_iff] at hW2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sA0, hW3, hOk⟩; rw [storeU64_ok_iff] at hW3
  have hsA0 : sA0 = writePubkey { s with stackSp := a } a ⟨src, mint, dst, pda⟩ := by rw [hW3, hW2, hW1, hW0, u64_add_0]; rfl
  have ha32 : (a + 32).toNat = a.toNat + 32 := u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
  rw [show a + 40 = a + 32 + 8 by rw [u64_add_assoc]; rfl, show a + 88 = a + 32 + 56 by rw [u64_add_assoc]; rfl] at hOk
  obtain ⟨sA, hASp, hACpi, hACal, hASlot, hPdaOut, hOk⟩ := pda3_stores_bind_ok_A (by rw [ha32]; omega) hOk
  have hS4r := readPubkey_writePubkey_same { s with stackSp := a } a ⟨src, mint, dst, pda⟩ (by omega)
  unfold readPubkey at hS4r; injection hS4r with hS4_0 hS4_1 hS4_2 hS4_3
  have haO : ∀ c : UInt64, c.toNat ≤ 104 → (a + c).toNat = a.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have hEqA0 : ∀ p : UInt64, p.toNat + 8 ≤ a.toNat + 32 → sA.readU64 p = sA0.readU64 p := fun p hp =>
    readU64_eq_of_mem_agree (by omega) fun x hx => hPdaOut x (fun hin => by unfold inSpanNat at hx hin; rw [ha32] at hin; omega)
  have hAOut : ∀ x : UInt64, ¬ inSpanNat a 104 x → sA.mem x = s.mem x := fun x hx => by
    rw [hPdaOut x (fun hin => hx ⟨by unfold inSpanNat at hin; rw [ha32] at hin; omega, by unfold inSpanNat at hin; rw [ha32] at hin; omega⟩),
        hsA0, mem_writePubkey_outside_span _ a x _ (by omega) (fun hin => hx ⟨hin.1, by have := hin.2; have : (32 : UInt64).toNat = 32 := rfl; omega⟩)]
  have hASpEq : sA.stackSp = a := by rw [hASp, hsA0]; rfl
  have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk
  have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk
  rw [u64_add_0, hEqA0 a (by omega), hEqA0 _ (by rw [cpi_ptr_add_A 8 8 (by omega) rfl]; omega),
      hEqA0 _ (by rw [cpi_ptr_add_A 16 16 (by omega) rfl]; omega), hEqA0 _ (by rw [cpi_ptr_add_A 24 24 (by omega) rfl]; omega),
      hsA0, hS4_0, hS4_1, hS4_2, hS4_3] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨b, sB, hAl2, hOk⟩
  rw [stackAlloc_ok_iff, show ((344 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 344 by decide] at hAl2
  rcases hAl2 with ⟨hBEq, hsB⟩; subst hsB
  have hBNat : b.toNat = a.toNat - 344 := by rw [hBEq, hASpEq]; exact u64_sub_toNat_noWrap (by change 344 ≤ a.toNat; omega)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD0, hD0, hOk⟩; rw [storeU8_ok_iff] at hD0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD1, hD1, hOk⟩; rw [storeU64_ok_iff] at hD1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD2, hD2, hOk⟩; rw [storeU8_ok_iff] at hD2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM0, hM0, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM1, hM1, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM2, hM2, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM3, hM3, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI0, hI0, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI1, hI1, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI2, hI2, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI3, hI3, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sPrep, hIx, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨rc, sSys, hSys, hReq⟩
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRcB, hs'⟩; subst hs'; have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
    show (40 : UInt64) + 48 = 88 from rfl, show (104 : UInt64) + 56 = 160 from rfl,
    show (104 : UInt64) + 112 = 216 from rfl, show (104 : UInt64) + 168 = 272 from rfl] at hM1 hM2 hM3 hI1 hI2 hI3
  have hP : ∀ c : UInt64, c.toNat ≤ 344 → (b + c).toNat = b.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have h328 := cpi_ptr_add_A (b := b) 328 328 (by omega) rfl
  have h329 : (b + 328 + 1).toNat = b.toNat + 329 := by rw [cpi_ptr_add_A 1 1 (by omega) rfl, h328]
  have h337 : (b + 328 + 9).toNat = b.toNat + 337 := by rw [cpi_ptr_add_A 9 9 (by omega) rfl, h328]
  have hWData : ∀ x, ¬ inSpanNat (b + 328) 10 x → sD2.mem x = sA.mem x := fun x hx => by
    rw [hD2, hD1, hD0, u64_add_0,
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by rw [h, h337]; omega, by rw [h, h337]; omega⟩),
        mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩),
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by rw [h]; omega, by rw [h]; omega⟩)]
  have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [cpi_ptr_add_A 40 40 (by omega) rfl]; omega) hM0
  have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [cpi_ptr_add_A 56 56 (by omega) rfl]; omega) hM1
  have hS_M2 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [cpi_ptr_add_A 72 72 (by omega) rfl]; omega) hM2
  have hS_M3 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [cpi_ptr_add_A 88 88 (by omega) rfl]; omega) hM3
  have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (by rw [cpi_ptr_add_A 104 104 (by omega) rfl]; omega) hI0
  have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (by rw [cpi_ptr_add_A 160 160 (by omega) rfl]; omega) hI1
  have hS_I2 := writeAccountInfo_ok_spec _ _ _ _ (by rw [cpi_ptr_add_A 216 216 (by omega) rfl]; omega) hI2
  have hS_I3 := writeAccountInfo_ok_spec _ _ _ _ (by rw [cpi_ptr_add_A 272 272 (by omega) rfl]; omega) hI3
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have hSub : ∀ (c : UInt64) (len : Nat) (x : UInt64), c.toNat + len ≤ 344 → ¬ inSpanNat b 344 x → ¬ inSpanNat (b + c) len x :=
    fun c len x hcl hx hin => hx ⟨by have := hin.1; rw [hP c (by omega)] at this; omega, by have := hin.2; rw [hP c (by omega)] at this; omega⟩
  have hPrepOutB : ∀ x, ¬ inSpanNat b 344 x → sPrep.mem x = sA.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin; omega⟩),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hSub 272 51 x (by decide) hx), hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hSub 216 51 x (by decide) hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hSub 160 51 x (by decide) hx), hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hSub 104 51 x (by decide) hx),
        hS_M3.2.2.2.2.2.2.2 x (hSub 88 10 x (by decide) hx), hS_M2.2.2.2.2.2.2.2 x (hSub 72 10 x (by decide) hx),
        hS_M1.2.2.2.2.2.2.2 x (hSub 56 10 x (by decide) hx), hS_M0.2.2.2.2.2.2.2 x (hSub 40 10 x (by decide) hx),
        hWData x (hSub 328 10 x (by decide) hx)]
  have hAbv : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sPrep.mem x = s.mem x := fun x hx =>
    (hPrepOutB x (fun hin => by unfold inSpanNat at hin; omega)).trans (hAOut x (fun hin => by unfold inSpanNat at hin; omega))
  have hStepAbv : ∀ (st1 st2 : SvmState) (c : UInt64) (len : Nat), c.toNat + len ≤ 344 →
      (∀ x, ¬ inSpanNat (b + c) len x → st2.mem x = st1.mem x) →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → st1.mem x = s.mem x) →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → st2.mem x = s.mem x) := fun st1 st2 c len hcl h1 h2 x hx => by
    rw [h1 x fun hin => by unfold inSpanNat at hin; rw [hP c (by omega)] at hin; omega]; exact h2 x hx
  have hAbvD2 : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sD2.mem x = s.mem x := fun x hx =>
    (hWData x (fun hin => by unfold inSpanNat at hin; omega)).trans (hAOut x (fun hin => by unfold inSpanNat at hin; omega))
  have hAbvM3 := hStepAbv _ _ 88 10 (by decide) hS_M3.2.2.2.2.2.2.2 (hStepAbv _ _ 72 10 (by decide) hS_M2.2.2.2.2.2.2.2
    (hStepAbv _ _ 56 10 (by decide) hS_M1.2.2.2.2.2.2.2 (hStepAbv _ _ 40 10 (by decide) hS_M0.2.2.2.2.2.2.2 hAbvD2)))
  have hAbvI0 := hStepAbv _ _ 104 51 (by decide) hS_I0.2.2.2.2.2.2.2.2.2.2.2 hAbvM3
  have hAbvI1 := hStepAbv _ _ 160 51 (by decide) hS_I1.2.2.2.2.2.2.2.2.2.2.2 hAbvI0
  have hAbvI2 := hStepAbv _ _ 216 51 (by decide) hS_I2.2.2.2.2.2.2.2.2.2.2.2 hAbvI1
  have hAccHdr : ∀ (st : SvmState) (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → st.mem x = s.mem x) →
      st.readU64 (acc + ABI.accDataLenOffset) = s.readU64 (acc + ABI.accDataLenOffset) ∧
      st.mem (acc + ABI.accIsSignerOffset) = s.mem (acc + ABI.accIsSignerOffset) ∧
      st.mem (acc + ABI.accIsWritableOffset) = s.mem (acc + ABI.accIsWritableOffset) := fun st acc hLo hNW hE => by
    have h80 := cpi_ptr_add_A (b := acc) ABI.accDataLenOffset 80 (by omega) rfl
    have h1 := cpi_ptr_add_A (b := acc) ABI.accIsSignerOffset 1 (by omega) rfl
    have h2 := cpi_ptr_add_A (b := acc) ABI.accIsWritableOffset 2 (by omega) rfl
    exact ⟨readU64_eq_of_mem_agree (by omega) (fun x hx => hE x (by unfold inSpanNat at hx; omega)), hE _ (by omega), hE _ (by omega)⟩
  have hRSub : ∀ (c1 : UInt64) (l1 : Nat) (c2 : UInt64) (l2 : Nat), c1.toNat + l1 ≤ 344 → c2.toNat + l2 ≤ 344 →
      (c1.toNat + l1 ≤ c2.toNat ∨ c2.toNat + l2 ≤ c1.toNat) → ∀ x, inSpanNat (b + c1) l1 x → ¬ inSpanNat (b + c2) l2 x :=
    fun c1 l1 c2 l2 h1 h2 hd x hx hin => by unfold inSpanNat at hx hin; rw [hP c1 (by omega)] at hx; rw [hP c2 (by omega)] at hin; omega
  have hDataEq : ∀ x, inSpanNat (b + 328) 10 x → sPrep.mem x = sD2.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 272 51 (by decide) (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 216 51 (by decide) (by decide) (by decide) x hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 160 51 (by decide) (by decide) (by decide) x hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 104 51 (by decide) (by decide) (by decide) x hx),
        hS_M3.2.2.2.2.2.2.2 x (hRSub 328 10 88 10 (by decide) (by decide) (by decide) x hx),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 328 10 72 10 (by decide) (by decide) (by decide) x hx),
        hS_M1.2.2.2.2.2.2.2 x (hRSub 328 10 56 10 (by decide) (by decide) (by decide) x hx),
        hS_M0.2.2.2.2.2.2.2 x (hRSub 328 10 40 10 (by decide) (by decide) (by decide) x hx)]
  have hOp12 : sPrep.mem (b + 328) = 12 := by
    rw [hDataEq _ ⟨Nat.le_refl _, by omega⟩, hD2, hD1, hD0, u64_add_0,
        mem_writeU8_ne _ _ _ _ (fun h => by have := congrArg UInt64.toNat h; omega),
        mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by unfold inSpan at hin; omega), mem_writeU8_same]
  have hAmt : memReadU64 sPrep.mem (b + 328 + 1) = amt := by
    rw [memReadU64_eq_readU64, readU64_eq_of_mem_agree (s2 := sD1) (by omega) (fun x hx => by
      unfold inSpanNat at hx; rw [hDataEq x ⟨by omega, by omega⟩, hD2, mem_writeU8_ne _ _ x _ (fun h => by subst h; omega)]),
      hD1, SvmState.readU64_writeU64_same]
  have hSpS : SPL_TOKEN_SIZE.toNat = 165 := rfl
  have hRS0 := hAccHdr sM3 src hSrcOk.1 (by omega) hAbvM3
  have hRS2 := hAccHdr sI1 dst hDstOk.1 (by omega) hAbvI1
  have hRS3 := hAccHdr sI2 pda hPdaOk.1 hPdaOk.2 hAbvI2
  have hInfo0 := spl_decodeInfo_eq_A (sPrep := sPrep) (sInfo := sI0) (s0 := s) (ptr := b + 104) (acc := src) (by rw [cpi_ptr_add_A 104 104 (by omega) rfl]; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [cpi_ptr_add_A 104 104 (by omega) rfl] at hx; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 272 51 (by decide) (by decide) (by decide) x hx),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 216 51 (by decide) (by decide) (by decide) x hx),
      hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 160 51 (by decide) (by decide) (by decide) x hx)])
    hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.1.trans hRS0.1) hS_I0.2.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.2.1
    (hS_I0.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.1) (hS_I0.2.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.2)
  have hInfo2 := spl_decodeInfo_eq_A (sPrep := sPrep) (sInfo := sI2) (s0 := s) (ptr := b + 216) (acc := dst) (by rw [cpi_ptr_add_A 216 216 (by omega) rfl]; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [cpi_ptr_add_A 216 216 (by omega) rfl] at hx; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 216 51 272 51 (by decide) (by decide) (by decide) x hx)])
    hS_I2.2.2.2.2.1 hS_I2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.1.trans hRS2.1) hS_I2.2.2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.2.2.1
    (hS_I2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.1) (hS_I2.2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.2)
  have hInfo3 := spl_decodeInfo_eq_A (sPrep := sPrep) (sInfo := sI3) (s0 := s) (ptr := b + 272) (acc := pda) (by rw [cpi_ptr_add_A 272 272 (by omega) rfl]; omega)
    (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [cpi_ptr_add_A 272 272 (by omega) rfl] at hx; omega))
    hS_I3.2.2.2.2.1 hS_I3.2.2.2.2.2.1 (hS_I3.2.2.2.2.2.2.1.trans hRS3.1) hS_I3.2.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.2.1
    (hS_I3.2.2.2.2.2.2.2.2.2.1.trans hRS3.2.1) (hS_I3.2.2.2.2.2.2.2.2.2.2.1.trans hRS3.2.2)
  obtain ⟨_, _, _, propMem, hCall, hSpPost, hCpiPost, hCallerPost, hSlotPost, hMemPost⟩ :=
    sysInvokeSignedC_ok0_elim b (b + 104) 4 (a + 32 + 56) (if a + 32 + 56 == 0 then 0 else 1) sPrep s' hSys
  have hPrepSp : sPrep.stackSp = b := by rw [hS_Ix.1, hS_I3.1, hS_I2.1, hS_I1.1, hS_I0.1, hS_M3.1, hS_M2.1, hS_M1.1, hS_M0.1, hD2, hD1, hD0]; rfl
  have hPrepCpi : sPrep.cpiHandler = defaultCpiHandler := by
    rw [hS_Ix.2.1, hS_I3.2.1, hS_I2.2.1, hS_I1.2.1, hS_I0.2.1, hS_M3.2.1, hS_M2.2.1, hS_M1.2.1, hS_M0.2.1, hD2, hD1, hD0]
    exact hACpi.trans (by rw [hsA0]; exact hCpi)
  have hPrepCaller : sPrep.callerProgramId = s.callerProgramId := by
    rw [hS_Ix.2.2.1, hS_I3.2.2.1, hS_I2.2.2.1, hS_I1.2.2.1, hS_I0.2.2.1, hS_M3.2.2.1, hS_M2.2.2.1, hS_M1.2.2.1, hS_M0.2.2.1, hD2, hD1, hD0]
    exact hACal.trans (by rw [hsA0]; rfl)
  have hPrepSlot : sPrep.slot = s.slot := by
    have hWMs : ∀ {p : Ptr} {acc : AccountView} {w sg : UInt8} {st st' : SvmState}, CPI.writeMeta p acc w sg st = .ok () st' → st'.slot = st.slot := by
      intro p acc w sg st st' h; unfold CPI.writeMeta storeU64 storeU8 rawStoreU64 rawStoreU8 at h; simp only [Bind.bind, SolanaM.bind] at h; cases h; rfl
    have hWIs : ∀ {p : Ptr} {acc : AccountView} {st st' : SvmState}, CPI.writeAccountInfo p acc st = .ok () st' → st'.slot = st.slot := by
      intro p acc st st' h; unfold CPI.writeAccountInfo AccountView.dataLen storeU64 storeU8 rawStoreU64 rawStoreU8 rawLoadU64 rawLoadU8 at h; simp only [Bind.bind, SolanaM.bind] at h; cases h; rfl
    have hWIx : ∀ {ix pk mp nm dp dl : UInt64} {st st' : SvmState}, CPI.writeInstruction ix pk mp nm dp dl st = .ok () st' → st'.slot = st.slot := by
      intro ix pk mp nm dp dl st st' h; unfold CPI.writeInstruction storeU64 rawStoreU64 at h; simp only [Bind.bind, SolanaM.bind] at h; cases h; rfl
    rw [hWIx hIx, hWIs hI3, hWIs hI2, hWIs hI1, hWIs hI0, hWMs hM3, hWMs hM2, hWMs hM1, hWMs hM0, hD2, hD1, hD0]
    exact hASlot.trans (by rw [hsA0]; rfl)
  rw [hPrepCpi] at hCall
  let inv := decodeCpiInvocation sPrep.mem b (b + 104) 4 (a + 32 + 56) (if a + 32 + 56 == 0 then 0 else 1) sPrep.callerProgramId sPrep.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr tokProg := hS_Ix.2.2.2.2.1
  have hInvDP : inv.dataPtr = b + 328 := hS_Ix.2.2.2.2.2.2.2.1
  have hInvDL : inv.dataLen = 10 := hS_Ix.2.2.2.2.2.2.2.2.1
  let i0 : CpiAccountInfo :=
    { infoPtr := b + 104, keyPtr := AccountView.keyPtr src, lamportsPtr := src + ABI.accLamportsOffset,
      dataLen := s.readU64 (src + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr src, ownerPtr := AccountView.ownerPtr src,
      isSigner := s.mem (src + ABI.accIsSignerOffset) != 0, isWritable := s.mem (src + ABI.accIsWritableOffset) != 0 }
  let i1 : CpiAccountInfo :=
    { infoPtr := b + 160, keyPtr := memReadU64 sPrep.mem (b + 160), lamportsPtr := memReadU64 sPrep.mem (b + 160 + 8),
      dataLen := memReadU64 sPrep.mem (b + 160 + 16), dataPtr := memReadU64 sPrep.mem (b + 160 + 24),
      ownerPtr := memReadU64 sPrep.mem (b + 160 + 32), isSigner := sPrep.mem (b + 160 + 48) != 0, isWritable := sPrep.mem (b + 160 + 49) != 0 }
  let i2 : CpiAccountInfo :=
    { infoPtr := b + 216, keyPtr := AccountView.keyPtr dst, lamportsPtr := dst + ABI.accLamportsOffset,
      dataLen := s.readU64 (dst + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr dst, ownerPtr := AccountView.ownerPtr dst,
      isSigner := s.mem (dst + ABI.accIsSignerOffset) != 0, isWritable := s.mem (dst + ABI.accIsWritableOffset) != 0 }
  let i3 : CpiAccountInfo :=
    { infoPtr := b + 272, keyPtr := AccountView.keyPtr pda, lamportsPtr := pda + ABI.accLamportsOffset,
      dataLen := s.readU64 (pda + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr pda, ownerPtr := AccountView.ownerPtr pda,
      isSigner := s.mem (pda + ABI.accIsSignerOffset) != 0, isWritable := s.mem (pda + ABI.accIsWritableOffset) != 0 }
  have hInfos : inv.infos = [i0, i1, i2, i3] := by
    change decodeCpiInfos sPrep.mem (b + 104) 4 = _
    unfold decodeCpiInfos; rw [hInfo0, show b + 104 + 56 = b + 160 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [show b + 160 + 56 = b + 216 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo2, show b + 216 + 56 = b + 272 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo3]; rfl
  have hProgSpl : isSplTokenV1Inv sPrep.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey sPrep inv, hInvProg]
    have hK := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    exact (readPubkey_eq_of_mem_agree (by omega) (fun x hx => hAbv x (by unfold inSpanNat at hx; omega))).trans hTok
  have hSrcD := dataPtr_toNat_of_lt (a := src) (by omega); have hDstD := dataPtr_toNat_of_lt (a := dst) (by omega)
  have hSrcL := cpi_ptr_add_A (b := src) ABI.accLamportsOffset 72 (by omega) rfl
  have hDstL := cpi_ptr_add_A (b := dst) ABI.accLamportsOffset 72 (by omega) rfl
  have hS64 : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by rw [cpi_ptr_add_A 64 64 (by omega) rfl, hSrcD]
  have hD64 : (AccountView.dataPtr dst + 64).toNat = dst.toNat + 152 := by rw [cpi_ptr_add_A 64 64 (by omega) rfl, hDstD]
  have hNotSelf : memEq32 sPrep.mem i0.keyPtr i2.keyPtr = false := by
    cases hq : memEq32 sPrep.mem i0.keyPtr i2.keyPtr
    · rfl
    · exfalso; apply hSrcNeDst
      have hEq := (memEq32_iff_readPubkey sPrep _ _).mp hq
      dsimp only [i0, i2] at hEq
      have hKS := keyPtr_toNat_of_lt (a := src) (by omega); have hKD := keyPtr_toNat_of_lt (a := dst) (by omega)
      rw [readPubkey_eq_of_mem_agree (s2 := s) (by omega) (fun x hx => hAbv x (by unfold inSpanNat at hx; omega)),
          readPubkey_eq_of_mem_agree (s2 := s) (by omega) (fun x hx => hAbv x (by unfold inSpanNat at hx; omega))] at hEq
      exact hEq
  have hCpiOk := defaultCpiHandler_splTransferChecked_bal_A sPrep.mem propMem inv i0 i1 i2 i3 []
    hProgSpl (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp12) hInfos hNotSelf
    (by dsimp only [i0]; rw [hS64]; omega) (by dsimp only [i2]; rw [hD64]; omega)
    (by dsimp only [i0]; rw [hSrcL]; omega) (by dsimp only [i2]; rw [hDstL]; omega)
    (by dsimp only [i0, i2]; unfold spansDisjoint; rw [hS64, hD64]; have : (65 : UInt64).toNat = 65 := rfl; have : (8 : UInt64).toNat = 8 := rfl; exact hSrcDstDisj.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (by dsimp only [i0]; unfold spansDisjoint; rw [hSrcL, hS64]; have : (8 : UInt64).toNat = 8 := rfl; left; omega)
    (by dsimp only [i0, i2]; unfold spansDisjoint; rw [hSrcL, hD64]; have : (8 : UInt64).toNat = 8 := rfl; exact hSrcDstDisj.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (by dsimp only [i0, i2]; unfold spansDisjoint; rw [hDstL, hS64]; have : (8 : UInt64).toNat = 8 := rfl; exact hSrcDstDisj.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (by dsimp only [i2]; unfold spansDisjoint; rw [hDstL, hD64]; have : (8 : UInt64).toNat = 8 := rfl; left; omega) hCall
  rcases hCpiOk with ⟨hW0, hW2, hSrcOwnM, hDstOwnM, hSrcSzM, hDstSzM, hAmtLeM, hNoOvM, hPropSrc, hPropDst, hPropFrame⟩
  rw [hInvDP, hAmt] at hAmtLeM hNoOvM hPropSrc hPropDst
  have hPrepS64 : memReadU64 sPrep.mem (AccountView.dataPtr src + 64) = s.readU64 (AccountView.dataPtr src + 64) :=
    readU64_eq_of_mem_agree (by omega) fun x hx => hAbv x (by unfold inSpanNat at hx; omega)
  have hPrepD64 : memReadU64 sPrep.mem (AccountView.dataPtr dst + 64) = s.readU64 (AccountView.dataPtr dst + 64) :=
    readU64_eq_of_mem_agree (by omega) fun x hx => hAbv x (by unfold inSpanNat at hx; omega)
  have hOwn0 : ∀ (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 →
      memEq32 sPrep.mem (AccountView.ownerPtr acc) inv.progKeyPtr = true → accOwner s acc = splTokenProgId := fun acc hLo hNW hO => by
    have hEq := (memEq32_iff_readPubkey sPrep _ _).mp hO; rw [hInvProg] at hEq
    have hOP := ownerPtr_toNat_of_lt (a := acc) (by omega); have hKT := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    rw [readPubkey_eq_of_mem_agree (s2 := s) (by omega) (fun x hx => hAbv x (by unfold inSpanNat at hx; omega)),
        readPubkey_eq_of_mem_agree (s2 := s) (by omega) (fun x hx => hAbv x (by unfold inSpanNat at hx; omega))] at hEq
    exact hEq.trans hTok
  have hLift64 : ∀ (info : CpiAccountInfo) (p : AccountView) (idx : Nat), info ∈ inv.infos →
      cpiCalleeIsWritable sPrep.mem inv idx info = true → memEq32 sPrep.mem info.ownerPtr inv.progKeyPtr = true →
      info.dataLen = 165 → info.dataPtr = AccountView.dataPtr p → p.toNat + 88 + 165 < 2 ^ 64 →
      s'.readU64 (AccountView.dataPtr p + 64) = memReadU64 propMem (info.dataPtr + 64) := fun info p idx hMemI hWI hOwnI hDL hDP hP => by
    have hD := dataPtr_toNat_of_lt (a := p) (by omega)
    have h64 : (AccountView.dataPtr p + 64).toNat = p.toNat + 152 := by rw [cpi_ptr_add_A 64 64 (by omega) rfl, hD]
    rw [hDP, memReadU64_eq_readU64 (s := { SvmState.empty with mem := propMem })]
    refine readU64_eq_of_mem_agree (by rw [h64]; omega) fun x hx => ?_
    rw [hMemPost x]; have hIn : x - info.dataPtr < info.dataLen := by
      rw [hDP, hDL]; unfold inSpanNat at hx; have : (165 : UInt64).toNat = 165 := rfl
      exact UInt64.lt_iff_toNat_lt.mpr (by rw [u64_sub_toNat_noWrap (by omega)]; omega)
    rw [cpiAddrWritable_of_owned_data sPrep.mem propMem inv info x hMemI (cpiMetaAllowsWrite_of_calleeWritable _ _ idx info hWI) hOwnI (by rw [hDL]; decide) hIn]; rfl
  have hWrtOf : ∀ (acc : AccountView) (idx : Nat) (info : CpiAccountInfo), info.isWritable = (s.mem (acc + ABI.accIsWritableOffset) != 0) →
      cpiCalleeIsWritable sPrep.mem inv idx info = true → s.mem (acc + ABI.accIsWritableOffset) ≠ 0 := fun acc idx info hIW hW h0 => by
    unfold cpiCalleeIsWritable at hW; simp [hIW, h0] at hW
  refine ⟨⟨(hCpiPost.trans hPrepCpi).trans hCpi.symm, hCallerPost.trans hPrepCaller, hSlotPost.trans hPrepSlot⟩,
    by unfold StackStep; rw [hSpPost, hPrepSp, hBNat, hANat]; exact ⟨by omega, by omega⟩,
    hOwn0 src hSrcOk.1 (by omega) hSrcOwnM, hOwn0 dst hDstOk.1 (by omega) hDstOwnM, hSrcSzM, hDstSzM,
    hWrtOf src 0 i0 rfl hW0, hWrtOf dst 2 i2 rfl hW2,
    by rw [← hPrepS64]; exact hAmtLeM, by rw [← hPrepD64]; exact hNoOvM,
    by rw [hLift64 i0 src 0 (by rw [hInfos]; simp) hW0 hSrcOwnM hSrcSzM rfl (by omega)]; dsimp only [i0] at hPropSrc; rw [hPropSrc]; exact congrArg (· - amt) hPrepS64,
    by rw [hLift64 i2 dst 2 (by rw [hInfos]; simp) hW2 hDstOwnM hDstSzM rfl (by omega)]; dsimp only [i2] at hPropDst; rw [hPropDst]; exact congrArg (· + amt) hPrepD64,
    fun x hx h1 h2 h3 h4 => by rw [hMemPost x, hPropFrame x h1 h2 h3 h4, ite_self]; exact hAbv x hx⟩

private theorem op12_fee_lock_step
    (fData lp slotIdxU feeLock legLock : UInt64)
    (hfV : PflPtrValid fData) (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat)
    (hLpEq : lp = Program.legPtrAt fData slotIdxU)
    (s1 sPost : SvmState) (k2 : SolanaM Unit)
    (hF0 : (if feeLock > 0 then do
        storeU64 lp LegOff.lockedMm (legLock - feeLock)
        Program.subU64At fData PflOff.totalLockedMm feeLock
        k2
      else k2) s1 = .ok () sPost) :
    ∃ s2 : SvmState,
      memEqOutside s2.mem s1.mem (fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) ∧
      s2.stackSp = s1.stackSp ∧ SvmMetaEq s1 s2 ∧
      (s2.readU64 (fData + PflOff.totalLockedMm)).toNat + feeLock.toNat = (s1.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      k2 s2 = .ok () sPost := by
  subst hLpEq
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hfV.1, by have := hfV.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hfV hSlotLt
  have hNW_F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → (fData + o).toNat + 8 ≤ 2 ^ 64 :=
    fun o ho => (hfV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hNW_L : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat → (Program.legPtrAt fData slotIdxU + o).toNat + 8 ≤ 2 ^ 64 :=
    fun o ho => (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  rcases ite_sol_cases_iff hF0 with ⟨_, hSt⟩ | ⟨hFLZero, hSkip2⟩
  · rw [bind_ok_iff] at hSt; rcases hSt with ⟨_, sa, hStL, hSt⟩; rw [storeU64_ok_iff] at hStL; subst sa
    rw [bind_ok_iff] at hSt; rcases hSt with ⟨_, s2, hSub, hk2⟩
    have ⟨hMT, hSpT, hTotEq⟩ := subU64At_step hfV (by decide) hSub
    have hTotSa : (s1.writeU64 (Program.legPtrAt fData slotIdxU + LegOff.lockedMm) (legLock - feeLock)).readU64 (fData + PflOff.totalLockedMm) =
        s1.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        mem_writeU64_outside_span s1 _ x _ (hNW_L LegOff.lockedMm (by decide)) fun hxL =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)
    rw [hTotSa] at hTotEq
    have hSpT' : s2.stackSp = s1.stackSp := hSpT.trans (writeU64_stackSp _ _ _)
    have hMeta1Sa : SvmMetaEq s1 (s1.writeU64 (Program.legPtrAt fData slotIdxU + LegOff.lockedMm) (legLock - feeLock)) := ⟨rfl, rfl, rfl⟩
    have hMeta2 : SvmMetaEq s1 s2 := hMeta1Sa.trans (subU64At_meta hSub)
    exact ⟨s2, fun x hx => (hMT x (fun h => hx (Or.inr h))).trans
        (mem_writeU64_outside_span s1 _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inl h))),
      hSpT', hMeta2, hTotEq, hk2⟩
  · have hFL0 : feeLock.toNat = 0 := by have : ¬ 0 < feeLock.toNat := fun h => hFLZero (UInt64.lt_iff_toNat_lt.mpr h); omega
    exact ⟨s1, memEqOutside_refl _ _, rfl, SvmMetaEq.refl _, by omega, hSkip2⟩

private theorem op12_fee_blk_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h2 : 2 < metas.length) (h3 : 3 < metas.length)
    (h5 : 5 < metas.length) (h6 : 6 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat)
    (hOr2 : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat)
    (hNe35Key : (metas[3]'h3).key ≠ (metas[5]'h5).key)
    (hTokKey6 : accKey (serializeTx c metas signers ix df.percProgId)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId)
    (slotIdxU freeCap legLock liqFee : UInt64)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat)
    (sSet sPreFee sPost : SvmState)
    (hStPreFee : StackRoom sPreFee 3500)
    (hMetaPreFee : SvmMetaEq (serializeTx c metas signers ix df.percProgId) sPreFee)
    (hPreFeeAgreeAll : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPreFee.mem x = sSet.mem x)
    (hPreFeeAgreeNonSettle : ∀ (j : Nat) (hj : j < metas.length)
      (_ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 0 → j ≠ 1 → j ≠ 2 →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
          (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x →
        sPreFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hFreePre : freeCap = sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital))
    (hLockPre : legLock = sPreFee.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.lockedMm))
    (_hFeeLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (k : SolanaM Unit)
    (hF0 : ((do
      if liqFee > 0 then do
        let feeFree := if liqFee < freeCap then liqFee else freeCap
        let feeLock := liqFee - feeFree
        if feeFree > 0 then storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.capital (freeCap - feeFree)
        if feeLock > 0 then do
          storeU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU) LegOff.lockedMm (legLock - feeLock)
          Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.totalLockedMm feeLock
        Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.totalCapital liqFee
        Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.vaultBalance liqFee
        let dec ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.decimals
        let bump ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.vaultBump
        CPI.tokenTransferCheckedSigned
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
          liqFee dec TAG_DEX_VAULT
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) bump
      k) : SolanaM Unit) sPreFee = .ok () sPost) :
    let specs := txAccSpecs c metas signers
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
    let lp := Program.legPtrAt fData slotIdxU
    ∃ (sFee : SvmState),
      StackRoom sFee 3052 ∧
      (sFee.readU64 (fData + PflOff.capital)).toNat + (sFee.readU64 (fData + PflOff.totalLockedMm)).toNat + liqFee.toNat =
        (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (sFee.readU64 (dData + DexOff.totalCapital)).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.totalCapital)).toNat ∧
      (sFee.readU64 (dData + DexOff.vaultBalance)).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.vaultBalance)).toNat ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (dData + DexOff.totalCapital) 8 x →
        ¬ inSpan (dData + DexOff.vaultBalance) 8 x →
        ¬ inSpan (fData + PflOff.capital) 8 x →
        ¬ inSpan (fData + PflOff.totalLockedMm) 8 x →
        ¬ inSpan (lp + LegOff.lockedMm) 8 x →
        (0 < liqFee.toNat →
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) 65 x ∧
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64) 8 x ∧
          ¬ inSpan (accPtr ACC_MEM_LO specs 5 + ABI.accLamportsOffset) 8 x ∧
          ¬ inSpan (accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset) 8 x) →
        sFee.mem x = sPreFee.mem x) ∧
      (0 < liqFee.toNat →
        accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO specs 3) = splTokenProgId ∧
        accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO specs 5) = splTokenProgId ∧
        (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) = 165 ∧
        (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) = 165 ∧
        (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO specs 3 + ABI.accIsWritableOffset) ≠ 0 ∧
        (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO specs 5 + ABI.accIsWritableOffset) ≠ 0 ∧
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64) =
          (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64) + liqFee ∧
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) =
          (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) - liqFee ∧
        liqFee.toNat ≤ ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64)).toNat ∧
        ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64)).toNat + liqFee.toNat < 2 ^ 64) ∧
      k sFee = .ok () sPost := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hInfo3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hInfo5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hInfo6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hMax10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDexSz : DexOff.size.toNat = 136 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hHdrSz : PflOff.headerSize.toNat = 144 := rfl
  have hSpS : SPL_TOKEN_SIZE.toNat = 165 := rfl
  have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hInfo0.2.1; rw [hMax10k] at this; omega)
  have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hInfo2.2.1; rw [hMax10k] at this; omega)
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) :=
    ⟨by rw [hDP0]; have := hInfo0.1; omega,
     by rw [hDP0]; have := hInfo0.2.1; rw [hOr0, hMax10k] at this; omega⟩
  have hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) :=
    ⟨by rw [hDP2]; have := hInfo2.1; omega,
     by rw [hDP2]; have := hInfo2.2.1; rw [hOr2, hMax10k] at this; omega⟩
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hLpNat := legPtrAt_toNat hfV hSlotLt
  have hHdrV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.headerSize :=
    ⟨hfV.1, by have := hfV.2; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hfV hSlotLt
  have hDF := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h2 (by decide) hnd0 hnd2
    (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hNW_D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + o).toNat + 8 ≤ 2 ^ 64 :=
    fun o ho => (hdV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hNW_F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat →
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + o).toNat + 8 ≤ 2 ^ 64 :=
    fun o ho => (hfV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hNW_L : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat →
      (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + o).toNat + 8 ≤ 2 ^ 64 :=
    fun o ho => (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hEqSetF : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat →
      sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + o) =
        sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + o) := fun o ho =>
    readU64_eq_of_memEqRange (hNW_F o ho) fun x hx =>
      hPreFeeAgreeAll x (by have := hInfo2.1; have := hfV.inSpan_sub ho hx; unfold inSpan at this; rw [hDP2] at this; omega)
  have hEqSetD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
      sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + o) =
        sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + o) := fun o ho =>
    readU64_eq_of_memEqRange (hNW_D o ho) fun x hx =>
      hPreFeeAgreeAll x (by have := hInfo0.1; have := hdV.inSpan_sub ho hx; unfold inSpan at this; rw [hDP0] at this; omega)
  dsimp only at hF0
  rcases ite_sol_cases_iff hF0 with ⟨hFeePos, hFeeBlk⟩ | ⟨hFeeZero, hSkip⟩
  · have hFeePosN : 0 < liqFee.toNat := UInt64.lt_iff_toNat_lt.mp hFeePos
    let feeFree := if liqFee < freeCap then liqFee else freeCap
    let feeLock := liqFee - feeFree
    have hFFLe : feeFree.toNat ≤ freeCap.toNat ∧ feeFree.toNat ≤ liqFee.toNat := by
      dsimp only [feeFree]; split
      · next hlt => have := UInt64.lt_iff_toNat_lt.mp hlt; omega
      · next hnl => have := Nat.le_of_not_lt fun h => hnl (UInt64.lt_iff_toNat_lt.mpr h); omega
    have hFLNat : feeLock.toNat = liqFee.toNat - feeFree.toNat := u64_sub_toNat_noWrap hFFLe.2
    rcases if_unit2_jp_elim hFeeBlk with ⟨s1, h1C, hFeeBlk⟩
    have hS1 : memEqOutside s1.mem sPreFee.mem (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital) 8) ∧
        s1.stackSp = sPreFee.stackSp ∧ SvmMetaEq sPreFee s1 ∧
        (s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat + feeFree.toNat =
          (sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat := by
      rcases h1C with ⟨_, hSt⟩ | ⟨hFFZero, rfl⟩
      · rw [storeU64_ok_iff] at hSt; subst s1
        refine ⟨fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.capital (by decide)) hx, rfl, SvmMetaEq.refl _, ?_⟩
        rw [SvmState.readU64_writeU64_same, ← hFreePre, u64_sub_toNat_noWrap hFFLe.1]; omega
      · have hFF0 : feeFree.toNat = 0 := by have : ¬ 0 < feeFree.toNat := fun h => hFFZero (UInt64.lt_iff_toNat_lt.mpr h); omega
        exact ⟨memEqOutside_refl _ _, rfl, SvmMetaEq.refl _, by omega⟩
    rcases hS1 with ⟨h1Mem, h1Sp, h1Meta, h1Cap⟩
    have hTot1 : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm) =
        sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        h1Mem x (spanValid_field_disj hfV (by decide) (by decide) (by decide) hx)
    rcases op12_fee_lock_step (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
        (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU)
        slotIdxU feeLock legLock hfV hSlotLt rfl s1 sPost _ hFeeBlk with
      ⟨s2, h2Mem, h2Sp, h2Meta, h2Tot, hFeeBlk⟩
    rw [hTot1] at h2Tot
    rw [bind_ok_iff] at hFeeBlk; rcases hFeeBlk with ⟨_, s3, hSubC, hFeeBlk⟩
    have ⟨hMC, hSpC, hDC3⟩ := subU64At_step hdV (by decide) hSubC
    rw [bind_ok_iff] at hFeeBlk; rcases hFeeBlk with ⟨_, s4, hSubV, hFeeBlk⟩
    have ⟨hMV, hSpV, hDV4⟩ := subU64At_step hdV (by decide) hSubV
    have hFeeBlk := bind_loadU8_ok hFeeBlk; have hFeeBlk := bind_loadU8_ok hFeeBlk
    rw [bind_ok_iff] at hFeeBlk; rcases hFeeBlk with ⟨_, sFee, hXfer, hTail⟩
    have hS4Out : memEqOutside s4.mem sPreFee.mem (fun x =>
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) 8 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital) 8 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm) 8 x ∨
        inSpan (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.lockedMm) 8 x) := fun x hx => by
      rw [hMV x (fun h => hx (Or.inr (Or.inl h))), hMC x (fun h => hx (Or.inl h)),
          h2Mem x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr h)))); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          h1Mem x (fun h => hx (Or.inr (Or.inr (Or.inl h))))]
    have hInS4_sub : ∀ x,
        (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) 8 x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital) 8 x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm) 8 x ∨
         inSpan (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.lockedMm) 8 x) →
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size x := fun x hx => by
      rcases hx with h | h | h | h | h
      · exact Or.inl (hdV.inSpan_sub (by decide) h)
      · exact Or.inl (hdV.inSpan_sub (by decide) h)
      · exact Or.inr (hfV.inSpan_sub (by decide) h)
      · exact Or.inr (hfV.inSpan_sub (by decide) h)
      · exact Or.inr (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h))
    have hDisjSlotToDF : ∀ (j : Nat) (hj : j < metas.length) (hne0 : j ≠ 0) (hne2 : j ≠ 2)
        (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
        (sz : UInt64) (_ : sz.toNat ≤ 88 + ABI.maxPermittedDataIncrease.toNat),
        spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) sz ∧
        spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) sz := fun j hj hne0 hne2 hndj sz hsz => by
      have hD0 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 hj hne0.symm hnd0 hndj
      have hD2' := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 hj hne2.symm hnd2 hndj
      rw [hOr0] at hD0; rw [hOr2] at hD2'
      exact ⟨hD0.elim (fun h => Or.inl (by rw [hDP0]; omega)) (fun h => Or.inr (by rw [hDP0]; omega)),
             hD2'.elim (fun h => Or.inl (by rw [hDP2]; omega)) (fun h => Or.inr (by rw [hDP2]; omega))⟩
    have hD_S88 := hDisjSlotToDF 5 h5 (by decide) (by decide) hnd5 88 (by decide)
    have hD_L88 := hDisjSlotToDF 3 h3 (by decide) (by decide) hnd3 88 (by decide)
    have hD_S := hDisjSlotToDF 5 h5 (by decide) (by decide) hnd5 (88 + SPL_TOKEN_SIZE) (by decide)
    have hD_L := hDisjSlotToDF 3 h3 (by decide) (by decide) hnd3 (88 + SPL_TOKEN_SIZE) (by decide)
    have hD_T := hDisjSlotToDF 6 h6 (by decide) (by decide) hnd6 88 (by decide)
    have hS4AgreeSpan : ∀ (p w : UInt64),
        spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size p w →
        spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size p w →
        ∀ x, inSpan p w x → s4.mem x = sPreFee.mem x := fun p w hD hF x hx =>
      hS4Out x fun hin => (hInS4_sub x hin).elim (fun hd => not_inSpan_of_spansDisjoint hD hx hd) (fun hf => not_inSpan_of_spansDisjoint hF hx hf)
    have hS4HdrPre : ∀ (j : Nat) (hj : j < metas.length) (hne0 : j ≠ 0) (hne1 : j ≠ 1) (hne2 : j ≠ 2)
        (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
        (_ : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 ∧
             spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88),
        ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 x → s4.mem x = sPre.mem x := fun j hj hne0 hne1 hne2 hndj hDisj x hx =>
      (hS4AgreeSpan _ 88 hDisj.1 hDisj.2 x hx).trans
        (hPreFeeAgreeNonSettle j hj hndj hne0 hne1 hne2 x ⟨hx.1, by have := hx.2; have : (88 : UInt64).toNat = 88 := rfl; omega⟩)
    have hS4Tok : accKey s4 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId := by
      have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (by have := hInfo6.2.1; rw [hMax10k] at this; omega)
      have hAgree6 := hS4HdrPre 6 h6 (by decide) (by decide) (by decide) hnd6 hD_T
      unfold accKey
      rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK]; have := hInfo6.2.1; rw [hMax10k] at this; omega)
        (fun x hx => hAgree6 x (by unfold inSpanNat at hx; unfold inSpan; rw [hK] at hx; have : (88 : UInt64).toNat = 88 := rfl; omega))]
      exact hTokKey6
    have hS4Ne53 : accKey s4 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) ≠
        accKey s4 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) := by
      have hEqK : ∀ (j : Nat) (hj : j < metas.length) (hne0 : j ≠ 0) (hne1 : j ≠ 1) (hne2 : j ≠ 2)
          (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
          (hDisj : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 ∧
            spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88),
          accKey s4 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = (metas[j]'hj).key := fun j hj hne0 hne1 hne2 hndj hDisj => by
        have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
        have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; rw [hMax10k] at this; omega)
        have hAgree := hS4HdrPre j hj hne0 hne1 hne2 hndj hDisj
        unfold accKey
        rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK]; have := hIj.2.1; rw [hMax10k] at this; omega)
          (fun x hx => hAgree x (by unfold inSpanNat at hx; unfold inSpan; rw [hK] at hx; have : (88 : UInt64).toNat = 88 := rfl; omega))]
        exact hIj.2.2.2.1
      rw [hEqK 5 h5 (by decide) (by decide) (by decide) hnd5 hD_S88, hEqK 3 h3 (by decide) (by decide) (by decide) hnd3 hD_L88]
      exact Ne.symm hNe35Key
    have hDisj35 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h3 h5 (by decide) hnd3 hnd5
    have hSp4 : s4.stackSp = sPreFee.stackSp := hSpV.trans (hSpC.trans (h2Sp.trans h1Sp))
    have hMeta4 : SvmMetaEq sPreFee s4 := ((h1Meta.trans h2Meta).trans (subU64At_meta hSubC)).trans (subU64At_meta hSubV)
    have hCpiSpec := tokenTransferCheckedSigned_ok_A
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) liqFee
      (s4.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.decimals))
      TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (s4.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBump)) s4 sFee
      (by rw [hSp4]; have := hStPreFee.1; omega) (by rw [hSp4]; exact hStPreFee.2)
      ((hMeta4.1.trans hMetaPreFee.1).trans rfl) hS4Tok hS4Ne53
      ⟨hInfo5.1, by have := hInfo5.2.1; rw [hMax10k] at this; omega⟩ ⟨hInfo3.1, by have := hInfo3.2.1; rw [hMax10k] at this; omega⟩
      ⟨hInfo6.1, by have := hInfo6.2.1; rw [hMax10k] at this; omega⟩ ⟨hInfo5.1, by have := hInfo5.2.1; rw [hMax10k] at this; omega⟩
      (hDisj35.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))) hXfer
    rcases hCpiSpec with ⟨_, hStFee, hOwnV4, hOwnL4, hDLV4, hDLL4, hWrV4, hWrL4, hAmtLe4, hNoOv4, hVBal', hLBal', hCpiFr⟩
    have hSz35 : ∀ (j : Nat) (hj : j < metas.length) (hj35 : j = 3 ∨ j = 5)
        (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
        (hD88 : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 ∧
             spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88),
        (c.acctOrEmpty (metas[j]'hj).key).data.size = SPL_TOKEN_SIZE.toNat := fun j hj hj35 hndj hD88 => by
      have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
      have hNW := hIj.2.1; rw [hMax10k] at hNW
      have h80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by omega) rfl
      have hAgree := hS4HdrPre j hj (by rcases hj35 with rfl | rfl <;> decide) (by rcases hj35 with rfl | rfl <;> decide)
        (by rcases hj35 with rfl | rfl <;> decide) hndj hD88
      have hDL : s4.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165 := by
        rcases hj35 with rfl | rfl; exact hDLL4; exact hDLV4
      have hDLPre : s4.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
          UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size :=
        (readU64_eq_of_mem_agree (by rw [h80]; omega) fun x hx =>
          hAgree x (by unfold inSpanNat at hx; unfold inSpan; rw [h80] at hx; have : (88 : UInt64).toNat = 88 := rfl; omega)).trans hIj.2.2.2.2.2.2.1
      rw [hDL] at hDLPre
      have hBj := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
      have hSz64 : UInt64.size = 2 ^ 64 := rfl
      have := congrArg UInt64.toNat hDLPre
      rw [UInt64.toNat_ofNat_of_lt' (by rw [hSz64]; omega)] at this
      exact this.symm.trans (by decide : (165 : UInt64).toNat = SPL_TOKEN_SIZE.toNat)
    have hSz3 := hSz35 3 h3 (Or.inl rfl) hnd3 hD_L88
    have hSz5 := hSz35 5 h5 (Or.inr rfl) hnd5 hD_S88
    have h253 : (88 + SPL_TOKEN_SIZE).toNat = 253 := by decide
    have hS4Pre3 : ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (88 + SPL_TOKEN_SIZE) x → s4.mem x = sPre.mem x := fun x hx =>
      (hS4AgreeSpan _ _ hD_L.1 hD_L.2 x hx).trans (hPreFeeAgreeNonSettle 3 h3 hnd3 (by decide) (by decide) (by decide) x
        ⟨hx.1, by have := hx.2; omega⟩)
    have hS4Pre5 : ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (88 + SPL_TOKEN_SIZE) x → s4.mem x = sPre.mem x := fun x hx =>
      (hS4AgreeSpan _ _ hD_S.1 hD_S.2 x hx).trans (hPreFeeAgreeNonSettle 5 h5 hnd5 (by decide) (by decide) (by decide) x
        ⟨hx.1, by have := hx.2; omega⟩)
    have hAgreeSlot : ∀ (j : Nat) (hj : j < metas.length) (hj35 : j = 3 ∨ j = 5)
        (_ : ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + SPL_TOKEN_SIZE) x → s4.mem x = sPre.mem x),
        accOwner s4 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = accOwner sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ∧
        s4.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
          sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) ∧
        s4.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accIsWritableOffset) =
          sPre.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accIsWritableOffset) ∧
        s4.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) =
          sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) := by
      intro j hj hj35 hEqS
      have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj (by rcases hj35 with rfl | rfl; exact hnd3; exact hnd5)
      have hNW := hIj.2.1; rw [hMax10k] at hNW
      have h32n : (32 : UInt64).toNat = 32 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl; have h80n : ABI.accDataLenOffset.toNat = 80 := rfl
      have hOwnP := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      have h80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by omega) rfl
      have h2 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accIsWritableOffset 2 (by omega) rfl
      have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      have h64 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 64 64 (by omega) rfl
      have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by rcases hj35 with rfl | rfl; exact hSz3; exact hSz5
      refine ⟨readPubkey_eq_of_mem_agree (by omega) fun x hx => hEqS x ⟨by unfold inSpanNat at hx; omega, by unfold inSpanNat at hx; omega⟩,
        readU64_eq_of_mem_agree (by omega) fun x hx => hEqS x ⟨by unfold inSpanNat at hx; omega, by unfold inSpanNat at hx; omega⟩,
        hEqS _ ⟨by omega, by omega⟩,
        readU64_eq_of_mem_agree (by omega) fun x hx => hEqS x ⟨by unfold inSpanNat at hx; omega, by unfold inSpanNat at hx; omega⟩⟩
    have hAg3 := hAgreeSlot 3 h3 (Or.inl rfl) hS4Pre3
    have hAg5 := hAgreeSlot 5 h5 (Or.inr rfl) hS4Pre5
    have hSubTok : ∀ (j : Nat) (hj : j < metas.length) (hj35 : j = 3 ∨ j = 5) (x : UInt64),
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) 65 x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) 8 x ∨
        inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) 8 x →
        inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + SPL_TOKEN_SIZE) x := fun j hj hj35 x hx => by
      have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj (by rcases hj35 with rfl | rfl; exact hnd3; exact hnd5)
      have hNW := hIj.2.1; rw [hMax10k] at hNW
      have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      have h64 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 64 64 (by omega) rfl
      have h72 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accLamportsOffset 72 (by omega) rfl
      have h8n : (8 : UInt64).toNat = 8 := rfl; have h65n : (65 : UInt64).toNat = 65 := rfl
      rcases hx with h | h | h <;> unfold inSpan at h ⊢ <;> omega
    have hFeeFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) 8 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital) 8 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm) 8 x →
        ¬ inSpan (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.lockedMm) 8 x →
        (0 < liqFee.toNat →
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) 65 x ∧
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) 8 x ∧
          ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset) 8 x ∧
          ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset) 8 x) →
        sFee.mem x = sPreFee.mem x := fun x hx h1 h2 h3 h4 h5 h6 => by
      have ⟨hV1, hL1, hVL1, hLL1⟩ := h6 hFeePosN
      rw [hCpiFr x (by omega) hV1 hL1 hVL1 hLL1,
          hS4Out x (by rintro (h | h | h | h | h); exact h1 h; exact h2 h; exact h3 h; exact h4 h; exact h5 h)]
    have hFeeAgreeDF : ∀ x,
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size x →
        sFee.mem x = s4.mem x := fun x hx => by
      have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := by
        rcases hx with h | h
        · have := hdV.1; have := h.1; omega
        · have := hfV.1; have := h.1; omega
      apply hCpiFr x hxLo
      · intro hV; have := hSubTok 5 h5 (Or.inr rfl) x (Or.inl hV)
        rcases hx with hd | hf; exact not_inSpan_of_spansDisjoint hD_S.1 this hd; exact not_inSpan_of_spansDisjoint hD_S.2 this hf
      · intro hL; have := hSubTok 3 h3 (Or.inl rfl) x (Or.inr (Or.inl hL))
        rcases hx with hd | hf; exact not_inSpan_of_spansDisjoint hD_L.1 this hd; exact not_inSpan_of_spansDisjoint hD_L.2 this hf
      · intro hV; have := hSubTok 5 h5 (Or.inr rfl) x (Or.inr (Or.inr hV))
        rcases hx with hd | hf; exact not_inSpan_of_spansDisjoint hD_S.1 this hd; exact not_inSpan_of_spansDisjoint hD_S.2 this hf
      · intro hL; have := hSubTok 3 h3 (Or.inl rfl) x (Or.inr (Or.inr hL))
        rcases hx with hd | hf; exact not_inSpan_of_spansDisjoint hD_L.1 this hd; exact not_inSpan_of_spansDisjoint hD_L.2 this hf
    have hFeeF_cap : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat =
        (s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat :=
      congrArg UInt64.toNat <| readU64_eq_of_memEqRange (s1 := sFee) (s2 := s1) (hNW_F PflOff.capital (by decide)) fun x hx =>
        (hFeeAgreeDF x (Or.inr (hfV.inSpan_sub (by decide) hx))).trans <|
        (hMV x (spanValid_disj_other_acct hfV hdV (by decide) (by decide) (spansDisjoint_symm hDF) hx)).trans <|
        (hMC x (spanValid_disj_other_acct hfV hdV (by decide) (by decide) (spansDisjoint_symm hDF) hx)).trans <|
        h2Mem x (by rintro (h | h); exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx); exact spanValid_field_disj hfV (by decide) (by decide) (by decide) hx h)
    have hFeeF_tot : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat =
        (s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat :=
      congrArg UInt64.toNat <| readU64_eq_of_memEqRange (s1 := sFee) (s2 := s2) (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        (hFeeAgreeDF x (Or.inr (hfV.inSpan_sub (by decide) hx))).trans <|
        (hMV x (spanValid_disj_other_acct hfV hdV (by decide) (by decide) (spansDisjoint_symm hDF) hx)).trans <|
        hMC x (spanValid_disj_other_acct hfV hdV (by decide) (by decide) (spansDisjoint_symm hDF) hx)
    have hFeeD_cap : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital)).toNat =
        (s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital)).toNat :=
      congrArg UInt64.toNat <| readU64_eq_of_memEqRange (s1 := sFee) (s2 := s3) (hNW_D DexOff.totalCapital (by decide)) fun x hx =>
        (hFeeAgreeDF x (Or.inl (hdV.inSpan_sub (by decide) hx))).trans <|
        hMV x (spanValid_field_disj hdV (by decide) (by decide) (by decide) hx)
    have hS2D_cap : s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) =
        sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) :=
      readU64_eq_of_memEqRange (s1 := s2) (s2 := sPreFee) (hNW_D DexOff.totalCapital (by decide)) fun x hx =>
        (h2Mem x (by rintro (h | h); exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)) (hdV.inSpan_sub (by decide) hx); exact spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDF hx h)).trans <|
        h1Mem x (spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDF hx)
    have hFeeD_val : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance)).toNat =
        (s4.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance)).toNat :=
      congrArg UInt64.toNat <| readU64_eq_of_memEqRange (s1 := sFee) (s2 := s4) (hNW_D DexOff.vaultBalance (by decide)) fun x hx =>
        hFeeAgreeDF x (Or.inl (hdV.inSpan_sub (by decide) hx))
    have hS3D_val : s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) =
        sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) :=
      readU64_eq_of_memEqRange (s1 := s3) (s2 := sPreFee) (hNW_D DexOff.vaultBalance (by decide)) fun x hx =>
        (hMC x (spanValid_field_disj hdV (by decide) (by decide) (by decide) hx)).trans <|
        (h2Mem x (by rintro (h | h); exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)) (hdV.inSpan_sub (by decide) hx); exact spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDF hx h)).trans <|
        h1Mem x (spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDF hx)
    have hSt4 : StackRoom s4 3500 := ⟨by rw [hSp4]; exact hStPreFee.1, by rw [hSp4]; exact hStPreFee.2⟩
    refine ⟨sFee, hStFee.room_after (need := 3052) hSt4, ?_, ?_, ?_, hFeeFrame, fun _ => ?_, hTail⟩
    · rw [hFeeF_cap, hFeeF_tot, ← hEqSetF PflOff.capital (by decide), ← hEqSetF PflOff.totalLockedMm (by decide)]; omega
    · rw [hFeeD_cap, ← hEqSetD DexOff.totalCapital (by decide), ← hS2D_cap]; exact hDC3
    · rw [hFeeD_val, ← hEqSetD DexOff.vaultBalance (by decide), ← hS3D_val]; exact hDV4
    · rw [hAg3.1] at hOwnL4; rw [hAg5.1] at hOwnV4
      rw [hAg3.2.1] at hDLL4; rw [hAg5.2.1] at hDLV4
      rw [hAg3.2.2.1] at hWrL4; rw [hAg5.2.2.1] at hWrV4
      rw [hAg3.2.2.2] at hLBal' hNoOv4; rw [hAg5.2.2.2] at hVBal' hAmtLe4
      exact ⟨hOwnL4, hOwnV4, hDLL4, hDLV4, hWrL4, hWrV4, hLBal', hVBal', hAmtLe4, hNoOv4⟩
  · have hFee0 : liqFee.toNat = 0 := by have : ¬ 0 < liqFee.toNat := fun h => hFeeZero (UInt64.lt_iff_toNat_lt.mpr h); omega
    refine ⟨sPreFee, hStPreFee.mono (by omega), ?_, ?_, ?_, fun _ _ _ _ _ _ _ _ => rfl, fun h => absurd h (by omega), hSkip⟩
    · rw [hFee0, hEqSetF PflOff.capital (by decide), hEqSetF PflOff.totalLockedMm (by decide)]; omega
    · rw [hFee0, hEqSetD DexOff.totalCapital (by decide)]; omega
    · rw [hFee0, hEqSetD DexOff.vaultBalance (by decide)]; omega

private theorem op12_mode1_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length) (h6 : 6 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat)
    (hOr1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat)
    (hOr2 : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat)
    (slotIdxU curSlot rawB rawClose shortfall liqFee freshCtx mid : UInt64) (side : UInt8)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat)
    (sFee sPost : SvmState)
    (hSpFee : StackRoom sFee 3052)
    (hFeeRaw : sFee.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) = rawB)
    (hFeeAgreeGe6 : ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤ x.toNat →
      sFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hFeeKey0 : readPubkey sFee (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) =
      readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hFeeSpl : 0 < liqFee.toNat →
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) = 165 ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) = 165)
    (hTail : ((do
      SolanaM.require (shortfall == 0) PErr.insufficientMargin
      SolanaM.require (UInt64.ofNat (txAccSpecs c metas signers).length >= 9) Err.notEnoughAccountKeys
      let liqPfl ← AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
      let liqOwner ← AccountView.nextCursor liqPfl
      Program.requireNonDup liqPfl; Program.requireNonDup liqOwner
      Program.requireSigner liqOwner; Program.requireWritable liqPfl
      Program.requireKeyNe (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
      Program.checkOwnedMagic liqPfl (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) PflOff.size MAGIC_PORTFOLIO
      let lData := AccountView.dataPtr liqPfl
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (lData + PflOff.dex) PErr.dexMismatch
      Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
      let oiSide ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
      SolanaM.require (oiSide > 0) PErr.adlHaircutActive
      let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) mid
      let liqLp := Program.legPtrAt lData liqSlot
      let liqSide ← loadU8 liqLp LegOff.side
      SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot curSlot false
      Program.creditLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot side rawClose curSlot
      Program.requirePortfolioIm lData freshCtx curSlot
      Program.debitLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU rawClose curSlot
      Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU) : SolanaM Unit) sFee = .ok () sPost) :
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    let lp := Program.legPtrAt fData slotIdxU
    ∃ (sMid : SvmState),
      (sMid.readU64 (fData + PflOff.capital)).toNat + (sMid.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (sFee.readU64 (fData + PflOff.capital)).toNat + (sFee.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      sMid.readU64 (lp + LegOff.rawBasis) = rawB ∧
      (0 < liqFee.toNat →
        sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) =
          sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) ∧
        sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) =
          sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) ∧
        (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat ≤ x.toNat →
          x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)).toNat → sMid.mem x = sFee.mem x) ∧
        (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat ≤ x.toNat →
          x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)).toNat → sMid.mem x = sFee.mem x) ∧
        sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) =
          sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) ∧
        sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) =
          sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)) ∧
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat ≤ x.toNat → x.toNat < fData.toNat → sMid.mem x = sFee.mem x) ∧
      sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) =
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) ∧
      StackRoom sMid 50 ∧
      shortfall = 0 ∧
      (do Program.debitLegRaw mData fData slotIdxU rawClose curSlot; Program.freeLegIfEmpty fData slotIdxU) sMid = .ok () sPost := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hv := hB.valid_input df.percProgId
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hInfo6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hMax10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDexSz : DexOff.size.toNat = 136 := rfl
  have hMktSz : MktOff.size.toNat = 464 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hSpS : SPL_TOKEN_SIZE.toNat = 165 := rfl
  have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hInfo0.2.1; rw [hMax10k] at this; omega)
  have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hInfo1.2.1; rw [hMax10k] at this; omega)
  have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hInfo2.2.1; rw [hMax10k] at this; omega)
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h64Sz : UInt64.size = 2 ^ 64 := rfl
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) :=
    ⟨by rw [hDP0]; have := hInfo0.1; omega, by rw [hDP0]; have := hInfo0.2.1; rw [hOr0, hMax10k] at this; omega⟩
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) :=
    ⟨by rw [hDP1]; have := hInfo1.1; omega, by rw [hDP1]; have := hInfo1.2.1; rw [hOr1, hMax10k] at this; omega⟩
  have hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) :=
    ⟨by rw [hDP2]; have := hInfo2.1; omega, by rw [hDP2]; have := hInfo2.2.1; rw [hOr2, hMax10k] at this; omega⟩
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hNW_F := fun o ho => (hfV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hNW_L := fun o ho => (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hDM := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _)
  rcases bind_require_ok hTail with ⟨hSf0B, hTail⟩; have hSf0 : shortfall = 0 := beq_iff_eq.mp hSf0B
  rcases bind_require_ok hTail with ⟨hN9B, hTail⟩
  have hN9 : 9 ≤ metas.length := by
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN9B)
    rw [UInt64.toNat_ofNat_of_lt' (by rw [txAccSpecs_length]; have := hB.1; omega), txAccSpecs_length] at hGe; exact hGe
  have h7 : 7 < metas.length := by omega
  rcases bind_pureM_ok (PureM.nextCursor _) hTail with ⟨liqPfl, hNxt7, hTail⟩
  have hLiqPflEq : liqPfl = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 := by
    have hN6 := (nextCursor_ok_iff _ _ _ _).mp (hv.nextCursor_at (k := 6) (by rw [txAccSpecs_length]; exact h6))
    rw [nextCursor_ok_iff] at hNxt7; rcases hNxt7 with ⟨_, hCur7⟩
    have hM : sFee.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = sPre.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) :=
      hFeeAgreeGe6 _ (Nat.le_refl _)
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat + 80 :=
      ptr_add_nat ABI.accDataLenOffset 80 (by have := hInfo6.2.1; omega) rfl
    have hDL : sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + ABI.accDataLenOffset) =
        sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by rw [h80]; have := hInfo6.2.1; omega) fun x hx =>
        hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [h80] at hx; omega)
    dsimp only [sPre] at hM hDL; rw [hCur7, hM, hDL]; exact hN6.2.symm
  subst hLiqPflEq
  rcases bind_pureM_ok (PureM.nextCursor _) hTail with ⟨liqOwner, _, hTail⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hTail with ⟨_, hNd7, hTail⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hTail with ⟨_, _, hTail⟩
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hTail with ⟨_, _, hTail⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hTail with ⟨_, _, hTail⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hTail with ⟨_, _, hTail⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hTail with ⟨_, hChk7, hTail⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hTail with ⟨_, hDex7, hTail⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hTail with ⟨_, _, hTail⟩
  have hTail := bind_loadU64_ok hTail
  rcases bind_require_ok hTail with ⟨_, hTail⟩
  have hnd7 : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; exact h7)).isDup = false :=
    nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h7)
      (by have := ((prog_requireNonDup_ok_iff ..).mp hNd7).1; change sFee.mem _ = 0xFF at this; rw [hFeeAgreeGe6 _ (accPtr_le_mono_of_valid hv (by show 6 ≤ 7; omega) (by rw [txAccSpecs_length]; omega))] at this; exact this)
  have hP7Le := accPtr_le_mono_of_valid hv (by show 6 ≤ 7; omega) (by rw [txAccSpecs_length]; exact h7)
  have hInfo7 := serializeTx_slot_info c metas signers ix df.percProgId hB h7 hnd7
  have hDP7 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by have := hInfo7.2.1; rw [hMax10k] at this; omega)
  have hChk7Pre : Program.checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) PflOff.size MAGIC_PORTFOLIO sPre = .ok () sPre := by
    have hP7Sz : sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + ABI.accDataLenOffset) = PflOff.size := by
      rcases (prog_checkOwnedMagic_ok_iff ..).mp hChk7 with ⟨_, hL7, _, _⟩
      have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + ABI.accDataLenOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).toNat + 80 :=
        ptr_add_nat ABI.accDataLenOffset 80 (by have := hInfo7.2.1; omega) rfl
      rw [← hL7]; symm; exact readU64_eq_of_mem_agree (by rw [h80]; have := hInfo7.2.1; omega) fun x hx =>
        hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [h80] at hx; omega)
    rcases (prog_checkOwnedMagic_ok_iff ..).mp hChk7 with ⟨hO7, _, hM7, _⟩
    rw [prog_checkOwnedMagic_ok_iff]
    refine ⟨?_, hP7Sz, ?_, rfl⟩
    · have hK := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by have := hInfo7.2.1; omega)
      have hIxB := ixPtr_bounds (progId := df.percProgId) hB
      have hIxLt64 : ix.size < 2 ^ 64 := by have := hB.2.2; omega
      have hIxU : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' hIxLt64
      have hIxp : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat + 32 ≤ 2 ^ 64 := by
        rw [u64_add_toNat_noWrap (by rw [hIxU]; omega), hIxU]; omega
      have hIxP7 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat := by
        have hP6 := hv.accPtr_toNat (show 6 ≤ (txAccSpecs c metas signers).length by rw [txAccSpecs_length]; omega)
        have hAP := hv.accPtr_toNat (Nat.le_refl (txAccSpecs c metas signers).length)
        have hAP' : afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) =
            accPtr ACC_MEM_LO (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := rfl
        have hMono := accOffsetNat_mono (accs := txAccSpecs c metas signers) (i := 6) (j := (txAccSpecs c metas signers).length) (by rw [txAccSpecs_length]; omega) (Nat.le_refl _)
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hP6Le : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat := by
          rw [hAP', hAP]; omega
        have hNo1 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat + 8 < 2 ^ 64 := by
          have hTot : totalAccsBytes (txAccSpecs c metas signers) =
              accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := rfl
          rw [hAP', hAP, ← hTot]; have := hB.2.2; omega
        have hNo2 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + (UInt64.ofNat ix.size).toNat < 2 ^ 64 := by
          have hTot : totalAccsBytes (txAccSpecs c metas signers) =
              accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := rfl
          rw [u64_add_toNat_noWrap hNo1, hIxU, hAP', hAP, ← hTot]; have := hB.2.2; omega
        rw [u64_add_toNat_noWrap hNo2, u64_add_toNat_noWrap hNo1]
        omega
      have hAO : accOwner sFee (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) =
          accOwner sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) :=
        readPubkey_eq_of_mem_agree (by rw [hK]; have := hInfo7.2.1; omega) fun x hx =>
          hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [hK] at hx; omega)
      have hPI : readPubkey sFee (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) =
          readPubkey sPre (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) :=
        readPubkey_eq_of_mem_agree hIxp fun x hx => hFeeAgreeGe6 x (by unfold inSpanNat at hx; omega)
      rw [← hAO, ← hPI]; exact hO7
    · rw [← hM7]; symm
      exact readU32_eq_of_mem_agree (by rw [u64_add_0, hDP7]; have := hInfo7.2.1; omega) fun x hx =>
        hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [u64_add_0, hDP7] at hx; omega)
  have hDex7Pre : Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + PflOff.dex) PErr.dexMismatch sPre = .ok () sPre := by
    rw [prog_requireKeyEq_ok_iff]; refine ⟨?_, rfl⟩
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ sFee sFee).mp hDex7).1
    have hP24 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + PflOff.dex).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).toNat + 112 := by
      rw [u64_add_toNat_noWrap (by have := hInfo7.2.1; have : PflOff.dex.toNat = 24 := rfl; omega), hDP7]; rfl
    rw [← hFeeKey0, hEq]; symm
    exact readPubkey_eq_of_mem_agree (by rw [hP24]; have := hInfo7.2.1; omega) fun x hx =>
      (hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [hP24] at hx; omega)).symm
  obtain ⟨lAcct1, hl1, hlLive, _, (hlSpan : _), _, _, _⟩ := Spec.requirePflAcct_ok rfl hB h0 h7 hnd0 hnd7 hChk7Pre hDex7Pre
  have hlV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) := ⟨hlSpan.1, hlSpan.2⟩
  have hOr7 : c.acctOrEmpty (metas[7]'h7).key = lAcct1 := by unfold Chain.acctOrEmpty; rw [hl1]
  have hDisjDL := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h7 (by omega) hnd0 hnd7 (by rw [hOr0, hDexSz]; exact Nat.le_refl _) (by rw [hOr7, hlLive.2.1]; exact Nat.le_refl _)
  have hDisjML := slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h7 (by omega) hnd1 hnd7 (by rw [hOr1, hMktSz]; exact Nat.le_refl _) (by rw [hOr7, hlLive.2.1]; exact Nat.le_refl _)
  have hDisjFL := slot_dataPtr_disjoint (progId := df.percProgId) hB h2 h7 (by omega) hnd2 hnd7 (by rw [hOr2, hPflSz]; exact Nat.le_refl _) (by rw [hOr7, hlLive.2.1]; exact Nat.le_refl _)
  let lData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨liqSlot, sAl, hAl, hTail⟩
  have ⟨hLSlotLt, hSpAl, hMAl⟩ := findOrAllocLegSlot_spec lData (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
    mid liqSlot sFee sAl hlV hAl
  have hTail := bind_loadU8_ok hTail
  rcases bind_require_ok hTail with ⟨_, hTail⟩
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sSet2, hSet2, hTail⟩
  have hSpAlR : StackRoom sAl 400 := ⟨by rw [hSpAl]; have := hSpFee.1; omega, by rw [hSpAl]; exact hSpFee.2⟩
  have hSet2S := kernel_settleAndRefreshLeg_spec (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot curSlot _ false sAl sSet2
    hdV hmV hlV hLSlotLt hDM hDisjDL hDisjML (hSpAlR.mono (by omega)) hSet2
  have hSpSet2 : StackRoom sSet2 344 := hSet2S.2.1.room_after (need := 344) hSpAlR
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sCred, hCred, hTail⟩
  have hCredS := kernel_creditLegRaw_spec (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
    lData liqSlot side rawClose curSlot sSet2 sCred hmV hlV hLSlotLt hDisjML (hSpSet2.mono (by omega)) hCred
  have hSpCred : StackRoom sCred 304 := hCredS.2.1.room_after (need := 304) hSpSet2
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sMid, hIm, hTail⟩
  have hImS := kernel_requirePortfolioIm_spec lData freshCtx curSlot sCred sMid hlV (hSpCred.mono (by omega)) hIm
  have hSpMid : StackRoom sMid 50 := (hImS.2.1.room_after (need := 50) (hSpCred.mono (by omega)))
  have hNotL_in_F : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (88 + PflOff.size.toNat) x → sMid.mem x = sFee.mem x := by
    intro x hx
    have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := by have := hInfo2.1; unfold inSpanNat at hx; omega
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by omega
    have hD02 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h2 (by decide) hnd0 hnd2
    have hD12 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h2 (by decide) hnd1 hnd2
    have hD72 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 h7 (by decide) hnd2 hnd7
    have hNotSet2 : ¬ MemStackOr (SettleRefreshFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot false) x := fun h => h.elim hxSt fun hS => by
      rcases settleRefreshFootprint_sub hdV hmV hlV hLSlotLt hS with h | h | h
      · unfold inSpanNat at hx; unfold inSpan at h; rw [hOr0, hDexSz] at hD02; rw [hDP0] at h; omega
      · unfold inSpanNat at hx; unfold inSpan at h; rw [hOr1, hMktSz] at hD12; rw [hDP1] at h; omega
      · unfold inSpanNat at hx; unfold inSpan at h; rw [hOr2, hPflSz] at hD72; rw [hDP7] at h; omega
    have hNotCred : ¬ MemStackOr (LegRawFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot) x :=
      fun h => h.elim hxSt fun hL => by
        rcases hL with h | h | h | h | h | h
        · have := hmV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOr1, hMktSz] at hD12; rw [hDP1] at this; omega
        · have := hlV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOr2, hPflSz] at hD72; rw [hDP7] at this; omega
        · have := hlV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOr2, hPflSz] at hD72; rw [hDP7] at this; omega
        · have := hlV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOr2, hPflSz] at hD72; rw [hDP7] at this; omega
        · have := hlV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOr2, hPflSz] at hD72; rw [hDP7] at this; omega
        · have := legPtrAt_inSpan_pfl hlV hLSlotLt h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOr2, hPflSz] at hD72; rw [hDP7] at this; omega
    have hNotAl : ¬ inSpan (Program.legPtrAt lData liqSlot) PflOff.legStride x := fun h => by
      have := legPtrAt_inSpan_pfl hlV hLSlotLt h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOr2, hPflSz] at hD72; rw [hDP7] at this; omega
    rw [hImS.1 x hxSt, hCredS.1 x hNotCred, hSet2S.1 x hNotSet2, hMAl x hNotAl]
  have hNotTok35 : 0 < liqFee.toNat → ∀ (j : Nat) (hj : j < metas.length), j = 3 ∨ j = 5 →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + SPL_TOKEN_SIZE.toNat) x → sMid.mem x = sFee.mem x := fun _ j hj hj35 x hx => by
    have hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false := by
      rcases hj35 with rfl | rfl; exact hnd3; exact hnd5
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := by have := hIj.1; unfold inSpanNat at hx; omega
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by omega
    have hD0j := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 hj (by omega) hnd0 hndj
    have hD1j := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 hj (by omega) hnd1 hndj
    have hD7j := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj h7 (by omega) hndj hnd7
    have hOrJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = SPL_TOKEN_SIZE.toNat := by
      have := hFeeSpl (by assumption)
      have hDLJ : sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165 := by
        rcases hj35 with rfl | rfl; exact this.1; exact this.2
      have hBj := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
      have := congrArg UInt64.toNat (hIj.2.2.2.2.2.2.1.symm.trans hDLJ)
      rw [UInt64.toNat_ofNat_of_lt' (by rw [h64Sz]; omega)] at this; exact this
    have hNotSet2 : ¬ MemStackOr (SettleRefreshFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot false) x := fun h => h.elim hxSt fun hS => by
      rcases settleRefreshFootprint_sub hdV hmV hlV hLSlotLt hS with h | h | h
      · unfold inSpanNat at hx; unfold inSpan at h; rw [hOr0, hDexSz] at hD0j; rw [hDP0] at h; omega
      · unfold inSpanNat at hx; unfold inSpan at h; rw [hOr1, hMktSz] at hD1j; rw [hDP1] at h; omega
      · unfold inSpanNat at hx; unfold inSpan at h; rw [hOrJ] at hD7j; rw [hDP7] at h; omega
    have hNotCred : ¬ MemStackOr (LegRawFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot) x :=
      fun h => h.elim hxSt fun hL => by
        rcases hL with h | h | h | h | h | h
        · have := hmV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOr1, hMktSz] at hD1j; rw [hDP1] at this; omega
        · have := hlV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOrJ] at hD7j; rw [hDP7] at this; omega
        · have := hlV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOrJ] at hD7j; rw [hDP7] at this; omega
        · have := hlV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOrJ] at hD7j; rw [hDP7] at this; omega
        · have := hlV.inSpan_sub (by decide) h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOrJ] at hD7j; rw [hDP7] at this; omega
        · have := legPtrAt_inSpan_pfl hlV hLSlotLt h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOrJ] at hD7j; rw [hDP7] at this; omega
    have hNotAl : ¬ inSpan (Program.legPtrAt lData liqSlot) PflOff.legStride x := fun h => by
      have := legPtrAt_inSpan_pfl hlV hLSlotLt h; unfold inSpanNat at hx; unfold inSpan at this; rw [hOrJ] at hD7j; rw [hDP7] at this; omega
    rw [hImS.1 x hxSt, hCredS.1 x hNotCred, hSet2S.1 x hNotSet2, hMAl x hNotAl]
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hPflEq88 : ∀ (o : UInt64), o.toNat + 8 ≤ PflOff.size.toNat →
      sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + o) =
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + o) := fun o ho =>
    readU64_eq_of_mem_agree (hNW_F o ho) fun x hx => hNotL_in_F x (by
      have hSub := hfV.inSpan_sub ho ⟨hx.1, by rw [h8n]; exact hx.2⟩
      unfold inSpan at hSub; unfold inSpanNat; rw [hDP2] at hSub; omega)
  have h80_2 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) ABI.accDataLenOffset 80 (by have := hInfo2.2.1; rw [hOr2, hPflSz, hMax10k] at this; omega) rfl
  refine ⟨sMid, by rw [hPflEq88 PflOff.capital (by decide), hPflEq88 PflOff.totalLockedMm (by decide)],
    by rw [readU64_eq_of_mem_agree (hNW_L LegOff.rawBasis (by decide)) fun x hx => hNotL_in_F x (by
      have hSub := legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (off := LegOff.rawBasis) (w := 8) (by decide) ⟨hx.1, by rw [h8n]; exact hx.2⟩)
      unfold inSpan at hSub; unfold inSpanNat; rw [hDP2] at hSub; omega), hFeeRaw],
    fun hFeeP => ?_,
    fun x hLo hHi => hNotL_in_F x ⟨hLo, by omega⟩,
    readU64_eq_of_mem_agree (by rw [h80_2]; have := hInfo2.2.1; rw [hOr2, hPflSz, hMax10k] at this; omega) fun x hx =>
      hNotL_in_F x ⟨by unfold inSpanNat at hx; rw [h80_2] at hx; omega, by unfold inSpanNat at hx; rw [h80_2] at hx; omega⟩,
    hSpMid, hSf0, hTail⟩
  have hTokS : ∀ (j : Nat) (hj : j < metas.length) (hj35 : j = 3 ∨ j = 5),
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      sMid.readU64 (AccountView.dataPtr p + 64) = sFee.readU64 (AccountView.dataPtr p + 64) ∧
      (∀ x, p.toNat ≤ x.toNat → x.toNat < (AccountView.dataPtr p).toNat → sMid.mem x = sFee.mem x) ∧
      sMid.readU64 (p + ABI.accDataLenOffset) = sFee.readU64 (p + ABI.accDataLenOffset) := fun j hj hj35 => by
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj (by rcases hj35 with rfl | rfl; exact hnd3; exact hnd5)
    have hOrJ' : (c.acctOrEmpty (metas[j]'hj).key).data.size = SPL_TOKEN_SIZE.toNat := by
      have := hFeeSpl hFeeP
      have hDLJ : sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165 := by
        rcases hj35 with rfl | rfl; exact this.1; exact this.2
      have hBj := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
      have := congrArg UInt64.toNat (hIj.2.2.2.2.2.2.1.symm.trans hDLJ)
      rw [UInt64.toNat_ofNat_of_lt' (by rw [h64Sz]; omega)] at this; exact this
    have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; rw [hOrJ', hSpS, hMax10k] at this; omega)
    have h80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by have := hIj.2.1; rw [hOrJ', hSpS, hMax10k] at this; omega) rfl
    have h64 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 64 64 (by have := hIj.2.1; rw [hOrJ', hSpS, hMax10k] at this; omega) rfl
    refine ⟨readU64_eq_of_mem_agree (by rw [h64]; have := hIj.2.1; rw [hOrJ', hSpS, hMax10k] at this; omega) fun x hx =>
        hNotTok35 hFeeP j hj hj35 x ⟨by unfold inSpanNat at hx; rw [h64] at hx; omega, by unfold inSpanNat at hx; rw [h64] at hx; omega⟩,
      fun x hLo hHi => hNotTok35 hFeeP j hj hj35 x ⟨hLo, by omega⟩,
      readU64_eq_of_mem_agree (by rw [h80]; have := hIj.2.1; rw [hOrJ', hSpS, hMax10k] at this; omega) fun x hx =>
        hNotTok35 hFeeP j hj hj35 x ⟨by unfold inSpanNat at hx; rw [h80] at hx; omega, by unfold inSpanNat at hx; rw [h80] at hx; omega⟩⟩
  exact ⟨(hTokS 3 h3 (Or.inl rfl)).1, (hTokS 5 h5 (Or.inr rfl)).1,
    (hTokS 3 h3 (Or.inl rfl)).2.1, (hTokS 5 h5 (Or.inr rfl)).2.1,
    (hTokS 3 h3 (Or.inl rfl)).2.2, (hTokS 5 h5 (Or.inr rfl)).2.2⟩

private theorem op12_mode0_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat)
    (hOr1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat)
    (hOr2 : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat)
    (slotIdxU curSlot rawB rawClose liqFee : UInt64) (side : UInt8)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat)
    (sFee sPost : SvmState)
    (hSpFee : StackRoom sFee 3052)
    (hFeeRaw : sFee.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) = rawB)
    (hFeeSpl : 0 < liqFee.toNat →
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) = 165 ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) = 165)
    (hTail : ((do
      if (← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.status) == STATUS_WINDDOWN then
        if side == SIDE_LONG then
          Program.closeSingleLegSide (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong rawClose true
        else
          Program.closeSingleLegSide (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort rawClose true
      else do
        let oiL ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiLong
        let oiS ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiShort
        let rL ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.rawBasisLong
        let rS ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.rawBasisShort
        let minOi := if oiL < oiS then oiL else oiS
        let oiSide := if side == SIDE_LONG then oiL else oiS
        let rawSide := if side == SIDE_LONG then rL else rS
        let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
        let mut eff := if effProp < minOi then effProp else minOi
        let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
        let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
        if eff < minOi then
          let remOi := minOi - eff
          if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
            eff := minOi
        let oiL' := oiL - eff
        let oiS' := oiS - eff
        SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
        storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiLong oiL'
        storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiShort oiS'
        storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.rawBasisLong rL'
        storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.rawBasisShort rS'
        storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
        storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      Program.debitLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU rawClose curSlot
      Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU) : SolanaM Unit) sFee = .ok () sPost) :
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    let lp := Program.legPtrAt fData slotIdxU
    ∃ (sMid : SvmState),
      (sMid.readU64 (fData + PflOff.capital)).toNat + (sMid.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (sFee.readU64 (fData + PflOff.capital)).toNat + (sFee.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      sMid.readU64 (lp + LegOff.rawBasis) = rawB ∧
      sMid.readU64 (dData + DexOff.totalCapital) = sFee.readU64 (dData + DexOff.totalCapital) ∧
      sMid.readU64 (dData + DexOff.vaultBalance) = sFee.readU64 (dData + DexOff.vaultBalance) ∧
      sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) =
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) ∧
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat ≤ x.toNat → x.toNat < dData.toNat → sMid.mem x = sFee.mem x) ∧
      (0 < liqFee.toNat →
        sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) =
          sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) ∧
        sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) =
          sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) ∧
        (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat ≤ x.toNat →
          x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)).toNat → sMid.mem x = sFee.mem x) ∧
        (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat ≤ x.toNat →
          x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)).toNat → sMid.mem x = sFee.mem x) ∧
        sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) =
          sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) ∧
        sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) =
          sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)) ∧
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat ≤ x.toNat → x.toNat < fData.toNat → sMid.mem x = sFee.mem x) ∧
      sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) =
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) ∧
      StackRoom sMid 50 ∧
      (do Program.debitLegRaw mData fData slotIdxU rawClose curSlot; Program.freeLegIfEmpty fData slotIdxU) sMid = .ok () sPost := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
  let lp := Program.legPtrAt fData slotIdxU
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hMax10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDexSz : DexOff.size.toNat = 136 := rfl
  have hMktSz : MktOff.size.toNat = 464 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hInfo0.2.1; rw [hMax10k] at this; omega)
  have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hInfo1.2.1; rw [hMax10k] at this; omega)
  have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hInfo2.2.1; rw [hMax10k] at this; omega)
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hdV : DexPtrValid dData :=
    ⟨by dsimp only [dData]; rw [hDP0]; have := hInfo0.1; omega, by dsimp only [dData]; rw [hDP0]; have := hInfo0.2.1; rw [hOr0, hMax10k] at this; omega⟩
  have hmV : MktPtrValid mData :=
    ⟨by dsimp only [mData]; rw [hDP1]; have := hInfo1.1; omega, by dsimp only [mData]; rw [hDP1]; have := hInfo1.2.1; rw [hOr1, hMax10k] at this; omega⟩
  have hfV : PflPtrValid fData :=
    ⟨by dsimp only [fData]; rw [hDP2]; have := hInfo2.1; omega, by dsimp only [fData]; rw [hDP2]; have := hInfo2.2.1; rw [hOr2, hMax10k] at this; omega⟩
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hNW_L := fun o ho => (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hDM : spansDisjoint dData DexOff.size mData MktOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _)
  have hMF : spansDisjoint mData MktOff.size fData PflOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hM0W : ∃ sMid : SvmState,
      memEqOutside sMid.mem sFee.mem (MemStackOr (fun x => inSpan mData MktOff.size x)) ∧
      StackRoom sMid 50 ∧
      (do Program.debitLegRaw mData fData slotIdxU rawClose curSlot; Program.freeLegIfEmpty fData slotIdxU) sMid = .ok () sPost := by
    have hPropSpec : ∀ (oiS rS ret : UInt64) (st st' : SvmState), StackRoom st 8 →
        Program.proportionalOiForRawU64 rawClose oiS rS st = .ok ret st' →
        AccMemUnchanged st st' ∧ StackStep st st' 8 := fun oiS rS ret st st' hSpS hP => by
      unfold Program.proportionalOiForRawU64 at hP
      rcases ite_sol_cases hP with h0' | h1'
      · rw [pure_ok_iff] at h0'; rw [h0'.2]; exact ⟨AccMemUnchanged.refl _, StackStep.refl _ _⟩
      · rcases ite_sol_cases h1' with hE | hM
        · rw [pure_ok_iff] at hE; rw [hE.2]; exact ⟨AccMemUnchanged.refl _, StackStep.refl _ _⟩
        · rw [bind_ok_iff] at hM; rcases hM with ⟨cMul, sM1, hM, hP2⟩
          rw [pure_ok_iff] at hP2; rw [hP2.2]
          have hCs := Math.mulDiv64Ceil_ok_spec rawClose oiS rS cMul st sM1 (by have := hSpS.1; omega) hM
          exact ⟨fun x hx => hCs.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpS.2; omega))),
            StackStep.of_mulDiv (hSpS.mono (by omega)) hCs.2.2.1⟩
    have hTail := bind_loadU8_ok hTail
    rcases ite_sol_cases hTail with hWd | hAct
    · have hCsl : ∀ oiOff rawOff adlOff sMid,
          (oiOff.toNat + 8 ≤ MktOff.size.toNat ∧ rawOff.toNat + 8 ≤ MktOff.size.toNat ∧ adlOff.toNat + 8 ≤ MktOff.size.toNat) →
          Program.closeSingleLegSide mData oiOff rawOff adlOff rawClose true sFee = .ok () sMid →
          memEqOutside sMid.mem sFee.mem (MemStackOr (fun x => inSpan mData MktOff.size x)) ∧ StackRoom sMid 50 := by
        intro oiOff rawOff adlOff sMid ⟨hOi, hRw, hAd⟩ hC
        unfold Program.closeSingleLegSide at hC
        have hC := bind_loadU64_ok hC; have hC := bind_loadU64_ok hC
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hC
        rcases bind_pureM_ok (PureM.checkedSub64 _ _) hC with ⟨r', _, hC⟩
        have ⟨oiRed, s1, hAcc1, hSt1, hC⟩ : ∃ oiRed s1, AccMemUnchanged sFee s1 ∧ StackStep sFee s1 8 ∧
            (do
              let oi' ← checkedSub64 (sFee.readU64 (mData + oiOff)) oiRed
              storeU64 mData oiOff oi'
              storeU64 mData rawOff r'
              storeU64 mData adlOff (← Program.deriveAdlU64 oi' r')) s1 = .ok () sMid := by
          rcases ite_sol_cases hC with ha | hb
          · rw [bind_ok_iff] at ha; rcases ha with ⟨oiRed, s1, hP, ha⟩
            rw [pure_ok_iff] at hP; rw [hP.2] at ha
            exact ⟨oiRed, sFee, AccMemUnchanged.refl _, StackStep.refl _ _, ha⟩
          · rcases ite_sol_cases hb with ha | hb
            · rw [bind_ok_iff] at ha; rcases ha with ⟨oiRed, s1, hP, ha⟩
              rw [pure_ok_iff] at hP; rw [hP.2] at ha
              exact ⟨oiRed, sFee, AccMemUnchanged.refl _, StackStep.refl _ _, ha⟩
            · rw [bind_ok_iff] at hb; rcases hb with ⟨oiRed, s1, hM, hb⟩
              have hMs := Math.mulDiv64_ok_spec rawClose _ _ oiRed sFee s1 (by have := hSpFee.1; omega) hM
              exact ⟨oiRed, s1, fun x hx => hMs.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpFee.2; omega))),
                StackStep.of_mulDiv (hSpFee.mono (by omega)) hMs.2.2.1, hb⟩
        have hSp1 : StackRoom s1 64 := hSt1.room_after (need := 64) (hSpFee.mono (by omega))
        rcases bind_pureM_ok (PureM.checkedSub64 _ _) hC with ⟨oi', _, hC⟩
        stepStore64 hC; stepStore64 hC
        rw [bind_ok_iff] at hC; rcases hC with ⟨adl', s4, hDer, hC⟩
        have ⟨_, hAcc4, hSt4⟩ := deriveAdlU64_spec oi' r' adl'
          ((s1.writeU64 (mData + oiOff) oi').writeU64 (mData + rawOff) r') s4 (hSp1.mono (by omega)) hDer
        rw [storeU64_ok_iff] at hC
        have hM168 : memEqOutside s4.mem s1.mem (MemStackOr (fun x => inSpan mData MktOff.size x)) := by
          intro x hx
          have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
          have hxM : ¬ inSpan mData MktOff.size x := fun h => hx (Or.inr h)
          rw [hAcc4 x (by omega),
              mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := rawOff) (w := 8) hRw (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub hRw h)),
              mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := oiOff) (w := 8) hOi (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub hOi h))]
        have hOut : memEqOutside sMid.mem sFee.mem (MemStackOr (fun x => inSpan mData MktOff.size x)) := by
          intro x hx
          have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
          have hxM : ¬ inSpan mData MktOff.size x := fun h => hx (Or.inr h)
          rw [hC, mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := adlOff) (w := 8) hAd (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub hAd h)),
              hM168 x hx, hAcc1 x (by omega)]
        have hSpMid : StackRoom sMid 50 := by
          have hSt4' : StackStep s1 s4 8 := hSt4
          have hS4 : StackStep sFee s4 (8 + 8) := hSt1.trans hSt4'
          have hSp4 := hS4.room_after (need := 50) (hSpFee.mono (by omega))
          unfold StackRoom at hSp4 ⊢; rw [hC]; exact hSp4
        exact ⟨hOut, hSpMid⟩
      by_cases hSL : (side == SIDE_LONG) = true
      · simp only [hSL, ↓reduceIte] at hWd
        rw [bind_ok_iff] at hWd; rcases hWd with ⟨_, sMid, hCs, hRest⟩
        rcases hCsl MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong sMid ⟨by decide, by decide, by decide⟩ hCs with ⟨hOut, hSpMid⟩
        exact ⟨sMid, hOut, hSpMid, hRest⟩
      · simp only [hSL, Bool.false_eq_true, ↓reduceIte] at hWd
        rw [bind_ok_iff] at hWd; rcases hWd with ⟨_, sMid, hCs, hRest⟩
        rcases hCsl MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort sMid ⟨by decide, by decide, by decide⟩ hCs with ⟨hOut, hSpMid⟩
        exact ⟨sMid, hOut, hSpMid, hRest⟩
    · have hAct := bind_loadU64_ok hAct; have hAct := bind_loadU64_ok hAct
      have hAct := bind_loadU64_ok hAct; have hAct := bind_loadU64_ok hAct
      rw [bind_ok_iff] at hAct; rcases hAct with ⟨effProp, s1, hProp, hAct⟩
      have ⟨hAcc1, hSt1⟩ := hPropSpec _ _ effProp sFee s1 (hSpFee.mono (by omega)) hProp
      have hSp1 : StackRoom s1 216 := hSt1.room_after (need := 216) (hSpFee.mono (by omega))
      rcases bind_pureM_ok (PureM.checkedSub64 _ _) hAct with ⟨rL', _, hAct⟩
      rcases bind_pureM_ok (PureM.checkedSub64 _ _) hAct with ⟨rS', _, hAct⟩
      have hSnap : ∃ (effFinal : UInt64) (s2 : SvmState),
          AccMemUnchanged s1 s2 ∧ StackStep s1 s2 16 ∧
          (do
            let oiL' := sFee.readU64 (mData + MktOff.oiLong) - effFinal
            let oiS' := sFee.readU64 (mData + MktOff.oiShort) - effFinal
            SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
            storeU64 mData MktOff.oiLong oiL'
            storeU64 mData MktOff.oiShort oiS'
            storeU64 mData MktOff.rawBasisLong rL'
            storeU64 mData MktOff.rawBasisShort rS'
            storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
            storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
            Program.debitLegRaw mData fData slotIdxU rawClose curSlot
            Program.freeLegIfEmpty fData slotIdxU) s2 = .ok () sPost := by
        rcases ite_sol_cases hAct with ha | hb
        · rw [bind_ok_iff] at ha; rcases ha with ⟨aL, sa, hAL, ha⟩
          have ⟨_, hAccA, hStA⟩ := deriveAdlU64_spec _ rL' aL s1 sa (hSp1.mono (by omega)) hAL
          have hSpA : StackRoom sa 192 := hStA.room_after (need := 192) (hSp1.mono (by omega))
          rw [bind_ok_iff] at ha; rcases ha with ⟨aS, sb, hAS, ha⟩
          have ⟨_, hAccB, hStB⟩ := deriveAdlU64_spec _ rS' aS sa sb (hSpA.mono (by omega)) hAS
          rcases ite_sol_cases ha with hc | hd
          · exact ⟨_, sb, hAccA.trans hAccB, hStA.trans hStB, hc⟩
          · exact ⟨_, sb, hAccA.trans hAccB, hStA.trans hStB, hd⟩
        · exact ⟨_, s1, AccMemUnchanged.refl _, StackStep.refl _ _, hb⟩
      rcases hSnap with ⟨effFinal, s2, hAcc2, hSt2, hAct⟩
      have hSp2 : StackRoom s2 150 := hSt2.room_after (need := 150) (hSp1.mono (by omega))
      rcases bind_require_ok hAct with ⟨_, hAct⟩
      stepStore64 hAct; stepStore64 hAct; stepStore64 hAct; stepStore64 hAct
      rw [bind_ok_iff] at hAct; rcases hAct with ⟨aL', s7, hDL, hAct⟩
      have ⟨_, hAcc7, hSt7⟩ := deriveAdlU64_spec _ rL' aL'
        ((((s2.writeU64 (mData + MktOff.oiLong) (sFee.readU64 (mData + MktOff.oiLong) - effFinal)).writeU64
              (mData + MktOff.oiShort) (sFee.readU64 (mData + MktOff.oiShort) - effFinal)).writeU64
          (mData + MktOff.rawBasisLong) rL').writeU64 (mData + MktOff.rawBasisShort) rS')
        s7 (hSp2.mono (by omega)) hDL
      have hSp7 : StackRoom s7 142 := (hSt7 : StackStep s2 s7 8).room_after (need := 142) hSp2
      stepStore64 hAct
      rw [bind_ok_iff] at hAct; rcases hAct with ⟨aS', s9, hDS, hAct⟩
      have ⟨_, hAcc9, hSt9⟩ := deriveAdlU64_spec _ rS' aS' (s7.writeU64 (mData + MktOff.adlLong) aL') s9
        (hSp7.mono (by omega)) hDS
      rw [bind_ok_iff] at hAct; rcases hAct with ⟨_, sMid, hStA, hRest⟩
      rw [storeU64_ok_iff] at hStA
      have hOut : memEqOutside sMid.mem sFee.mem (MemStackOr (fun x => inSpan mData MktOff.size x)) := by
        intro x hx
        have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
        have hxM : ¬ inSpan mData MktOff.size x := fun h => hx (Or.inr h)
        have hAcc9' := hAcc9 x (by omega)
        have hAcc7' := hAcc7 x (by omega)
        rw [hStA,
            mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.adlShort) (w := 8) (by decide) (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub (by decide) h)),
            hAcc9',
            mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.adlLong) (w := 8) (by decide) (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub (by decide) h)),
            hAcc7',
            mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.rawBasisShort) (w := 8) (by decide) (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub (by decide) h)),
            mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.rawBasisLong) (w := 8) (by decide) (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub (by decide) h)),
            mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.oiShort) (w := 8) (by decide) (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub (by decide) h)),
            mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.oiLong) (w := 8) (by decide) (by decide)).2.1 (fun h => hxM (hmV.inSpan_sub (by decide) h)),
            hAcc2 x (by omega), hAcc1 x (by omega)]
      have hSpMid : StackRoom sMid 50 := by
        have hSp10 := (hSt9 : StackStep s7 s9 8).room_after (need := 50) (hSp7.mono (by omega))
        unfold StackRoom at hSp10 ⊢; rw [hStA]; exact hSp10
      exact ⟨sMid, hOut, hSpMid, hRest⟩
  rcases hM0W with ⟨sMid, hOutM, hSpMid, hRest⟩
  have hDisjSlotHdr : ∀ (j : Nat) (hj : j < metas.length) (hne : j ≠ 1)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      ∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat →
        ¬ inSpan mData MktOff.size x := fun j hj hne hndj x hLo hHi hm' => by
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hDj1 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj h1 hne hndj hnd1
    have hDPj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
    unfold inSpan at hm'; dsimp only [mData] at hm'; rw [hOr1, hMktSz] at hDj1; rw [hDP1] at hm'; rw [hDPj] at hHi; omega
  have hAgreeSlotHdr : ∀ (j : Nat) (hj : j < metas.length) (hne : j ≠ 1)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat → sMid.mem x = sFee.mem x) ∧
      sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) := by
    intro j hj hne hndj
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hxSt : ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat → ¬ (x.toNat < STACK_MEM_HI.toNat) := fun x hx => by
      have := hIj.1; omega
    have h80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by have := hIj.2.1; omega) rfl
    have hDPj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
    refine ⟨fun x hLo hHi => hOutM x fun h => h.elim (hxSt x hLo) (hDisjSlotHdr j hj hne hndj x hLo hHi),
      readU64_eq_of_mem_agree (by rw [h80]; have := hIj.2.1; omega) fun x hx =>
        hOutM x (fun h => h.elim (hxSt x (by unfold inSpanNat at hx; rw [h80] at hx; omega))
          (hDisjSlotHdr j hj hne hndj x (by unfold inSpanNat at hx; rw [h80] at hx; omega) (by unfold inSpanNat at hx; rw [h80] at hx; rw [hDPj]; omega)))⟩
  have hEqF0 := hAgreeSlotHdr 2 h2 (by decide) hnd2
  have hEqD0 := hAgreeSlotHdr 0 h0 (by decide) hnd0
  have hEq30 := hAgreeSlotHdr 3 h3 (by decide) hnd3
  have hEq50 := hAgreeSlotHdr 5 h5 (by decide) hnd5
  have hPflEq88 : ∀ (o : UInt64), o.toNat + 8 ≤ PflOff.size.toNat → sMid.readU64 (fData + o) = sFee.readU64 (fData + o) := fun o ho =>
    memEqOutside_readU64_disj_span hfV ho hOutM (fun _ hx => hx) hMF
  have hDexEq136 : ∀ (o : UInt64), o.toNat + 8 ≤ DexOff.size.toNat → sMid.readU64 (dData + o) = sFee.readU64 (dData + o) := fun o ho =>
    memEqOutside_readU64_disj_span hdV ho hOutM (fun _ hx => hx) (spansDisjoint_symm hDM)
  have hTok64 : ∀ (j : Nat) (hj : j < metas.length) (hj35 : j = 3 ∨ j = 5), 0 < liqFee.toNat →
      sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) =
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) := fun j hj hj35 hFeeP => by
    have hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false := by
      rcases hj35 with rfl | rfl; exact hnd3; exact hnd5
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hD1j := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 hj (by omega) hnd1 hndj
    have hDL := hFeeSpl hFeeP
    have h64Sz : UInt64.size = 2 ^ 64 := rfl
    have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by
      have hPreDL : sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165 := by
        rcases hj35 with rfl | rfl; exact hDL.1; exact hDL.2
      have hBj := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
      have := congrArg UInt64.toNat (hIj.2.2.2.2.2.2.1.symm.trans hPreDL)
      rw [UInt64.toNat_ofNat_of_lt' (by rw [h64Sz]; omega)] at this; exact this
    have hDPj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; rw [hMax10k] at this; omega)
    have h64 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 64 64 (by have := hIj.2.1; rw [hMax10k] at this; omega) rfl
    refine readU64_eq_of_mem_agree (by rw [h64]; have := hIj.2.1; rw [hMax10k] at this; omega) fun x hx =>
      hOutM x (fun h => h.elim (fun hs => by have := hIj.1; unfold inSpanNat at hx; rw [h64] at hx; omega) fun hm' => by
        unfold inSpan at hm'; dsimp only [mData] at hm'; rw [hOr1, hMktSz] at hD1j; unfold inSpanNat at hx; rw [h64, hDP1, hDPj] at *; omega)
  have h8n : (8 : UInt64).toNat = 8 := rfl
  refine ⟨sMid, by rw [hPflEq88 PflOff.capital (by decide), hPflEq88 PflOff.totalLockedMm (by decide)],
    by rw [hLpV.memEqOutside_readU64 (by decide) hOutM (fun _ hx hm' =>
      not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (off := LegOff.rawBasis) (w := 8) (by decide) ⟨hx.1, by rw [h8n]; exact hx.2⟩)) hm'), hFeeRaw],
    hDexEq136 DexOff.totalCapital (by decide), hDexEq136 DexOff.vaultBalance (by decide), hEqD0.2, hEqD0.1,
    fun hFeeP => ⟨hTok64 3 h3 (Or.inl rfl) hFeeP, hTok64 5 h5 (Or.inr rfl) hFeeP, hEq30.1, hEq50.1, hEq30.2, hEq50.2⟩,
    hEqF0.1, hEqF0.2, hSpMid, hRest⟩

private theorem op12_tail_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length) (h6 : 6 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat)
    (hOr1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat)
    (hOr2 : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat)
    (mode : UInt8) (hMode01 : mode = 0 ∨ mode = 1)
    (slotIdxU curSlot rawB rawClose shortfall liqFee freshCtx : UInt64) (side : UInt8)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat)
    (sClk sSet sPreFee sFee sPost : SvmState)
    (hSpCk : StackRoom sClk 3900)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hSet : Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU curSlot (mode == 0) sClk = .ok shortfall sSet)
    (hPreFeeAgreeAll : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPreFee.mem x = sSet.mem x)
    (hSpFee : StackRoom sFee 3052)
    (hFeeFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm) 8 x →
      ¬ inSpan (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.lockedMm) 8 x →
      (0 < liqFee.toNat →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) 65 x ∧
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) 8 x ∧
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset) 8 x ∧
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset) 8 x) →
      sFee.mem x = sPreFee.mem x)
    (hFeeSpl : 0 < liqFee.toNat →
      accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) = splTokenProgId ∧
      accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) = splTokenProgId ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) = 165 ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) = 165 ∧
      (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accIsWritableOffset) ≠ 0 ∧
      (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accIsWritableOffset) ≠ 0 ∧
      sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) =
        (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) + liqFee ∧
      sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) =
        (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) - liqFee ∧
      liqFee.toNat ≤ ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64)).toNat ∧
      ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64)).toNat + liqFee.toNat < 2 ^ 64)
    (hRawEqClk : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) = rawB)
    (hTail : ((do
      if mode == 1 then do
        SolanaM.require (shortfall == 0) PErr.insufficientMargin
        SolanaM.require (UInt64.ofNat (txAccSpecs c metas signers).length >= 9) Err.notEnoughAccountKeys
        let liqPfl ← AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
        let liqOwner ← AccountView.nextCursor liqPfl
        Program.requireNonDup liqPfl; Program.requireNonDup liqOwner
        Program.requireSigner liqOwner; Program.requireWritable liqPfl
        Program.requireKeyNe (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
        Program.checkOwnedMagic liqPfl (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) PflOff.size MAGIC_PORTFOLIO
        let lData := AccountView.dataPtr liqPfl
        Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (lData + PflOff.dex) PErr.dexMismatch
        Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
        let oiSide ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
          (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
        SolanaM.require (oiSide > 0) PErr.adlHaircutActive
        let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
          (sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
        let liqLp := Program.legPtrAt lData liqSlot
        let liqSide ← loadU8 liqLp LegOff.side
        SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
        let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot curSlot false
        Program.creditLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) lData liqSlot side rawClose curSlot
        Program.requirePortfolioIm lData freshCtx curSlot
      else do
        if (← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.status) == STATUS_WINDDOWN then
          if side == SIDE_LONG then
            Program.closeSingleLegSide (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong rawClose true
          else
            Program.closeSingleLegSide (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort rawClose true
        else do
          let oiL ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiLong
          let oiS ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiShort
          let rL ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.rawBasisLong
          let rS ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.rawBasisShort
          let minOi := if oiL < oiS then oiL else oiS
          let oiSide := if side == SIDE_LONG then oiL else oiS
          let rawSide := if side == SIDE_LONG then rL else rS
          let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
          let mut eff := if effProp < minOi then effProp else minOi
          let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
          let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
          if eff < minOi then
            let remOi := minOi - eff
            if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
              eff := minOi
          let oiL' := oiL - eff
          let oiS' := oiS - eff
          SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
          storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiLong oiL'
          storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.oiShort oiS'
          storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.rawBasisLong rL'
          storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.rawBasisShort rS'
          storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
          storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      Program.debitLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU rawClose curSlot
      Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU) : SolanaM Unit) sFee = .ok () sPost) :
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    let lp := Program.legPtrAt fData slotIdxU
    ∃ (sMid : SvmState),
      (sMid.readU64 (fData + PflOff.capital)).toNat + (sMid.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (sFee.readU64 (fData + PflOff.capital)).toNat + (sFee.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      sMid.readU64 (lp + LegOff.rawBasis) = rawB ∧
      (mode = 0 →
        sMid.readU64 (dData + DexOff.totalCapital) = sFee.readU64 (dData + DexOff.totalCapital) ∧
        sMid.readU64 (dData + DexOff.vaultBalance) = sFee.readU64 (dData + DexOff.vaultBalance) ∧
        sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) =
          sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) ∧
        (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat ≤ x.toNat → x.toNat < dData.toNat → sMid.mem x = sFee.mem x)) ∧
      (0 < liqFee.toNat →
        sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) =
          sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) ∧
        sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) =
          sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) ∧
        (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat ≤ x.toNat →
          x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)).toNat → sMid.mem x = sFee.mem x) ∧
        (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat ≤ x.toNat →
          x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)).toNat → sMid.mem x = sFee.mem x) ∧
        sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) =
          sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) ∧
        sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) =
          sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)) ∧
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat ≤ x.toNat → x.toNat < fData.toNat → sMid.mem x = sFee.mem x) ∧
      sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) =
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) ∧
      StackRoom sMid 50 ∧
      (mode = 1 → shortfall = 0) ∧
      (do Program.debitLegRaw mData fData slotIdxU rawClose curSlot; Program.freeLegIfEmpty fData slotIdxU) sMid = .ok () sPost := by
  have hv := hB.valid_input df.percProgId
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hInfo3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hInfo5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hInfo6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have h10k' : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDexSz : DexOff.size.toNat = 136 := rfl
  have hMktSz : MktOff.size.toNat = 464 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hHdrSz : PflOff.headerSize.toNat = 144 := rfl
  have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hInfo0.2.1; rw [h10k'] at this; omega)
  have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hInfo1.2.1; rw [h10k'] at this; omega)
  have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hInfo2.2.1; rw [h10k'] at this; omega)
  have hDP3 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (by have := hInfo3.2.1; rw [h10k'] at this; omega)
  have hDP5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hInfo5.2.1; rw [h10k'] at this; omega)
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
  let lp := Program.legPtrAt fData slotIdxU
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h64Sz : UInt64.size = 2 ^ 64 := rfl
  have hdV : DexPtrValid dData := ⟨by dsimp only [dData]; rw [hDP0]; have := hInfo0.1; omega, by dsimp only [dData]; rw [hDP0]; have := hInfo0.2.1; rw [hOr0, h10k'] at this; omega⟩
  have hmV : MktPtrValid mData := ⟨by dsimp only [mData]; rw [hDP1]; have := hInfo1.1; omega, by dsimp only [mData]; rw [hDP1]; have := hInfo1.2.1; rw [hOr1, h10k'] at this; omega⟩
  have hfV : PflPtrValid fData := ⟨by dsimp only [fData]; rw [hDP2]; have := hInfo2.1; omega, by dsimp only [fData]; rw [hDP2]; have := hInfo2.2.1; rw [hOr2, h10k'] at this; omega⟩
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hHdrV : SpanValid fData PflOff.headerSize := ⟨hfV.1, by have := hfV.2; have : PflOff.headerSize.toNat = 144 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hfV hSlotLt
  have hNW_L := fun o ho => (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hDM : spansDisjoint dData DexOff.size mData MktOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _)
  have hDF : spansDisjoint dData DexOff.size fData PflOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h2 (by omega) hnd0 hnd2 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hMF : spansDisjoint mData MktOff.size fData PflOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hFeeRaw : sFee.readU64 (lp + LegOff.rawBasis) = rawB := by
    have h253 : (88 + SPL_TOKEN_SIZE).toNat = 253 := by decide
    have h64n : (64 : UInt64).toNat = 64 := rfl; have h65n : (65 : UInt64).toNat = 65 := rfl
    have h72n : ABI.accLamportsOffset.toNat = 72 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
    have hDisj23 : spansDisjoint fData PflOff.size (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (88 + SPL_TOKEN_SIZE) := by
      have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 h3 (by decide) hnd2 hnd3
      rw [hOr2, hPflSz] at hD
      dsimp only [fData]; exact hD.elim (fun h => Or.inl (by rw [hDP2]; omega)) (fun h => Or.inr (by rw [hDP2]; omega))
    have hDisj25 : spansDisjoint fData PflOff.size (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (88 + SPL_TOKEN_SIZE) := by
      have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 h5 (by decide) hnd2 hnd5
      rw [hOr2, hPflSz] at hD
      dsimp only [fData]; exact hD.elim (fun h => Or.inl (by rw [hDP2]; omega)) (fun h => Or.inr (by rw [hDP2]; omega))
    have hEq := readU64_eq_of_memEqRange (s1 := sFee) (s2 := sSet) (hNW_L LegOff.rawBasis (by decide)) fun x hx => by
      have hxLoF : ACC_MEM_LO.toNat ≤ x.toNat := by
        have := hInfo2.1; have hIn := legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hx)
        unfold inSpan at hIn; dsimp only [fData] at hIn; rw [hDP2] at hIn; omega
      have h72_5 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) ABI.accLamportsOffset 72
        (by have := hInfo5.2.1; rw [h10k'] at this; omega) rfl
      have h72_3 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) ABI.accLamportsOffset 72
        (by have := hInfo3.2.1; rw [h10k'] at this; omega) rfl
      rw [hFeeFrame x hxLoF
            (fun hd => not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hx)) (hdV.inSpan_sub (by decide) hd))
            (fun hd => not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hx)) (hdV.inSpan_sub (by decide) hd))
            (fun hf' => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hf'))
            (fun hf' => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hf'))
            (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)
            (fun _ => ⟨fun hs => not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisj25) (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hx)) (by
                  unfold inSpan at hs ⊢; rw [u64_add_toNat_noWrap (by have := hInfo5.2.1; rw [h10k'] at this; omega), hDP5] at hs; omega),
              fun hl => not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisj23) (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hx)) (by
                  unfold inSpan at hl ⊢; rw [u64_add_toNat_noWrap (by have := hInfo3.2.1; rw [h10k'] at this; omega), hDP3] at hl; omega),
              fun hs => not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisj25) (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hx)) (by
                  unfold inSpan at hs ⊢; rw [h72_5] at hs; omega),
              fun hl => not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisj23) (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hx)) (by
                  unfold inSpan at hl ⊢; rw [h72_3] at hl; omega)⟩),
          hPreFeeAgreeAll x hxLoF]
    have hSetRaw : sSet.readU64 (lp + LegOff.rawBasis) = rawB := by
      have hSr := (settleRefresh_preserves_outside_data4 hdV hmV hfV hSlotLt hDM hDF hMF (hSpCk.mono (by omega)) hSet).2.2.2.2.2
      exact hSr.trans hRawEqClk
    exact hEq.trans hSetRaw
  have hFeeAgreeGe6 : ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤ x.toNat →
      sFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x := by
    intro x hx
    have hSlotLe6 : ∀ (j : Nat) (hj : j < metas.length), j < 6 →
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 +
          (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat := by
      intro j hj hj6 hndj
      have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj h6 (by omega) hndj hnd6
      have hLe := accPtr_le_mono_of_valid hv (by omega : j ≤ 6) (by rw [txAccSpecs_length]; exact h6)
      omega
    have hP0Le6 := hSlotLe6 0 h0 (by decide) hnd0
    have hP1Le6 := hSlotLe6 1 h1 (by decide) hnd1
    have hP2Le6 := hSlotLe6 2 h2 (by decide) hnd2
    have hP3Le6 := hSlotLe6 3 h3 (by decide) hnd3
    have hP5Le6 := hSlotLe6 5 h5 (by decide) hnd5
    have hInD_false : inSpan dData DexOff.size x → False := fun h => by
      unfold inSpan at h; dsimp only [dData] at h; rw [hDP0] at h; rw [hOr0, hDexSz] at hP0Le6; omega
    have hInM_false : inSpan mData MktOff.size x → False := fun h => by
      unfold inSpan at h; dsimp only [mData] at h; rw [hDP1] at h; rw [hOr1, hMktSz] at hP1Le6; omega
    have hInF_false : inSpan fData PflOff.size x → False := fun h => by
      unfold inSpan at h; dsimp only [fData] at h; rw [hDP2] at h; rw [hOr2, hPflSz] at hP2Le6; omega
    have hNotD : ¬ inSpan (dData + DexOff.totalCapital) 8 x ∧ ¬ inSpan (dData + DexOff.vaultBalance) 8 x :=
      ⟨fun h => hInD_false (hdV.inSpan_sub (by decide) h), fun h => hInD_false (hdV.inSpan_sub (by decide) h)⟩
    have hNotF : ¬ inSpan (fData + PflOff.capital) 8 x ∧ ¬ inSpan (fData + PflOff.totalLockedMm) 8 x ∧ ¬ inSpan (lp + LegOff.lockedMm) 8 x :=
      ⟨fun h => hInF_false (hfV.inSpan_sub (by decide) h),
       fun h => hInF_false (hfV.inSpan_sub (by decide) h),
       fun h => hInF_false (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h))⟩
    have hNotTok : ∀ (_ : 0 < liqFee.toNat),
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) 65 x ∧
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) 8 x ∧
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset) 8 x ∧
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset) 8 x := fun hFeeP => by
      have hSPL := hFeeSpl hFeeP
      have hSz3 : (c.acctOrEmpty (metas[3]'h3).key).data.size = 165 := by
        have hB3 := hB.2.1 (metas[3]'h3) (List.getElem_mem h3)
        have hMod := congrArg UInt64.toNat (hInfo3.2.2.2.2.2.2.1.symm.trans hSPL.2.2.1)
        rw [UInt64.toNat_ofNat_of_lt' (by rw [h64Sz]; omega)] at hMod; exact hMod
      have hSz5 : (c.acctOrEmpty (metas[5]'h5).key).data.size = 165 := by
        have hB5 := hB.2.1 (metas[5]'h5) (List.getElem_mem h5)
        have hMod := congrArg UInt64.toNat (hInfo5.2.2.2.2.2.2.1.symm.trans hSPL.2.2.2.1)
        rw [UInt64.toNat_ofNat_of_lt' (by rw [h64Sz]; omega)] at hMod; exact hMod
      have h64n : (64 : UInt64).toNat = 64 := rfl
      have h64_5 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 152 := by
        rw [u64_add_toNat_noWrap (by have := hInfo5.2.1; rw [h10k'] at this; omega), hDP5]; rfl
      have h64_3 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + 152 := by
        rw [u64_add_toNat_noWrap (by have := hInfo3.2.1; rw [h10k'] at this; omega), hDP3]; rfl
      have h72_5 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 72 :=
        ptr_add_nat ABI.accLamportsOffset 72 (by have := hInfo5.2.1; rw [h10k'] at this; omega) rfl
      have h72_3 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + 72 :=
        ptr_add_nat ABI.accLamportsOffset 72 (by have := hInfo3.2.1; rw [h10k'] at this; omega) rfl
      have h8n : (8 : UInt64).toNat = 8 := rfl; have h65n : (65 : UInt64).toNat = 65 := rfl
      refine ⟨fun h => by unfold inSpan at h; omega, fun h => by unfold inSpan at h; omega,
        fun h => by unfold inSpan at h; omega, fun h => by unfold inSpan at h; omega⟩
    have hFeeX := hFeeFrame x (by have := hInfo6.1; omega) hNotD.1 hNotD.2 hNotF.1 hNotF.2.1 hNotF.2.2 hNotTok
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by
      have := hInfo6.1; omega
    have hSetSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdxU curSlot shortfall (mode == 0)
      sClk sSet hdV hmV hfV hSlotLt hDM hDF hMF (hSpCk.mono (by omega)) hSet
    have hNotSet : ¬ MemStackOr (SettleRefreshFootprint dData mData fData slotIdxU (mode == 0)) x := fun h => h.elim hxSt fun hS => by
      rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt hS with h | h | h
      · exact hInD_false h
      · exact hInM_false h
      · exact hInF_false h
    rw [hFeeX, hPreFeeAgreeAll x (by have := hInfo6.1; omega), hSetSpec.1 x hNotSet,
        hClkAcc x (by have := hInfo6.1; omega)]
  have hFeeSpl165 : 0 < liqFee.toNat →
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) = 165 ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) = 165 :=
    fun h => ⟨(hFeeSpl h).2.2.1, (hFeeSpl h).2.2.2.1⟩
  by_cases hM1 : (mode == 1) = true
  · simp only [hM1, ↓reduceIte] at hTail
    have hM1Eq : mode = 1 := beq_iff_eq.mp hM1
    have hSetSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdxU curSlot shortfall (mode == 0)
      sClk sSet hdV hmV hfV hSlotLt hDM hDF hMF (hSpCk.mono (by omega)) hSet
    have hFeeKey0 : readPubkey sFee (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) =
        readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) := by
      have hK0p := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hInfo0.2.1; rw [hOr0, h10k'] at this; omega)
      exact readPubkey_eq_of_mem_agree (by rw [hK0p]; have := hInfo0.2.1; rw [hOr0, h10k'] at this; omega) fun x hx => by
        have hxLtD : x.toNat < dData.toNat := by unfold inSpanNat at hx; rw [hK0p] at hx; dsimp only [dData]; rw [hDP0]; omega
        have hxLtDNat : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 := by
          unfold inSpanNat at hx; rw [hK0p] at hx; omega
        have hxAccLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; rw [hK0p] at hx; have := hInfo0.1; omega
        have h64_3 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) 64 64
          (by have := hInfo3.2.1; rw [h10k'] at this; omega) rfl
        have h64_5 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) 64 64
          (by have := hInfo5.2.1; rw [h10k'] at this; omega) rfl
        have h72_3 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) ABI.accLamportsOffset 72
          (by have := hInfo3.2.1; rw [h10k'] at this; omega) rfl
        have h72_5 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) ABI.accLamportsOffset 72
          (by have := hInfo5.2.1; rw [h10k'] at this; omega) rfl
        have hD03 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h3 (by decide) hnd0 hnd3
        rw [hOr0, hDexSz] at hD03
        have hLt01 := accPtr_le_mono_of_valid hv (show 0 ≤ 1 by decide) (by rw [txAccSpecs_length]; exact h1)
        have hLt02 := accPtr_le_mono_of_valid hv (show 0 ≤ 2 by decide) (by rw [txAccSpecs_length]; exact h2)
        have hLt03 := accPtr_le_mono_of_valid hv (show 0 ≤ 3 by decide) (by rw [txAccSpecs_length]; exact h3)
        have hLt35 := accPtr_le_mono_of_valid hv (show 3 ≤ 5 by decide) (by rw [txAccSpecs_length]; exact h5)
        have hSub := hFeeFrame x hxAccLo
          (fun h => by have := hdV.inSpan_sub (by decide) h; unfold inSpan at this; omega)
          (fun h => by have := hdV.inSpan_sub (by decide) h; unfold inSpan at this; omega)
          (fun h => by have := hfV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [fData] at this; rw [hDP2] at this; omega)
          (fun h => by have := hfV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [fData] at this; rw [hDP2] at this; omega)
          (fun h => by have := legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h); unfold inSpan at this; dsimp only [fData] at this; rw [hDP2] at this; omega)
          (fun _ => ⟨fun h => by unfold inSpan at h; rw [h64_5, hDP5] at h; omega,
              fun h => by unfold inSpan at h; rw [h64_3, hDP3] at h; omega,
              fun h => by unfold inSpan at h; rw [h72_5] at h; omega,
              fun h => by unfold inSpan at h; rw [h72_3] at h; omega⟩)
        rw [hSub, hPreFeeAgreeAll x hxAccLo]
        have hNotS : ¬ MemStackOr (SettleRefreshFootprint dData mData fData slotIdxU (mode == 0)) x := fun hr => hr.elim
          (fun hs => by omega) fun hS => by
          rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt hS with h | h | h
          · unfold inSpan at h; omega
          · unfold inSpan at h; dsimp only [mData] at h; rw [hDP1] at h; omega
          · unfold inSpan at h; dsimp only [fData] at h; rw [hDP2] at h; omega
        exact (hSetSpec.1 x hNotS).trans (hClkAcc x hxAccLo)
    rcases op12_mode1_step df c metas signers ix hB h0 h1 h2 h3 h5 h6 hnd0 hnd1 hnd2 hnd3 hnd5 hnd6
        hOr0 hOr1 hOr2 slotIdxU curSlot rawB rawClose shortfall liqFee freshCtx
        (sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
        side hSlotLt sFee sPost hSpFee hFeeRaw hFeeAgreeGe6 hFeeKey0 hFeeSpl165 hTail with
      ⟨sMid, hCap, hRaw, hSpl, hHdr2, hDL2, hSpMid, hSf0, hRest⟩
    exact ⟨sMid, hCap, hRaw, fun h => absurd h (by rw [hM1Eq]; decide), hSpl, hHdr2, hDL2, hSpMid, fun _ => hSf0, hRest⟩
  · have hM0 : mode = 0 := by rcases hMode01 with h | h; exact h; exact absurd (by rw [h]; decide) hM1
    simp only [hM1, Bool.false_eq_true, ↓reduceIte] at hTail
    rcases op12_mode0_step df c metas signers ix hB h0 h1 h2 h3 h5 hnd0 hnd1 hnd2 hnd3 hnd5
        hOr0 hOr1 hOr2 slotIdxU curSlot rawB rawClose liqFee side hSlotLt sFee sPost hSpFee hFeeRaw hFeeSpl165 hTail with
      ⟨sMid, hCap, hRaw, hDC, hVB, hDL0, hHdr0, hSpl, hHdr2, hDL2, hSpMid, hRest⟩
    exact ⟨sMid, hCap, hRaw, fun _ => ⟨hDC, hVB, hDL0, hHdr0⟩, hSpl, hHdr2, hDL2, hSpMid, fun h => absurd hM0 (by rw [h]; decide), hRest⟩



private theorem op12_post_commit_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hWrt0 : metaIsWritable metas (metas[0]'h0).key = true)
    (hWrt2 : metaIsWritable metas (metas[2]'h2).key = true)
    (dAcct1 mAcct1 vAcct1 : ChainAcct)
    (hd1 : c.accts (metas[0]'h0).key = some dAcct1)
    (hm1 : c.accts (metas[1]'h1).key = some mAcct1)
    (hv1 : c.accts (metas[2]'h2).key = some vAcct1)
    (hdSz : dAcct1.data.size = DexOff.size.toNat)
    (hmSz : mAcct1.data.size = MktOff.size.toNat)
    (hvSz : vAcct1.data.size = PflOff.size.toNat)
    (mode : UInt8) (slotIdxU curSlot rawB rawClose shortfall liqFee : UInt64)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat)
    (hLeRaw : rawClose.toNat ≤ rawB.toNat)
    (sClk sSet sPreFee sFee sMid sPost : SvmState)
    (hSpCk : StackRoom sClk 3900)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hSet : Program.settleAndRefreshLeg
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      slotIdxU curSlot (mode == 0) sClk = .ok shortfall sSet)
    (hPreFeeAgreeAll : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPreFee.mem x = sSet.mem x)
    (hPreFeeAgreeNonSettle : ∀ (j : Nat) (hj : j < metas.length)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 0 → j ≠ 1 → j ≠ 2 →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x →
        sPreFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hFeeCapEq : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat +
        (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat + liqFee.toNat =
      (sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat +
        (sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat)
    (hFeeDC : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital)).toNat + liqFee.toNat =
      (sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital)).toNat)
    (hFeeVB : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance)).toNat + liqFee.toNat =
      (sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance)).toNat)
    (hFeeFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm) 8 x →
      ¬ inSpan (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.lockedMm) 8 x →
      (0 < liqFee.toNat →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) 65 x ∧
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) 8 x ∧
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset) 8 x ∧
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accLamportsOffset) 8 x) →
      sFee.mem x = sPreFee.mem x)
    (hFeeSpl : 0 < liqFee.toNat →
      accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) = splTokenProgId ∧
      accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) = splTokenProgId ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) = 165 ∧
      (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) = 165 ∧
      (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accIsWritableOffset) ≠ 0 ∧
      (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accIsWritableOffset) ≠ 0 ∧
      sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) =
        (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) + liqFee ∧
      sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) =
        (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) - liqFee ∧
      liqFee.toNat ≤ ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64)).toNat ∧
      ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64)).toNat + liqFee.toNat < 2 ^ 64)
    (hRawEqV1 : acctLegRawBasis vAcct1 slotIdxU.toNat = rawB)
    (hMidCapEq : (sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat +
        (sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat =
      (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat +
        (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat)
    (hMidRaw : sMid.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) = rawB)
    (hMidDex : mode = 0 →
      sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) =
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) ∧
      sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) =
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) ∧
      sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) =
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) ∧
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat → sMid.mem x = sFee.mem x))
    (hMidSpl : 0 < liqFee.toNat →
      sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) =
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) ∧
      sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) =
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) ∧
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)).toNat → sMid.mem x = sFee.mem x) ∧
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)).toNat → sMid.mem x = sFee.mem x) ∧
      sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) =
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) ∧
      sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) =
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset))
    (hMidHdr2 : ∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat → sMid.mem x = sFee.mem x)
    (hMidDL2 : sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) =
      sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset))
    (hSpMid : StackRoom sMid 50)
    (hTail : (do
      Program.debitLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU rawClose curSlot
      Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU) sMid = .ok () sPost) :
    let cPost := commitTx c metas signers sPost
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    ∃ vAcct2 : ChainAcct,
      cPost.accts (metas[2]'h2).key = some vAcct2 ∧
      acctPflTotalCap vAcct2 + liqFee.toNat =
        (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (acctLegRawBasis vAcct2 slotIdxU.toNat).toNat =
        (if rawClose.toNat = (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat then 0
         else (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat - rawClose.toNat) ∧
      (0 < liqFee.toNat →
        ∃ lt1 vp1 lt2 vp2 : ChainAcct,
          c.accts (metas[3]'h3).key = some lt1 ∧ c.accts (metas[5]'h5).key = some vp1 ∧
          cPost.accts (metas[3]'h3).key = some lt2 ∧ cPost.accts (metas[5]'h5).key = some vp2 ∧
          lt1.owner = splTokenProgId ∧ vp1.owner = splTokenProgId ∧
          lt1.data.size = SPL_TOKEN_SIZE.toNat ∧ vp1.data.size = SPL_TOKEN_SIZE.toNat ∧
          (byteArrayReadU64 lt2.data 64).toNat = (byteArrayReadU64 lt1.data 64).toNat + liqFee.toNat ∧
          (byteArrayReadU64 vp2.data 64).toNat + liqFee.toNat = (byteArrayReadU64 vp1.data 64).toNat) ∧
      (mode = 0 →
        ∃ dAcct2 : ChainAcct,
          cPost.accts (metas[0]'h0).key = some dAcct2 ∧
          (acctDexTotalCapital dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.totalCapital)).toNat ∧
          (acctDexVaultBalance dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.vaultBalance)).toNat) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
  let lp := Program.legPtrAt fData slotIdxU
  have hv := hB.valid_input df.percProgId
  have hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hd1]; exact hdSz
  have hOr1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hm1]; exact hmSz
  have hOr2 : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hv1]; exact hvSz
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hInfo3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hInfo5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hMax10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDexSz' : DexOff.size.toNat = 136 := rfl
  have hMktSz' : MktOff.size.toNat = 464 := rfl
  have hPflSz' : PflOff.size.toNat = 976 := rfl
  have hDP0_n : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 :=
    dataPtr_toNat_of_lt (by have := hInfo0.2.1; rw [hMax10k] at this; omega)
  have hDP1_n : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 88 :=
    dataPtr_toNat_of_lt (by have := hInfo1.2.1; rw [hMax10k] at this; omega)
  have hDP2_n : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat + 88 :=
    dataPtr_toNat_of_lt (by have := hInfo2.2.1; rw [hMax10k] at this; omega)
  have hDP3_n : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + 88 :=
    dataPtr_toNat_of_lt (by have := hInfo3.2.1; rw [hMax10k] at this; omega)
  have hDP5_n : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 :=
    dataPtr_toNat_of_lt (by have := hInfo5.2.1; rw [hMax10k] at this; omega)
  have hdV : DexPtrValid dData :=
    ⟨by dsimp only [dData]; rw [hDP0_n]; have := hInfo0.1; omega,
     by dsimp only [dData]; rw [hDP0_n]; have := hInfo0.2.1; rw [hOr0, hMax10k] at this; omega⟩
  have hmV : MktPtrValid mData :=
    ⟨by dsimp only [mData]; rw [hDP1_n]; have := hInfo1.1; omega,
     by dsimp only [mData]; rw [hDP1_n]; have := hInfo1.2.1; rw [hOr1, hMax10k] at this; omega⟩
  have hfV : PflPtrValid fData :=
    ⟨by dsimp only [fData]; rw [hDP2_n]; have := hInfo2.1; omega,
     by dsimp only [fData]; rw [hDP2_n]; have := hInfo2.2.1; rw [hOr2, hMax10k] at this; omega⟩
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hDM := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _)
  have hDF := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h2 (by omega) hnd0 hnd2 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hMF := slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hSetSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdxU curSlot shortfall (mode == 0)
    sClk sSet hdV hmV hfV hSlotLt hDM hDF hMF (hSpCk.mono (by omega)) hSet
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sDeb, hDeb, hFree⟩
  have hDebSpec := kernel_debitLegRaw_spec mData fData slotIdxU rawClose curSlot sMid sDeb hmV hfV hSlotLt hMF (hSpMid.mono (by omega)) hDeb
  have hFreeSpec := kernel_freeLegIfEmpty_spec fData slotIdxU sDeb sPost hfV hSlotLt hFree
  have hSlotGap : ∀ {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hij : i < j)
      (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat := by
    intro i j hi hj hij hndi hndj
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hi hj (by omega) hndi hndj
    have hL := accPtr_le_mono_of_valid hv (by omega : i ≤ j) (by rw [txAccSpecs_length]; exact hj)
    omega
  have hG12 := hSlotGap h1 h2 (by decide) hnd1 hnd2; rw [hOr1] at hG12
  have hG01 := hSlotGap h0 h1 (by decide) hnd0 hnd1; rw [hOr0] at hG01
  have hG13 := hSlotGap h1 h3 (by decide) hnd1 hnd3; rw [hOr1] at hG13
  have hG15 := hSlotGap h1 h5 (by decide) hnd1 hnd5; rw [hOr1] at hG15
  have hG02 := hSlotGap h0 h2 (by decide) hnd0 hnd2; rw [hOr0] at hG02
  have hG23 := hSlotGap h2 h3 (by decide) hnd2 hnd3; rw [hOr2] at hG23
  have hG25 := hSlotGap h2 h5 (by decide) hnd2 hnd5; rw [hOr2] at hG25
  have hPostNotLeg : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) 88 x ∨ inSpan dData DexOff.size x ∨
      inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 88 x ∨
      inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (88 + SPL_TOKEN_SIZE.toNat) x ∨
      inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (88 + SPL_TOKEN_SIZE.toNat) x →
      ¬ MemStackOr (LegRawFootprint mData fData slotIdxU) x ∧ ¬ FreeLegFootprint fData slotIdxU x := fun x hx => by
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by
      rcases hx with h | h | h | h | h
      · have := hInfo2.1; unfold inSpanNat at h; omega
      · have := hdV.1; unfold inSpan at h; omega
      · have := hInfo0.1; unfold inSpanNat at h; omega
      · have := hInfo3.1; unfold inSpanNat at h; omega
      · have := hInfo5.1; unfold inSpanNat at h; omega
    have hInM_false : inSpan mData MktOff.size x → False := fun hm' => by
      rcases hx with h | h | h | h | h
      · unfold inSpanNat at h; unfold inSpan at hm'; dsimp only [mData] at hm'; rw [hDP1_n] at hm'; omega
      · exact not_inSpan_of_spansDisjoint hDM hm' h
      · unfold inSpanNat at h; unfold inSpan at hm'; dsimp only [mData] at hm'; rw [hDP1_n] at hm'; omega
      · unfold inSpanNat at h; unfold inSpan at hm'; dsimp only [mData] at hm'; rw [hDP1_n] at hm'; omega
      · unfold inSpanNat at h; unfold inSpan at hm'; dsimp only [mData] at hm'; rw [hDP1_n] at hm'; omega
    have hInF_false : inSpan fData PflOff.size x → False := fun hf' => by
      rcases hx with h | h | h | h | h
      · unfold inSpanNat at h; unfold inSpan at hf'; dsimp only [fData] at hf'; rw [hDP2_n] at hf'; omega
      · exact not_inSpan_of_spansDisjoint hDF hf' h
      · unfold inSpanNat at h; unfold inSpan at hf'; dsimp only [fData] at hf'; rw [hDP2_n] at hf'; omega
      · unfold inSpanNat at h; unfold inSpan at hf'; dsimp only [fData] at hf'; rw [hDP2_n] at hf'; omega
      · unfold inSpanNat at h; unfold inSpan at hf'; dsimp only [fData] at hf'; rw [hDP2_n] at hf'; omega
    refine ⟨fun h => h.elim hxSt fun hL => ?_, fun h => hInF_false (legPtrAt_inSpan_pfl hfV hSlotLt h)⟩
    rcases hL with h | h | h | h | h | h
    · exact hInM_false (hmV.inSpan_sub (by decide) h)
    · exact hInF_false (hfV.inSpan_sub (by decide) h)
    · exact hInF_false (hfV.inSpan_sub (by decide) h)
    · exact hInF_false (hfV.inSpan_sub (by decide) h)
    · exact hInF_false (hfV.inSpan_sub (by decide) h)
    · exact hInF_false (legPtrAt_inSpan_pfl hfV hSlotLt h)
  have hPostSlotEq : ∀ (j : Nat) (hj : j < metas.length) (hMem : j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 5)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat → sPost.mem x = sMid.mem x) ∧
      sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
        sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) := by
    intro j hj hMem hndj
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hDPj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; rw [hMax10k] at this; omega)
    have h80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by have := hIj.2.1; rw [hMax10k] at this; omega) rfl
    have hSub : ∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat →
        inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) 88 x ∨ inSpan dData DexOff.size x ∨
        inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 88 x ∨
        inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (88 + SPL_TOKEN_SIZE.toNat) x ∨
        inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (88 + SPL_TOKEN_SIZE.toNat) x := fun x hLo hHi => by
      have h88 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 = (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat := by omega
      rcases hMem with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨hLo, by omega⟩))
      · exact Or.inl ⟨hLo, by omega⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hLo, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hLo, by omega⟩)))
    refine ⟨fun x hLo hHi => by
        have ⟨h1', h2'⟩ := hPostNotLeg x (hSub x hLo hHi)
        rw [hFreeSpec.1 x h2', hDebSpec.1 x h1'],
      readU64_eq_of_mem_agree (by rw [h80]; have := hIj.2.1; rw [hMax10k] at this; omega) fun x hx => by
        have hLo : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat := by unfold inSpanNat at hx; rw [h80] at hx; omega
        have hHi : x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat := by unfold inSpanNat at hx; rw [h80] at hx; omega
        have ⟨h1', h2'⟩ := hPostNotLeg x (hSub x hLo hHi)
        rw [hFreeSpec.1 x h2', hDebSpec.1 x h1']⟩
  have hPostF_cap : (sPost.readU64 (fData + PflOff.capital)).toNat + (sPost.readU64 (fData + PflOff.totalLockedMm)).toNat + liqFee.toNat =
      (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat := by
    rw [hFreeSpec.2.2.1, hFreeSpec.2.2.2, hDebSpec.2.2.2.2.2.2.2.2.1, hMidCapEq, hFeeCapEq]
  have hFreeRawEq : sPost.readU64 (lp + LegOff.rawBasis) = sDeb.readU64 (lp + LegOff.rawBasis) := by
    have hFr := hFree; unfold Program.freeLegIfEmpty at hFr
    have hFr := bind_loadU8_ok hFr
    rcases ite_sol_cases_iff hFr with ⟨_, hFr⟩ | ⟨_, hFr⟩
    · have hFr := bind_loadU8_ok hFr; have hFr := bind_loadU64_ok hFr
      have hFr := bind_loadU64_ok hFr; have hFr := bind_loadU64_ok hFr
      rcases ite_sol_cases_iff hFr with ⟨hEmp, hZ⟩ | ⟨_, hFr⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hEmp
        have hLpV' : SpanValid (Program.legPtrAt fData slotIdxU) PflOff.legStride := hLpV
        have hZ6 := zeroWordsLoop_zero_u64 (Program.legPtrAt fData slotIdxU) 13 0 (PflOff.legStride >>> 3) 6 sDeb sPost
          (by decide) (by decide) (by rw [u64_add_0]; have := hLpV'.2; have : PflOff.legStride.toNat = 104 := rfl; omega)
          (by decide) hZ
        rw [u64_add_0, show (6 : UInt64) * 8 = LegOff.rawBasis from rfl] at hZ6
        rw [hZ6, hEmp.1.1.2]
      · rw [pure_ok_iff] at hFr; rw [hFr.2]
    · rw [pure_ok_iff] at hFr; rw [hFr.2]
  have hPostRaw : (sPost.readU64 (lp + LegOff.rawBasis)).toNat =
      (if rawClose.toNat = (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat then 0
       else (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat - rawClose.toNat) := by
    have hDebRaw : sDeb.readU64 (lp + LegOff.rawBasis) = rawB - rawClose := by rw [hDebSpec.2.2.1, hMidRaw]
    rw [hFreeRawEq, hDebRaw, u64_sub_toNat_noWrap hLeRaw, ← hRawEqV1]
    by_cases hEq : rawClose.toNat = (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat
    · rw [ite_eq_left hEq, hEq, Nat.sub_self]
    · rw [ite_eq_right hEq]
  have hFeeHdr2 : ∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat ≤ x.toNat → x.toNat < fData.toNat →
      sFee.mem x = sPre.mem x := fun x hLo hHi => by
    have hxAccLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hInfo2.1; omega
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by omega
    have hHiN : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat + 88 := by dsimp only [fData] at hHi; rw [hDP2_n] at hHi; exact hHi
    have h64_3 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) 64 64
      (by rw [hDP3_n]; have := hInfo3.2.1; rw [hMax10k] at this; omega) rfl
    have h64_5 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) 64 64
      (by rw [hDP5_n]; have := hInfo5.2.1; rw [hMax10k] at this; omega) rfl
    have h72_3 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) ABI.accLamportsOffset 72
      (by have := hInfo3.2.1; rw [hMax10k] at this; omega) rfl
    have h72_5 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) ABI.accLamportsOffset 72
      (by have := hInfo5.2.1; rw [hMax10k] at this; omega) rfl
    have hSubFee := hFeeFrame x hxAccLo
      (fun h => by have := hdV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [dData] at this; rw [hDP0_n] at this; omega)
      (fun h => by have := hdV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [dData] at this; rw [hDP0_n] at this; omega)
      (fun h => by have := hfV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; omega)
      (fun h => by have := hfV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; omega)
      (fun h => by have := legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h); unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; omega)
      (fun _ => ⟨fun h => by unfold inSpan at h; rw [h64_5, hDP5_n] at h; omega,
          fun h => by unfold inSpan at h; rw [h64_3, hDP3_n] at h; omega,
          fun h => by unfold inSpan at h; rw [h72_5] at h; omega,
          fun h => by unfold inSpan at h; rw [h72_3] at h; omega⟩)
    rw [hSubFee, hPreFeeAgreeAll x hxAccLo, hSetSpec.1 x (fun hr => hr.elim hxSt fun hS => by
      rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt hS with h | h | h
      · unfold inSpan at h; dsimp only [dData] at h; rw [hDP0_n] at h; omega
      · unfold inSpan at h; dsimp only [mData] at h; rw [hDP1_n] at h; omega
      · unfold inSpan at h; dsimp only [fData] at h; rw [hDP2_n] at h; omega),
      hClkAcc x hxAccLo]
  have hPostHdr2 : (∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat → sPost.mem x = sPre.mem x) ∧
      sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) =
        sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) := by
    have hS := hPostSlotEq 2 h2 (Or.inr (Or.inl rfl)) hnd2
    have h80_2 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) ABI.accDataLenOffset 80
      (by have := hInfo2.2.1; rw [hMax10k] at this; omega) rfl
    have hFeeDL2 : sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) =
        sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by rw [h80_2]; have := hInfo2.2.1; rw [hMax10k] at this; omega) fun x hx =>
        hFeeHdr2 x (by unfold inSpanNat at hx; rw [h80_2] at hx; omega) (by unfold inSpanNat at hx; rw [h80_2] at hx; dsimp only [fData]; rw [hDP2_n]; omega)
    exact ⟨fun x hLo hHi => (hS.1 x hLo hHi).trans ((hMidHdr2 x hLo hHi).trans (hFeeHdr2 x hLo hHi)),
      hS.2.trans (hMidDL2.trans hFeeDL2)⟩
  have hC2V := commitTx_writable_at_slot c metas signers sPost hWrt2 h2 rfl hnd2
  let vAcct2 := readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (c.acctOrEmpty (metas[2]'h2).key).executable
  have hV2DL : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset)).toNat = PflOff.size.toNat := by
    rw [hPostHdr2.2, hInfo2.2.2.2.2.2.2.1, hOr2, UInt64.toNat_ofNat_of_lt' (by decide)]
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hV2Pfl64 : ∀ (o : UInt64), o.toNat + 8 ≤ PflOff.size.toNat →
      byteArrayReadU64 vAcct2.data o.toNat = sPost.readU64 (fData + o) := fun o ho => by
    have hInfo2' := hInfo2.2.1; rw [hOr2, hMax10k] at hInfo2'
    have hR := readChainAcctFromSlot_readU64 sPost (metas[2]'h2).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable o.toNat (by rw [hV2DL]; exact ho) (by omega)
    simpa [UInt64.ofNat_toNat] using hR
  have hV2Cap : acctPflTotalCap vAcct2 + liqFee.toNat =
      (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat := by
    unfold acctPflTotalCap acctPflCapital acctPflTotalLockedMm
    rw [show PflOff.capital.toNat = (PflOff.capital : UInt64).toNat from rfl, hV2Pfl64 PflOff.capital (by decide),
        show PflOff.totalLockedMm.toNat = (PflOff.totalLockedMm : UInt64).toNat from rfl, hV2Pfl64 PflOff.totalLockedMm (by decide)]
    exact hPostF_cap
  have hV2Raw : (acctLegRawBasis vAcct2 slotIdxU.toNat).toNat =
      (if rawClose.toNat = (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat then 0
       else (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat - rawClose.toNat) := by
    have hLegOff : legOffNat slotIdxU.toNat = 144 + slotIdxU.toNat * 104 := rfl
    have h48 : LegOff.rawBasis.toNat = 48 := rfl
    have hMax : MAX_LEGS.toNat = 8 := rfl
    have hLpNat := legPtrAt_toNat hfV hSlotLt
    have hEqPtr : fData + UInt64.ofNat (legOffNat slotIdxU.toNat + LegOff.rawBasis.toNat) = lp + LegOff.rawBasis := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by rw [h48]; have := hfV.2; omega),
          u64_add_toNat_noWrap (by rw [hLpNat, h48]; have := hfV.2; omega), hLpNat, hLegOff]
      omega
    unfold acctLegRawBasis
    have hInfo2' := hInfo2.2.1; rw [hOr2, hMax10k] at hInfo2'
    have hR := readChainAcctFromSlot_readU64 sPost (metas[2]'h2).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable (legOffNat slotIdxU.toNat + LegOff.rawBasis.toNat)
      (by rw [hV2DL]; omega) (by omega)
    rw [hEqPtr] at hR; rw [hR]; exact hPostRaw
  refine ⟨vAcct2, hC2V, hV2Cap, hV2Raw, ?_, ?_⟩
  · intro hFeePos
    have ⟨hO3, hO5, hDL3, hDL5, hW3', hW5', hFee3, hFee5, hAmtLe5, hNoOv3⟩ := hFeeSpl hFeePos
    have h35_mid := hMidSpl hFeePos
    have hWrt3 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h3 hnd3 hW3'
    have hWrt5 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h5 hnd5 hW5'
    have hPost3 := hPostSlotEq 3 h3 (Or.inr (Or.inr (Or.inl rfl))) hnd3
    have hPost5 := hPostSlotEq 5 h5 (Or.inr (Or.inr (Or.inr rfl))) hnd5
    have h64_3 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) 64 64
      (by rw [hDP3_n]; have := hInfo3.2.1; rw [hMax10k] at this; omega) rfl
    have h64_5 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) 64 64
      (by rw [hDP5_n]; have := hInfo5.2.1; rw [hMax10k] at this; omega) rfl
    have h72_3 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) ABI.accLamportsOffset 72
      (by have := hInfo3.2.1; rw [hMax10k] at this; omega) rfl
    have h72_5 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) ABI.accLamportsOffset 72
      (by have := hInfo5.2.1; rw [hMax10k] at this; omega) rfl
    have hEqDL : ∀ (j : Nat) (hj : j < metas.length) (hne0 : j ≠ 0) (hne1 : j ≠ 1) (hne2 : j ≠ 2)
        (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
        sPreFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
          sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) := fun j hj hne0 hne1 hne2 hndj => by
      have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
      have h80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by have := hIj.2.1; rw [hMax10k] at this; omega) rfl
      refine readU64_eq_of_mem_agree (by rw [h80]; have := hIj.2.1; rw [hMax10k] at this; omega) fun x hx =>
        hPreFeeAgreeNonSettle j hj hndj hne0 hne1 hne2 x ⟨by unfold inSpanNat at hx; rw [h80] at hx; omega,
          by unfold inSpanNat at hx; rw [h80] at hx; omega⟩
    have hSz3Or0 : (c.acctOrEmpty (metas[3]'h3).key).data.size = SPL_TOKEN_SIZE.toNat := by
      have hB3 := hB.2.1 (metas[3]'h3) (List.getElem_mem h3)
      have := congrArg UInt64.toNat (hInfo3.2.2.2.2.2.2.1.symm.trans hDL3)
      rwa [UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)] at this
    have hSz5Or0 : (c.acctOrEmpty (metas[5]'h5).key).data.size = SPL_TOKEN_SIZE.toNat := by
      have hB5 := hB.2.1 (metas[5]'h5) (List.getElem_mem h5)
      have := congrArg UInt64.toNat (hInfo5.2.2.2.2.2.2.1.symm.trans hDL5)
      rwa [UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)] at this
    have hFeeDL35 : ∀ (j : Nat) (hj : j < metas.length) (hj35 : j = 3 ∨ j = 5),
        sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
          sPreFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) := fun j hj hj35 => by
      have hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false := by
        rcases hj35 with rfl | rfl; exact hnd3; exact hnd5
      have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
      have h80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by have := hIj.2.1; rw [hMax10k] at this; omega) rfl
      refine readU64_eq_of_mem_agree (by rw [h80]; have := hIj.2.1; rw [hMax10k] at this; omega) fun x hx => by
        have hxLo : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 ≤ x.toNat := by unfold inSpanNat at hx; rw [h80] at hx; omega
        have hxHi : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 := by unfold inSpanNat at hx; rw [h80] at hx; omega
        have hxAccLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hIj.1; omega
        have hLt01 := accPtr_le_mono_of_valid hv (show 0 ≤ 1 by decide) (by rw [txAccSpecs_length]; exact h1)
        have hLt02 := accPtr_le_mono_of_valid hv (show 0 ≤ 2 by decide) (by rw [txAccSpecs_length]; exact h2)
        have hLt0j := accPtr_le_mono_of_valid hv (Nat.zero_le j) (by rw [txAccSpecs_length]; exact hj)
        have hD0j := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 hj (by rcases hj35 with rfl | rfl <;> decide) hnd0 hndj
        have hD2j := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 hj (by rcases hj35 with rfl | rfl <;> decide) hnd2 hndj
        have hD35 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h3 h5 (by decide) hnd3 hnd5
        rw [hOr0, hDexSz'] at hD0j
        rw [hOr2, hPflSz'] at hD2j
        rw [hSz3Or0, hSz5Or0, show SPL_TOKEN_SIZE.toNat = 165 from rfl] at hD35
        dsimp only at hD0j hD2j hD35
        have hSzj : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by
          rcases hj35 with rfl | rfl
          · rw [hSz3Or0]; rfl
          · rw [hSz5Or0]; rfl
        rw [hSzj] at hD0j hD2j
        have h8n : (8 : UInt64).toNat = 8 := rfl
        have h65n : (65 : UInt64).toNat = 65 := rfl
        exact hFeeFrame x hxAccLo
          (fun h => by have := hdV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [dData] at this; rw [hDP0_n] at this; rcases hD0j with hc | hc <;> omega)
          (fun h => by have := hdV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [dData] at this; rw [hDP0_n] at this; rcases hD0j with hc | hc <;> omega)
          (fun h => by have := hfV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; rcases hD2j with hc | hc <;> omega)
          (fun h => by have := hfV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; rcases hD2j with hc | hc <;> omega)
          (fun h => by have := legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h); unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; rcases hD2j with hc | hc <;> omega)
          (fun _ => ⟨
            (fun h => by
              unfold inSpan at h; rw [h64_5, hDP5_n] at h
              rcases hj35 with rfl | rfl
              · rcases hD35 with hc | hc <;> omega
              · omega),
            (fun h => by
              unfold inSpan at h; rw [h64_3, hDP3_n] at h
              rcases hj35 with rfl | rfl
              · omega
              · rcases hD35 with hc | hc <;> omega),
            (fun h => by
              unfold inSpan at h; rw [h72_5] at h
              rcases hj35 with rfl | rfl
              · rcases hD35 with hc | hc <;> omega
              · omega),
            (fun h => by
              unfold inSpan at h; rw [h72_3] at h
              rcases hj35 with rfl | rfl
              · omega
              · rcases hD35 with hc | hc <;> omega)⟩)
    have hDL3Post : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset)).toNat = SPL_TOKEN_SIZE.toNat := by
      rw [hPost3.2, h35_mid.2.2.2.2.1, hFeeDL35 3 h3 (Or.inl rfl), hEqDL 3 h3 (by decide) (by decide) (by decide) hnd3,
          show sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) = SPL_TOKEN_SIZE from hDL3]
    have hDL5Post : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)).toNat = SPL_TOKEN_SIZE.toNat := by
      rw [hPost5.2, h35_mid.2.2.2.2.2, hFeeDL35 5 h5 (Or.inr rfl), hEqDL 5 h5 (by decide) (by decide) (by decide) hnd5,
          show sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) = SPL_TOKEN_SIZE from hDL5]
    have h64Sz : UInt64.size = 2 ^ 64 := rfl
    have hSz3Or : (c.acctOrEmpty (metas[3]'h3).key).data.size = SPL_TOKEN_SIZE.toNat := by
      have hB3 := hB.2.1 (metas[3]'h3) (List.getElem_mem h3)
      have := congrArg UInt64.toNat (hInfo3.2.2.2.2.2.2.1.symm.trans hDL3)
      rw [UInt64.toNat_ofNat_of_lt' (by rw [h64Sz]; omega)] at this; exact this
    have hSz5Or : (c.acctOrEmpty (metas[5]'h5).key).data.size = SPL_TOKEN_SIZE.toNat := by
      have hB5 := hB.2.1 (metas[5]'h5) (List.getElem_mem h5)
      have := congrArg UInt64.toNat (hInfo5.2.2.2.2.2.2.1.symm.trans hDL5)
      rw [UInt64.toNat_ofNat_of_lt' (by rw [h64Sz]; omega)] at this; exact this
    obtain ⟨lt1, hlt1⟩ : ∃ lt1 : ChainAcct, c.accts (metas[3]'h3).key = some lt1 := by
      cases hc : c.accts (metas[3]'h3).key with
      | none => exfalso; have : (c.acctOrEmpty (metas[3]'h3).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hc]; rfl
                rw [hSz3Or] at this; exact absurd this (by decide)
      | some a => exact ⟨a, rfl⟩
    obtain ⟨vp1, hvp1⟩ : ∃ vp1 : ChainAcct, c.accts (metas[5]'h5).key = some vp1 := by
      cases hc : c.accts (metas[5]'h5).key with
      | none => exfalso; have : (c.acctOrEmpty (metas[5]'h5).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hc]; rfl
                rw [hSz5Or] at this; exact absurd this (by decide)
      | some a => exact ⟨a, rfl⟩
    have hLt1Sz : lt1.data.size = SPL_TOKEN_SIZE.toNat := by unfold Chain.acctOrEmpty at hSz3Or; rw [hlt1] at hSz3Or; exact hSz3Or
    have hVp1Sz : vp1.data.size = SPL_TOKEN_SIZE.toNat := by unfold Chain.acctOrEmpty at hSz5Or; rw [hvp1] at hSz5Or; exact hSz5Or
    have hLt1Own : lt1.owner = splTokenProgId := by
      have := hInfo3.2.2.2.2.1; unfold Chain.acctOrEmpty at this; rw [hlt1] at this; exact this.symm.trans hO3
    have hVp1Own : vp1.owner = splTokenProgId := by
      have := hInfo5.2.2.2.2.1; unfold Chain.acctOrEmpty at this; rw [hvp1] at this; exact this.symm.trans hO5
    have hC2_3 := commitTx_writable_at_slot c metas signers sPost hWrt3 h3 rfl hnd3
    have hC2_5 := commitTx_writable_at_slot c metas signers sPost hWrt5 h5 rfl hnd5
    let lt2 := readChainAcctFromSlot sPost (metas[3]'h3).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (c.acctOrEmpty (metas[3]'h3).key).executable
    let vp2 := readChainAcctFromSlot sPost (metas[5]'h5).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (c.acctOrEmpty (metas[5]'h5).key).executable
    have hPostTok64 : ∀ (j : Nat) (hj : j < metas.length) (hj35 : j = 3 ∨ j = 5),
        sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) =
          sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) := fun j hj hj35 => by
      have hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false := by
        rcases hj35 with rfl | rfl; exact hnd3; exact hnd5
      have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
      have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; rw [hMax10k] at this; omega)
      have h64 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 64 64 (by rw [hDP]; have := hIj.2.1; rw [hMax10k] at this; omega) rfl
      refine readU64_eq_of_mem_agree (by rw [h64, hDP]; have := hIj.2.1; rw [hMax10k] at this; omega) fun x hx => ?_
      have hLo : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat := by unfold inSpanNat at hx; rw [h64, hDP] at hx; omega
      have hHi : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + (88 + SPL_TOKEN_SIZE.toNat) := by
        unfold inSpanNat at hx; rw [h64, hDP] at hx; have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega
      have ⟨h1', h2'⟩ := hPostNotLeg x (by
        rcases hj35 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hLo, hHi⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hLo, hHi⟩))))
      rw [hFreeSpec.1 x h2', hDebSpec.1 x h1']
    have hPreFeeTok64 : ∀ (j : Nat) (hj : j < metas.length) (hne0 : j ≠ 0) (hne1 : j ≠ 1) (hne2 : j ≠ 2)
        (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
        (hSzTok : (c.acctOrEmpty (metas[j]'hj).key).data.size = SPL_TOKEN_SIZE.toNat),
        sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) =
          sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) := fun j hj hne0 hne1 hne2 hndj hSzTok => by
      have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
      have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; rw [hMax10k] at this; omega)
      have h64 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 64 64 (by rw [hDP]; have := hIj.2.1; rw [hMax10k] at this; omega) rfl
      refine readU64_eq_of_mem_agree (by rw [h64, hDP]; have := hIj.2.1; rw [hMax10k] at this; omega) fun x hx =>
        hPreFeeAgreeNonSettle j hj hndj hne0 hne1 hne2 x ⟨by unfold inSpanNat at hx; rw [h64, hDP] at hx; omega,
          by unfold inSpanNat at hx; rw [h64, hDP] at hx; have : SPL_TOKEN_SIZE.toNat = 165 := rfl; rw [hSzTok]; omega⟩
    have hPre3_64 : byteArrayReadU64 lt1.data 64 = sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) := by
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h3 hnd3 (off := 64) (by rw [hSz3Or]; decide)
      rw [show (Chain.acctOrEmpty c (metas[3]'h3).key) = lt1 from by unfold Chain.acctOrEmpty; rw [hlt1]] at hR
      exact hR.symm
    have hPre5_64 : byteArrayReadU64 vp1.data 64 = sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) := by
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h5 hnd5 (off := 64) (by rw [hSz5Or]; decide)
      rw [show (Chain.acctOrEmpty c (metas[5]'h5).key) = vp1 from by unfold Chain.acctOrEmpty; rw [hvp1]] at hR
      exact hR.symm
    have hLt2Bal : (byteArrayReadU64 lt2.data 64).toNat = (byteArrayReadU64 lt1.data 64).toNat + liqFee.toNat := by
      have hInfo3' := hInfo3.2.1; rw [hSz3Or, hMax10k] at hInfo3'
      have hR2 := readChainAcctFromSlot_readU64 sPost (metas[3]'h3).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
        (c.acctOrEmpty (metas[3]'h3).key).executable 64 (by rw [hDL3Post]; decide) (by omega)
      change byteArrayReadU64 lt2.data 64 = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) at hR2
      rw [hR2, hPostTok64 3 h3 (Or.inl rfl), h35_mid.1, hFee3, u64_add_toNat_noWrap hNoOv3, ← hPre3_64]
    have hVp2Bal : (byteArrayReadU64 vp2.data 64).toNat + liqFee.toNat = (byteArrayReadU64 vp1.data 64).toNat := by
      have hInfo5' := hInfo5.2.1; rw [hSz5Or, hMax10k] at hInfo5'
      have hR2 := readChainAcctFromSlot_readU64 sPost (metas[5]'h5).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
        (c.acctOrEmpty (metas[5]'h5).key).executable 64 (by rw [hDL5Post]; decide) (by omega)
      change byteArrayReadU64 vp2.data 64 = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) at hR2
      have hAmtLe5' : liqFee.toNat ≤ (byteArrayReadU64 vp1.data 64).toNat := by
        rw [← hPre5_64] at hAmtLe5; exact hAmtLe5
      rw [hR2, hPostTok64 5 h5 (Or.inr rfl), h35_mid.2.1, hFee5, u64_sub_toNat_noWrap hAmtLe5, ← hPre5_64]; omega
    exact ⟨lt1, vp1, lt2, vp2, hlt1, hvp1, hC2_3, hC2_5, hLt1Own, hVp1Own, hLt1Sz, hVp1Sz, hLt2Bal, hVp2Bal⟩
  · intro hM0
    have ⟨hMidDC, hMidVB, hMidDL0, hMidHdr0⟩ := hMidDex hM0
    have hPost0 := hPostSlotEq 0 h0 (Or.inl rfl) hnd0
    have hDL0Post : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset)).toNat = DexOff.size.toNat := by
      have hFeeDL0 : sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) =
          sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) := by
        have h80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) ABI.accDataLenOffset 80
          (by have := hInfo0.2.1; rw [hMax10k] at this; omega) rfl
        have hLt01 := accPtr_le_mono_of_valid hv (show 0 ≤ 1 by decide) (by rw [txAccSpecs_length]; exact h1)
        have hLt02 := accPtr_le_mono_of_valid hv (show 0 ≤ 2 by decide) (by rw [txAccSpecs_length]; exact h2)
        have hLt03 := accPtr_le_mono_of_valid hv (show 0 ≤ 3 by decide) (by rw [txAccSpecs_length]; exact h3)
        have hLt35 := accPtr_le_mono_of_valid hv (show 3 ≤ 5 by decide) (by rw [txAccSpecs_length]; exact h5)
        have hD03 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h3 (by decide) hnd0 hnd3
        rw [hOr0, hDexSz'] at hD03
        have h64_3 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) 64 64
          (by rw [hDP3_n]; have := hInfo3.2.1; rw [hMax10k] at this; omega) rfl
        have h64_5 := ptr_add_nat (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) 64 64
          (by rw [hDP5_n]; have := hInfo5.2.1; rw [hMax10k] at this; omega) rfl
        have h72_3 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) ABI.accLamportsOffset 72
          (by have := hInfo3.2.1; rw [hMax10k] at this; omega) rfl
        have h72_5 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) ABI.accLamportsOffset 72
          (by have := hInfo5.2.1; rw [hMax10k] at this; omega) rfl
        refine readU64_eq_of_mem_agree (by rw [h80]; have := hInfo0.2.1; rw [hMax10k] at this; omega) fun x hx => ?_
        have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; rw [h80] at hx; have := hInfo0.1; omega
        have hxHi : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 := by unfold inSpanNat at hx; rw [h80] at hx; omega
        have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by omega
        have hSubFee := hFeeFrame x hxLo
          (fun h => by have := hdV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [dData] at this; rw [hDP0_n] at this; omega)
          (fun h => by have := hdV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [dData] at this; rw [hDP0_n] at this; omega)
          (fun h => by have := hfV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; omega)
          (fun h => by have := hfV.inSpan_sub (by decide) h; unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; omega)
          (fun h => by have := legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h); unfold inSpan at this; dsimp only [fData] at this; rw [hDP2_n] at this; omega)
          (fun _ => ⟨fun h => by unfold inSpan at h; rw [h64_5, hDP5_n] at h; omega,
            fun h => by unfold inSpan at h; rw [h64_3, hDP3_n] at h; omega,
            fun h => by unfold inSpan at h; rw [h72_5] at h; omega,
            fun h => by unfold inSpan at h; rw [h72_3] at h; omega⟩)
        rw [hSubFee, hPreFeeAgreeAll x hxLo, hSetSpec.1 x (fun hr => hr.elim hxSt fun hS => by
          rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt hS with h | h | h
          · unfold inSpan at h; dsimp only [dData] at h; rw [hDP0_n] at h; omega
          · unfold inSpan at h; dsimp only [mData] at h; rw [hDP1_n] at h; omega
          · unfold inSpan at h; dsimp only [fData] at h; rw [hDP2_n] at h; omega),
          hClkAcc x hxLo]
      rw [hPost0.2, hMidDL0, hFeeDL0, hInfo0.2.2.2.2.2.2.1, hOr0, UInt64.toNat_ofNat_of_lt' (by decide)]
    have hPostDex64 : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sPost.readU64 (dData + o) = sMid.readU64 (dData + o) := fun o ho =>
      (readU64_eq_of_memEqRange (hdV.off_noWrap ho (by decide)).2.1 fun x hx =>
        hFreeSpec.1 x (hPostNotLeg x (Or.inr (Or.inl (hdV.inSpan_sub ho hx)))).2).trans
      (readU64_eq_of_memEqRange (hdV.off_noWrap ho (by decide)).2.1 fun x hx =>
        hDebSpec.1 x (hPostNotLeg x (Or.inr (Or.inl (hdV.inSpan_sub ho hx)))).1)
    have hC2D := commitTx_writable_at_slot c metas signers sPost hWrt0 h0 rfl hnd0
    let dAcct2 := readChainAcctFromSlot sPost (metas[0]'h0).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (c.acctOrEmpty (metas[0]'h0).key).executable
    have hD2_64 : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
        byteArrayReadU64 dAcct2.data o.toNat = sPost.readU64 (dData + o) := fun o ho => by
      have hR := readChainAcctFromSlot_readU64 sPost (metas[0]'h0).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
        (c.acctOrEmpty (metas[0]'h0).key).executable o.toNat (by rw [hDL0Post]; exact ho) (by have := hInfo0.2.1; rw [hOr0, hdSz, hMax10k] at *; omega)
      simpa [UInt64.ofNat_toNat] using hR
    refine ⟨dAcct2, hC2D, ?_, ?_⟩
    · unfold acctDexTotalCapital; rw [show DexOff.totalCapital.toNat = (DexOff.totalCapital : UInt64).toNat from rfl,
        hD2_64 DexOff.totalCapital (by decide), hPostDex64 DexOff.totalCapital (by decide), hMidDC]; exact hFeeDC
    · unfold acctDexVaultBalance; rw [show DexOff.vaultBalance.toNat = (DexOff.vaultBalance : UInt64).toNat from rfl,
        hD2_64 DexOff.vaultBalance (by decide), hPostDex64 DexOff.vaultBalance (by decide), hMidVB]; exact hFeeVB

private theorem op12_pre_fee_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h1 : 1 < metas.length)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (mAcct1 vAcct1 : ChainAcct) (hm1 : c.accts (metas[1]'h1).key = some mAcct1)
    (hmLive : isLiveMktAcct df.percProgId mAcct1)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size)
    (hMF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (mode : UInt8) (slotIdxU curSlot rawClose remRaw shortfall freeCap legLock legMm posPnl : UInt64)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat)
    (sClk sSet sPost : SvmState)
    (hAccM1 : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat)
    (hLegSideV : acctLegSide vAcct1 slotIdxU.toNat =
      sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side))
    (hSpCk : StackRoom sClk 3900)
    (hSpSet : StackRoom sSet 3844)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hSetSpec : memEqOutside sSet.mem sClk.mem
      (MemStackOr (SettleRefreshFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU (mode == 0))))
    (hStSet : StackStep sClk sSet 56)
    (hMetaSet : SvmMetaEq sClk sSet)
    (k : Ptr → UInt64 → UInt64 → SolanaM Unit)
    (hPeel : ((do
      let specs := txAccSpecs c metas signers
      let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
      let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
      let lp := Program.legPtrAt fData slotIdxU
      let side := sClk.readU8 (lp + LegOff.side)
      let progId := afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size
      let n := UInt64.ofNat specs.length
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 (accPtr ACC_MEM_LO specs 1)
      let (trailStart, trailCnt) ← if mode == 1 then do
          SolanaM.require (n >= 9) Err.notEnoughAccountKeys
          let lpTmp ← AccountView.nextCursor (accPtr ACC_MEM_LO specs 6)
          let loTmp ← AccountView.nextCursor lpTmp
          let tc := if n > 9 then n - 9 else 0
          let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure (0 : UInt64)
          pure (ts, tc)
        else do
          let tc := if n > 7 then n - 7 else 0
          let ts ← if tc > 0 then AccountView.nextCursor (accPtr ACC_MEM_LO specs 6) else pure (0 : UInt64)
          pure (ts, tc)
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 progId; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1
      storeU64 freshCtx 24 trailStart; storeU64 freshCtx 32 trailCnt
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
        let minMm ← loadU64 mData MktOff.minMm
        let mmBps ← loadU64 mData MktOff.mmBps
        let remEff ← Math.mulDiv64 remRaw adlSide ADL_ONE
        let remMm ← Program.computeMarginWithFloor remEff markP mmBps minMm
        let postAvail := availCap - liqFee
        let postEq ← checkedAdd64 postAvail posPnl
        SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
      k freshCtx availCap liqFee) : SolanaM Unit) sSet = .ok () sPost) :
    ∃ (sPreFee : SvmState) (freshCtx availCap liqFee : UInt64),
      AccMemUnchanged sSet sPreFee ∧ StackRoom sPreFee 3500 ∧ SvmMetaEq sClk sPreFee ∧
      availCap.toNat = freeCap.toNat + legLock.toNat ∧
      (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
      (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat < legMm.toNat) ∧
      (mode = 1 ∨ 0 < shortfall.toNat) ∧
      liqFee.toNat ≤ availCap.toNat ∧
      (let side := acctLegSide vAcct1 slotIdxU.toNat
       let adlSide := if side == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1
       let closeEff := floorMulDiv rawClose.toNat adlSide.toNat ADL_ONE.toNat
       let effNotional := ceilMulDiv closeEff (acctMktMarkPrice mAcct1).toNat POS_SCALE.toNat
       let maxFee := floorMulDiv effNotional (acctMktLiqFeeBps mAcct1).toNat BPS_DEN.toNat
       liqFee.toNat = min maxFee (freeCap.toNat + legLock.toNat)) ∧
      k freshCtx availCap liqFee sPreFee = .ok () sPost := by
  let specs := txAccSpecs c metas signers
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  let lp := Program.legPtrAt fData slotIdxU
  let side := sClk.readU8 (lp + LegOff.side)
  have hStackWrite : ∀ (base off w : UInt64) (sz : Nat),
      base.toNat + sz ≤ STACK_MEM_HI.toNat → off.toNat + w.toNat ≤ sz → 0 < w.toNat →
      ∀ x : UInt64, inSpan (base + off) w x → x.toNat < STACK_MEM_HI.toNat := by
    intro base off w sz hSub hFit _ x hx
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have hAdd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    unfold inSpan at hx; rw [hAdd] at hx; omega
  have hStackStore64 : ∀ (base off v : UInt64) (sz : Nat) (st : SvmState),
      base.toNat + sz ≤ STACK_MEM_HI.toNat → off.toNat + 8 ≤ sz →
      AccMemUnchanged st (st.writeU64 (base + off) v) := by
    intro base off v sz st hSub hFit x hx
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have hNW : (base + off).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    exact mem_writeU64_outside_span st (base + off) x v hNW fun hin => hx (hStackWrite base off 8 sz hSub hFit (by decide) x hin)
  have h8u : (8 : UInt64).toNat = 8 := rfl; have h40u : (40 : UInt64).toNat = 40 := rfl
  have hAlign8  : ((8  : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 8  := by decide
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨mktArr, sM1, hAl1, hPeel⟩
  rw [stackAlloc_ok_iff] at hAl1; rcases hAl1 with ⟨hMAEq, hsM1⟩; rw [hAlign8] at hMAEq
  have hGeSet8 : (8 : UInt64).toNat ≤ sSet.stackSp.toNat := by have := hSpSet.1; omega
  have hMA8 : mktArr.toNat + 8 ≤ STACK_MEM_HI.toNat := by
    rw [hMAEq, u64_sub_toNat_noWrap hGeSet8, h8u]; have := hSpSet.1; have := hSpSet.2; omega
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sM2, hStM, hPeel⟩; rw [storeU64_ok_iff] at hStM
  have hAccM2 : AccMemUnchanged sSet sM2 := fun x hx => by
    rw [hStM]; exact (hStackStore64 mktArr 0 _ 8 sM1 hMA8 (by decide) x hx).trans (by rw [hsM1])
  have hStM2 : StackStep sSet sM2 8 := by
    have hSp : sM2.stackSp = sSet.stackSp - 8 := by rw [hStM, hsM1]; simp only [writeU64_stackSp]; exact hMAEq
    exact ⟨by rw [hSp, u64_sub_toNat_noWrap hGeSet8, h8u]; exact Nat.le_refl _,
           by rw [hSp, u64_sub_toNat_noWrap hGeSet8, h8u]; omega⟩
  have hMetaM2 : SvmMetaEq sSet sM2 := by rw [hStM, hsM1]; exact ⟨rfl, rfl, rfl⟩
  have hSpM2 : StackRoom sM2 3836 := hStM2.room_after (need := 3836) hSpSet
  let progId : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size
  let n : UInt64 := UInt64.ofNat specs.length
  have hTrailElim : ∀ (k0 : Ptr × UInt64 → SolanaM Unit),
      ((do let p ← if mode == 1 then do
               SolanaM.require (n >= 9) Err.notEnoughAccountKeys
               let lpTmp ← AccountView.nextCursor (accPtr ACC_MEM_LO specs 6)
               let loTmp ← AccountView.nextCursor lpTmp
               let tc := if n > 9 then n - 9 else 0
               let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure (0 : UInt64)
               pure (ts, tc)
             else do
               let tc := if n > 7 then n - 7 else 0
               let ts ← if tc > 0 then AccountView.nextCursor (accPtr ACC_MEM_LO specs 6) else pure (0 : UInt64)
               pure (ts, tc)
           k0 p) : SolanaM Unit) sM2 = .ok () sPost →
      ∃ trailStart trailCnt : UInt64, k0 (trailStart, trailCnt) sM2 = .ok () sPost := fun k0 h0 => by
    dsimp only at h0
    rcases ite_sol_cases h0 with ha | hb
    · rcases bind_require_ok ha with ⟨_, ha⟩
      rcases bind_pureM_ok (PureM.nextCursor _) ha with ⟨_, _, ha⟩
      rcases bind_pureM_ok (PureM.nextCursor _) ha with ⟨_, _, ha⟩
      rcases ite_sol_cases ha with hc | hd
      · rcases bind_pureM_ok (PureM.nextCursor _) hc with ⟨ts, _, hc⟩
        rw [bind_ok_iff] at hc; rcases hc with ⟨⟨ts', tc'⟩, _, hP, hk⟩; rw [pure_ok_iff] at hP; cases hP.2; exact ⟨ts', tc', hk⟩
      · rw [bind_ok_iff] at hd; rcases hd with ⟨_, _, hP0, hd⟩; rw [pure_ok_iff] at hP0; cases hP0.2
        rw [bind_ok_iff] at hd; rcases hd with ⟨⟨ts', tc'⟩, _, hP, hk⟩; rw [pure_ok_iff] at hP; cases hP.2; exact ⟨ts', tc', hk⟩
    · rcases ite_sol_cases hb with hc | hd
      · rcases bind_pureM_ok (PureM.nextCursor _) hc with ⟨ts, _, hc⟩
        rw [bind_ok_iff] at hc; rcases hc with ⟨⟨ts', tc'⟩, _, hP, hk⟩; rw [pure_ok_iff] at hP; cases hP.2; exact ⟨ts', tc', hk⟩
      · rw [bind_ok_iff] at hd; rcases hd with ⟨_, _, hP0, hd⟩; rw [pure_ok_iff] at hP0; cases hP0.2
        rw [bind_ok_iff] at hd; rcases hd with ⟨⟨ts', tc'⟩, _, hP, hk⟩; rw [pure_ok_iff] at hP; cases hP.2; exact ⟨ts', tc', hk⟩
  rcases hTrailElim _ hPeel with ⟨trailStart, trailCnt, hPeel⟩
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨freshCtx, sF0, hAl2, hPeel⟩
  rw [stackAlloc_ok_iff] at hAl2; rcases hAl2 with ⟨hFEq, hsF0⟩; rw [hAlign40] at hFEq
  have hGeM2_40 : (40 : UInt64).toNat ≤ sM2.stackSp.toNat := by have := hSpM2.1; omega
  have hF40 : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [hFEq, u64_sub_toNat_noWrap hGeM2_40, h40u]; have := hSpM2.1; have := hSpM2.2; omega
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sF1, hStF0, hPeel⟩; rw [storeU64_ok_iff] at hStF0
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sF2, hStF1, hPeel⟩; rw [storeU64_ok_iff] at hStF1
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sF3, hStF2, hPeel⟩; rw [storeU64_ok_iff] at hStF2
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sF4, hStF3, hPeel⟩; rw [storeU64_ok_iff] at hStF3
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sF5, hStF4, hPeel⟩; rw [storeU64_ok_iff] at hStF4
  have hAccF5 : AccMemUnchanged sM2 sF5 := by
    have ha0 : AccMemUnchanged sM2 sF1 := fun x hx => by rw [hStF0]; exact (hStackStore64 freshCtx 0 progId 40 sF0 hF40 (by decide) x hx).trans (by rw [hsF0])
    have ha1 : AccMemUnchanged sF1 sF2 := by rw [hStF1]; exact hStackStore64 freshCtx 8 mktArr 40 sF1 hF40 (by decide)
    have ha2 : AccMemUnchanged sF2 sF3 := by rw [hStF2]; exact hStackStore64 freshCtx 16 1 40 sF2 hF40 (by decide)
    have ha3 : AccMemUnchanged sF3 sF4 := by rw [hStF3]; exact hStackStore64 freshCtx 24 trailStart 40 sF3 hF40 (by decide)
    have ha4 : AccMemUnchanged sF4 sF5 := by rw [hStF4]; exact hStackStore64 freshCtx 32 trailCnt 40 sF4 hF40 (by decide)
    exact (((ha0.trans ha1).trans ha2).trans ha3).trans ha4
  have hStF5 : StackStep sM2 sF5 40 := by
    have hSp : sF5.stackSp = sM2.stackSp - 40 := by
      rw [hStF4, hStF3, hStF2, hStF1, hStF0, hsF0]; simp only [writeU64_stackSp]; exact hFEq
    exact ⟨by rw [hSp, u64_sub_toNat_noWrap hGeM2_40, h40u]; exact Nat.le_refl _,
           by rw [hSp, u64_sub_toNat_noWrap hGeM2_40, h40u]; omega⟩
  have hMetaF5 : SvmMetaEq sM2 sF5 := by rw [hStF4, hStF3, hStF2, hStF1, hStF0, hsF0]; exact ⟨rfl, rfl, rfl⟩
  have hSpF5 : StackRoom sF5 3796 := hStF5.room_after (need := 3796) hSpM2
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sFr, hFr, hPeel⟩
  have h192 : (MAX_LEGS - 0).toNat * 24 = 192 := by decide
  have ⟨hAccFr, hStFr0⟩ := kernel_checkAllLegsFreshLoop_spec fData freshCtx curSlot 0 false sF5 sFr
    (by rw [h192]; exact hSpF5.mono (by omega)) hFr
  have hStFr : StackStep sF5 sFr 192 := by rw [h192] at hStFr0; exact hStFr0
  have hMetaFr := checkAllLegsFreshLoop_meta fData freshCtx curSlot 0 false sF5 () sFr hFr
  have hSpFr : StackRoom sFr 3604 := hStFr.room_after (need := 3604) hSpF5
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hPeel with ⟨availCap, hAv, hPeel⟩
  have hAvNat : availCap.toNat = freeCap.toNat + legLock.toNat := by
    have := (checkedAdd64_ok_iff _ _ _ _ _).mp hAv; rw [this.2.1]; exact u64_add_toNat_noWrap this.1
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hPeel with ⟨eq, hEqA, hPeel⟩
  have hEqNat : eq.toNat = freeCap.toNat + legLock.toNat + posPnl.toNat := by
    have := (checkedAdd64_ok_iff _ _ _ _ _).mp hEqA; rw [this.2.1, u64_add_toNat_noWrap this.1, hAvNat]
  rcases bind_require_ok hPeel with ⟨hTrigB, hPeel⟩
  have hTrig : 0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hTrigB
    rw [← hEqNat]
    exact hTrigB.elim (fun ha => Or.inl (UInt64.lt_iff_toNat_lt.mp ha))
      (fun hb => Or.inr (UInt64.lt_iff_toNat_lt.mp hb))
  have hTrigAvail : 0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat < legMm.toNat :=
    hTrig.elim Or.inl (fun hb => Or.inr (by omega))
  rcases bind_require_ok hPeel with ⟨hS1aB, hPeel⟩
  have hS1a : mode = 1 ∨ 0 < shortfall.toNat := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hS1aB
    exact hS1aB.elim Or.inl (fun hb => Or.inr (UInt64.lt_iff_toNat_lt.mp hb))
  have hPeel := bind_loadU64_ok hPeel; have hPeel := bind_loadU64_ok hPeel
  let markP := sFr.readU64 (mData + MktOff.markPrice)
  let adlSide := sFr.readU64 (mData + if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨closeEff, sM3, hCE, hPeel⟩
  have hCEs := Math.mulDiv64_ok_spec rawClose adlSide ADL_ONE closeEff sFr sM3 (by have := hSpFr.1; omega) hCE
  have hMetaM3 := mulDiv64_meta _ _ _ _ _ _ hCE
  have hAccM3 : AccMemUnchanged sFr sM3 := fun x hx => hCEs.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpFr.2; omega)))
  have hStM3 : StackStep sFr sM3 8 := StackStep.of_mulDiv (hSpFr.mono (by omega)) hCEs.2.2.1
  have hSpM3 : StackRoom sM3 3596 := hStM3.room_after (need := 3596) hSpFr
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨notional, sM4, hNot, hPeel⟩
  have hNots := Math.mulDiv64Ceil_ok_spec closeEff markP POS_SCALE notional sM3 sM4 (by have := hSpM3.1; omega) hNot
  have hMetaM4 := mulDiv64Ceil_meta _ _ _ _ _ _ hNot
  have hAccM4 : AccMemUnchanged sM3 sM4 := fun x hx => hNots.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpM3.2; omega)))
  have hStM4 : StackStep sM3 sM4 8 := StackStep.of_mulDiv (hSpM3.mono (by omega)) hNots.2.2.1
  have hSpM4 : StackRoom sM4 3588 := hStM4.room_after (need := 3588) hSpM3
  have hPeel := bind_loadU64_ok hPeel
  let liqFeeBps := sM4.readU64 (mData + MktOff.liqFeeBps)
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨maxFee, sM5, hMF_mul, hPeel⟩
  have hMFs := Math.mulDiv64_ok_spec notional liqFeeBps BPS_DEN maxFee sM4 sM5 (by have := hSpM4.1; omega) hMF_mul
  have hMetaM5 := mulDiv64_meta _ _ _ _ _ _ hMF_mul
  have hAccM5 : AccMemUnchanged sM4 sM5 := fun x hx => hMFs.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpM4.2; omega)))
  have hStM5 : StackStep sM4 sM5 8 := StackStep.of_mulDiv (hSpM4.mono (by omega)) hMFs.2.2.1
  have hSpM5 : StackRoom sM5 3580 := hStM5.room_after (need := 3580) hSpM4
  let liqFee := if maxFee < availCap then maxFee else availCap
  have hRemElim : ∀ (k0 : SolanaM Unit),
      ((do if remRaw > 0 then
             let minMm ← loadU64 mData MktOff.minMm
             let mmBps ← loadU64 mData MktOff.mmBps
             let remEff ← Math.mulDiv64 remRaw adlSide ADL_ONE
             let remMm ← Program.computeMarginWithFloor remEff markP mmBps minMm
             let postAvail := availCap - liqFee
             let postEq ← checkedAdd64 postAvail posPnl
             SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
           k0) : SolanaM Unit) sM5 = .ok () sPost →
      ∃ sPreFee : SvmState,
        AccMemUnchanged sM5 sPreFee ∧ StackStep sM5 sPreFee 24 ∧ SvmMetaEq sM5 sPreFee ∧
        k0 sPreFee = .ok () sPost := fun k0 h0 => by
    dsimp only at h0
    rcases ite_sol_cases h0 with ha | hb
    · have ha := bind_loadU64_ok ha; have ha := bind_loadU64_ok ha
      rw [bind_ok_iff] at ha; rcases ha with ⟨remEff, sR1, hRE, ha⟩
      have hREs := Math.mulDiv64_ok_spec remRaw adlSide ADL_ONE remEff sM5 sR1 (by have := hSpM5.1; omega) hRE
      have hAccR1 : AccMemUnchanged sM5 sR1 := fun x hx => hREs.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpM5.2; omega)))
      have hStR1 : StackStep sM5 sR1 8 := StackStep.of_mulDiv (hSpM5.mono (by omega)) hREs.2.2.1
      have hSpR1 : StackRoom sR1 3572 := hStR1.room_after (need := 3572) hSpM5
      rw [bind_ok_iff] at ha; rcases ha with ⟨remMm, sR2, hRM, ha⟩
      have ⟨_, hAccR2, hStR2⟩ := computeMarginWithFloor_spec remEff markP _ _ remMm sR1 sR2 (hSpR1.mono (by omega)) hRM
      rcases bind_pureM_ok (PureM.checkedAdd64 _ _) ha with ⟨_, _, ha⟩
      rcases bind_require_ok ha with ⟨_, ha⟩
      exact ⟨sR2, hAccR1.trans hAccR2, stackStep_mono (hStR1.trans hStR2) (by omega),
        (mulDiv64_meta _ _ _ _ _ _ hRE).trans (computeMarginWithFloor_meta _ _ _ _ _ _ _ hRM), ha⟩
    · exact ⟨sM5, AccMemUnchanged.refl _, StackStep.refl _ _, SvmMetaEq.refl _, hb⟩
  rcases hRemElim _ hPeel with ⟨sPreFee, hRemAcc, hRemSt, hRemMeta, hPeel⟩
  have hAccSetPreFee : AccMemUnchanged sSet sPreFee :=
    (((((hAccM2.trans hAccF5).trans hAccFr).trans hAccM3).trans hAccM4).trans hAccM5).trans hRemAcc
  have hStPreFee : StackRoom sPreFee 3500 := by
    have h1 := ((((((hStSet.trans hStM2).trans hStF5).trans hStFr).trans hStM3).trans hStM4).trans hStM5).trans hRemSt
    exact h1.room_after (need := 3500) (hSpCk.mono (by omega))
  have hMetaPreFee : SvmMetaEq sClk sPreFee :=
    ((((((hMetaSet.trans hMetaM2).trans hMetaF5).trans hMetaFr).trans hMetaM3).trans hMetaM4).trans hMetaM5).trans hRemMeta
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hMktPreEq : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → mktOffOutsideSettle o = true →
      sClk.readU64 (mData + o) = byteArrayReadU64 mAcct1.data o.toNat →
      ∀ (st : SvmState), AccMemUnchanged sSet st → st.readU64 (mData + o) = byteArrayReadU64 mAcct1.data o.toNat := by
    intro o ho hOut hCk st hAcc
    have hEqSet : sSet.readU64 (mData + o) = sClk.readU64 (mData + o) :=
      settleRefresh_mkt_readU64_eq hdV hmV hfV hSlotLt hDM hMF hSetSpec hOut
    have hEqSt : st.readU64 (mData + o) = sSet.readU64 (mData + o) :=
      readU64_eq_of_mem_agree (hmV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx =>
        hAcc x (fun h => by have := hmV.1; have := hmV.inSpan_sub (w := 8) ho ⟨hx.1, by rw [h8n]; exact hx.2⟩; unfold inSpan at this; omega)
    rw [hEqSt, hEqSet, hCk]
  have hMktClkRd : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      sClk.readU64 (mData + o) = byteArrayReadU64 mAcct1.data o.toNat := fun o ho => by
    have hPre := slot_rdU64 (progId := df.percProgId) hB h1 hnd1 hm1 o (by rw [hmLive.2.1]; exact ho)
    have hEq := readU64_eq_of_mem_agree (hmV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx =>
      hClkAcc x (by have := hAccM1; have := hmV.inSpan_sub (w := 8) ho ⟨hx.1, by rw [h8n]; exact hx.2⟩; unfold inSpan at this; omega)
    exact hEq.trans hPre
  have hMarkEq : markP = acctMktMarkPrice mAcct1 :=
    hMktPreEq MktOff.markPrice (by decide) (by decide) (hMktClkRd MktOff.markPrice (by decide)) sFr (hAccM2.trans hAccF5 |>.trans hAccFr)
  have hAdlEq : adlSide = (if side == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1) := by
    dsimp only [adlSide]
    by_cases hSL : (side == SIDE_LONG) = true
    · simp only [hSL, ↓reduceIte]
      exact hMktPreEq MktOff.adlLong (by decide) (by decide) (hMktClkRd MktOff.adlLong (by decide)) sFr (hAccM2.trans hAccF5 |>.trans hAccFr)
    · simp only [hSL, Bool.false_eq_true, ↓reduceIte]
      exact hMktPreEq MktOff.adlShort (by decide) (by decide) (hMktClkRd MktOff.adlShort (by decide)) sFr (hAccM2.trans hAccF5 |>.trans hAccFr)
  have hFeeBpsEq : liqFeeBps = acctMktLiqFeeBps mAcct1 :=
    hMktPreEq MktOff.liqFeeBps (by decide) (by decide) (hMktClkRd MktOff.liqFeeBps (by decide)) sM4
      (((((hAccM2.trans hAccF5).trans hAccFr).trans hAccM3).trans hAccM4))
  have hFeeFormula : liqFee.toNat = min (floorMulDiv (ceilMulDiv (floorMulDiv rawClose.toNat
      (if acctLegSide vAcct1 slotIdxU.toNat == SIDE_LONG then (acctMktAdlLong mAcct1).toNat else (acctMktAdlShort mAcct1).toNat) ADL_ONE.toNat)
      (acctMktMarkPrice mAcct1).toNat POS_SCALE.toNat) (acctMktLiqFeeBps mAcct1).toNat BPS_DEN.toNat) (freeCap.toNat + legLock.toNat) := by
    have hMin : liqFee.toNat = min maxFee.toNat availCap.toNat := u64_min_ite_toNat maxFee availCap
    unfold floorMulDiv ceilMulDiv ceilDiv
    rw [hMin, hAvNat, hMFs.2.1, hNots.2.1, hCEs.2.1, hMarkEq, hFeeBpsEq, hAdlEq, hLegSideV]
    split <;> rfl
  have hFeeFormula' : (let side := acctLegSide vAcct1 slotIdxU.toNat
      let adlSide := if side == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1
      let closeEff := floorMulDiv rawClose.toNat adlSide.toNat ADL_ONE.toNat
      let effNotional := ceilMulDiv closeEff (acctMktMarkPrice mAcct1).toNat POS_SCALE.toNat
      let maxFee := floorMulDiv effNotional (acctMktLiqFeeBps mAcct1).toNat BPS_DEN.toNat
      liqFee.toNat = min maxFee (freeCap.toNat + legLock.toNat)) := by
    dsimp only
    by_cases hs : (acctLegSide vAcct1 slotIdxU.toNat == SIDE_LONG) = true
    · simpa [hs] using hFeeFormula
    · simpa [hs] using hFeeFormula
  have hFeeLe : liqFee.toNat ≤ availCap.toNat := by
    dsimp only [liqFee]; rw [u64_min_ite_toNat]; exact Nat.min_le_right _ _
  exact ⟨sPreFee, freshCtx, availCap, liqFee, hAccSetPreFee, hStPreFee, hMetaPreFee,
    hAvNat, hTrig, hTrigAvail, hS1a, hFeeLe, hFeeFormula', hPeel⟩

private def op12PostPreFeeM
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (mode : UInt8) (slotIdxU curSlot rawClose freeCap legLock shortfall liqFee freshCtx mid : UInt64)
    (side : UInt8) : SolanaM Unit := do
  let specs := txAccSpecs c metas signers
  if liqFee > 0 then do
    let feeFree := if liqFee < freeCap then liqFee else freeCap
    let feeLock := liqFee - feeFree
    if feeFree > 0 then storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.capital (freeCap - feeFree)
    if feeLock > 0 then do
      storeU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU) LegOff.lockedMm (legLock - feeLock)
      Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.totalLockedMm feeLock
    Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.totalCapital liqFee
    Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.vaultBalance liqFee
    let dec ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.decimals
    let bump ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.vaultBump
    CPI.tokenTransferCheckedSigned
      (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 4)
      (accPtr ACC_MEM_LO specs 3) (accPtr ACC_MEM_LO specs 5)
      liqFee dec TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) bump
  if mode == 1 then do
    SolanaM.require (shortfall == 0) PErr.insufficientMargin
    SolanaM.require (UInt64.ofNat specs.length >= 9) Err.notEnoughAccountKeys
    let liqPfl ← AccountView.nextCursor (accPtr ACC_MEM_LO specs 6)
    let liqOwner ← AccountView.nextCursor liqPfl
    Program.requireNonDup liqPfl; Program.requireNonDup liqOwner
    Program.requireSigner liqOwner; Program.requireWritable liqPfl
    Program.requireKeyNe (AccountView.keyPtr (accPtr ACC_MEM_LO specs 2)) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
    Program.checkOwnedMagic liqPfl (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) PflOff.size MAGIC_PORTFOLIO
    let lData := AccountView.dataPtr liqPfl
    Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) (lData + PflOff.dex) PErr.dexMismatch
    Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
    let oiSide ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
      (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
    SolanaM.require (oiSide > 0) PErr.adlHaircutActive
    let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) mid
    let liqLp := Program.legPtrAt lData liqSlot
    let liqSide ← loadU8 liqLp LegOff.side
    SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
    let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) lData liqSlot curSlot false
    Program.creditLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) lData liqSlot side rawClose curSlot
    Program.requirePortfolioIm lData freshCtx curSlot
  else
    if (← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.status) == STATUS_WINDDOWN then
      if side == SIDE_LONG then
        Program.closeSingleLegSide (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong rawClose true
      else
        Program.closeSingleLegSide (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort rawClose true
    else do
      let oiL ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.oiLong
      let oiS ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.oiShort
      let rL ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.rawBasisLong
      let rS ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.rawBasisShort
      let minOi := if oiL < oiS then oiL else oiS
      let oiSide := if side == SIDE_LONG then oiL else oiS
      let rawSide := if side == SIDE_LONG then rL else rS
      let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
      let mut eff := if effProp < minOi then effProp else minOi
      let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
      let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
      if eff < minOi then
        let remOi := minOi - eff
        if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
          eff := minOi
      let oiL' := oiL - eff
      let oiS' := oiS - eff
      SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.oiLong oiL'
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.oiShort oiS'
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.rawBasisLong rL'
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.rawBasisShort rS'
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
  Program.debitLegRaw (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU rawClose curSlot
  Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU

private theorem op12_leg_pre_reads
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (mAcct1 vAcct1 : ChainAcct)
    (hm1 : c.accts (metas[1]'h1).key = some mAcct1) (hv1 : c.accts (metas[2]'h2).key = some vAcct1)
    (hmLive : isLiveMktAcct df.percProgId mAcct1) (hvLive : isLivePflAcct df.percProgId vAcct1)
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (slotIdxU : UInt64) (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat)
    (sClk : SvmState)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hFind : Program.findLegLoop (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      (sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId)) 0 sClk = .ok slotIdxU sClk)
    (hLegMktKey : Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.market)
      PErr.marketMismatch sClk = .ok () sClk) :
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    let lp := Program.legPtrAt fData slotIdxU
    acctLegActive vAcct1 slotIdxU.toNat ≠ 0 ∧
    acctLegMarket vAcct1 slotIdxU.toNat = (metas[1]'h1).key ∧
    acctLegMarketId vAcct1 slotIdxU.toNat = acctMktMarketId mAcct1 ∧
    acctLegSide vAcct1 slotIdxU.toNat = sClk.readU8 (lp + LegOff.side) ∧
    acctLegRawBasis vAcct1 slotIdxU.toNat = sClk.readU64 (lp + LegOff.rawBasis) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hm1]
  have hOr2 : c.acctOrEmpty (metas[2]'h2).key = vAcct1 := by unfold Chain.acctOrEmpty; rw [hv1]
  have hOr1Sz : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by rw [hOr1]; exact hmLive.2.1
  have hOr2Sz : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by rw [hOr2]; exact hvLive.2.1
  have h10k' : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h976 : PflOff.size.toNat = 976 := rfl
  have h144 : PflOff.headerSize.toNat = 144 := rfl
  have h104 : PflOff.legStride.toNat = 104 := rfl
  have hMax : MAX_LEGS.toNat = 8 := rfl
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hInfo1.2.1; rw [hOr1Sz, h10k'] at this; omega)
  have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hInfo2.2.1; rw [hOr2Sz, h10k'] at this; omega)
  have hM1Lo := hmV.1; have hF2Lo := hfV.1
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hLpNat := legPtrAt_toNat hfV hSlotLt
  have hActCk := (findLegLoop_found_active (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) _ 0 hFind hSlotLt).2.1
  have ⟨hLegActPre, hLegMktPre⟩ := slot_leg_active_and_market (mKey := (metas[1]'h1).key) hB h2 hnd2 hv1 hvLive.2.1 hfV hSlotLt
    (by have hLp0 : (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.active).toNat =
            (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU).toNat := by rw [show LegOff.active = 0 from rfl, u64_add_0]
        change sPre.mem _ ≠ 0
        rw [← hClkAcc _ (by rw [show LegOff.active = 0 from rfl, u64_add_0]; rw [hLpNat, hDP2]; exact Nat.le_trans hInfo2.1 (by omega))]
        exact hActCk)
    (by have hK1 : readPubkey sClk (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) = (metas[1]'h1).key := by
          have hK := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) ABI.accKeyOffset 8
            (by have h := hInfo1.2.1; rw [h10k'] at h; omega) rfl
          rw [← hInfo1.2.2.2.1]
          exact readPubkey_eq_of_mem_agree (by unfold AccountView.keyPtr; rw [hK]; have := hInfo1.2.1; rw [hOr1Sz, h10k'] at this; omega)
            fun x hx => hClkAcc x (by unfold inSpanNat AccountView.keyPtr at hx; rw [hK] at hx; have := hInfo1.1; omega)
        have hLpM := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
        have hEqM := ((prog_requireKeyEq_ok_iff _ _ _ sClk sClk).mp hLegMktKey).1
        have hRdL : readPubkey sPre (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.market) =
            readPubkey sClk (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.market) :=
          readPubkey_eq_of_mem_agree hLpM fun x hx =>
            (hClkAcc x (by have hIn := hLpV.inSpan_sub (off := LegOff.market) (w := 32) (by decide) ⟨hx.1, by have : (32 : UInt64).toNat = 32 := rfl; exact hx.2⟩
                           have := hLpV.1; unfold inSpan at hIn; omega)).symm
        rw [hRdL, ← hEqM, hK1])
  have hLegMidPre : acctLegMarketId vAcct1 slotIdxU.toNat = acctMktMarketId mAcct1 := by
    have hMidCk := (findLegLoop_found_active (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) _ 0 hFind hSlotLt).2.2
    have hRdL : ∀ (o : UInt64), o.toNat + 8 ≤ PflOff.legStride.toNat →
        sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + o) =
          sPre.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + o) := fun o ho =>
      readU64_eq_of_mem_agree (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx =>
        hClkAcc x (by have := hLpV.inSpan_sub (off := o) (w := 8) ho ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; exact hx.2⟩; unfold inSpan at this; omega)
    have hRdM : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) =
        sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) :=
      readU64_eq_of_mem_agree (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        hClkAcc x (by have := hmV.inSpan_sub (off := MktOff.marketId) (w := 8) (by decide) ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; exact hx.2⟩; unfold inSpan at this; omega)
    rw [hRdL LegOff.marketId (by decide), hRdM] at hMidCk
    have hMS := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.marketId.toNat) (by rw [hOr1Sz]; decide)
    rw [hOr1, UInt64.ofNat_toNat] at hMS
    have hOffEq : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.marketId =
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + UInt64.ofNat (legOffNat slotIdxU.toNat + LegOff.marketId.toNat) := by
      apply UInt64.toNat_inj.mp
      have h8 : LegOff.marketId.toNat = 8 := rfl
      have hLegOff : legOffNat slotIdxU.toNat = 144 + slotIdxU.toNat * 104 := rfl
      rw [u64_add_toNat_noWrap (by have := hLpV.2; omega), u64_add_ofNat_toNat_noWrap (by have := hfV.2; omega), hLpNat, hLegOff, h8]; omega
    have hMId8 : LegOff.marketId.toNat = 8 := rfl
    have hPS := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h2 hnd2
      (off := legOffNat slotIdxU.toNat + LegOff.marketId.toNat) (by rw [hOr2Sz, h976]; have : legOffNat slotIdxU.toNat = 144 + slotIdxU.toNat * 104 := rfl; omega)
    rw [hOr2] at hPS
    unfold acctLegMarketId acctMktMarketId; rw [← hPS, ← hMS, ← hOffEq]; exact hMidCk
  have hLegPreRd :
      acctLegSide vAcct1 slotIdxU.toNat = sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side) ∧
      acctLegRawBasis vAcct1 slotIdxU.toNat = sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) := by
    have hSd1 : LegOff.side.toNat = 1 := rfl
    have hRb48 : LegOff.rawBasis.toNat = 48 := rfl
    have hOffEq : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat →
        Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + o =
          AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + UInt64.ofNat (legOffNat slotIdxU.toNat + o.toNat) := fun o ho => by
      apply UInt64.toNat_inj.mp
      have hLegOff : legOffNat slotIdxU.toNat = 144 + slotIdxU.toNat * 104 := rfl
      rw [u64_add_toNat_noWrap (by have := hLpV.2; omega), u64_add_ofNat_toNat_noWrap (by have := hfV.2; omega), hLpNat, hLegOff]; omega
    have hSideS : acctLegSide vAcct1 slotIdxU.toNat = sPre.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side) := by
      have hPS := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h2 hnd2
        (off := legOffNat slotIdxU.toNat + LegOff.side.toNat) (by rw [hOr2Sz, h976]; have : legOffNat slotIdxU.toNat = 144 + slotIdxU.toNat * 104 := rfl; omega)
      rw [hOr2] at hPS; unfold acctLegSide; rw [← hPS, hOffEq LegOff.side (by decide)]
    have hRawS : acctLegRawBasis vAcct1 slotIdxU.toNat = sPre.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) := by
      have hPS := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h2 hnd2
        (off := legOffNat slotIdxU.toNat + LegOff.rawBasis.toNat) (by rw [hOr2Sz, h976]; have : legOffNat slotIdxU.toNat = 144 + slotIdxU.toNat * 104 := rfl; omega)
      rw [hOr2] at hPS; unfold acctLegRawBasis; rw [← hPS, hOffEq LegOff.rawBasis (by decide)]
    have hSideEq : sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side) =
        sPre.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side) :=
      hClkAcc _ (by have := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1; omega)
    have hRawEq : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) =
        sPre.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) :=
      readU64_eq_of_mem_agree (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        hClkAcc x (by have := (hLpV.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).1; unfold inSpanNat at hx; omega)
    exact ⟨hSideS.trans hSideEq.symm, hRawS.trans hRawEq.symm⟩
  exact ⟨hLegActPre, hLegMktPre, hLegMidPre, hLegPreRd.1, hLegPreRd.2⟩

private theorem op12_after_pre_fee_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length) (h6 : 6 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hWrt0 : metaIsWritable metas (metas[0]'h0).key = true)
    (hWrt2 : metaIsWritable metas (metas[2]'h2).key = true)
    (dAcct1 mAcct1 vAcct1 : ChainAcct)
    (hd1 : c.accts (metas[0]'h0).key = some dAcct1)
    (hm1 : c.accts (metas[1]'h1).key = some mAcct1)
    (hv1 : c.accts (metas[2]'h2).key = some vAcct1)
    (hdSz : dAcct1.data.size = DexOff.size.toNat)
    (hmSz : mAcct1.data.size = MktOff.size.toNat)
    (hvSz : vAcct1.data.size = PflOff.size.toNat)
    (hNe35Key : (metas[3]'h3).key ≠ (metas[5]'h5).key)
    (hTokKey6 : accKey (serializeTx c metas signers ix df.percProgId)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId)
    (mode : UInt8) (hMode01 : mode = 0 ∨ mode = 1)
    (slotIdxU curSlot rawB rawClose shortfall freeCap legLock liqFee freshCtx : UInt64)
    (side : UInt8)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat) (hLeRaw : rawClose.toNat ≤ rawB.toNat)
    (sClk sSet sPreFee sPost : SvmState)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hSpCk : StackRoom sClk 3900)
    (hSpPreFee : StackRoom sPreFee 3500)
    (hMetaPreFee : SvmMetaEq (serializeTx c metas signers ix df.percProgId) sPreFee)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hAccSetPreFee : AccMemUnchanged sSet sPreFee)
    (hSet : Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU curSlot (mode == 0) sClk = .ok shortfall sSet)
    (hSetSpec1 : memEqOutside sSet.mem sClk.mem
      (MemStackOr (SettleRefreshFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU (mode == 0))))
    (hFeeLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (hRawEqV1 : acctLegRawBasis vAcct1 slotIdxU.toNat = rawB)
    (hRawClkEq : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) = rawB)
    (hFreeSetEq : freeCap = sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital))
    (hLockSetEq : legLock = sSet.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.lockedMm))
    (hPostPreFee : op12PostPreFeeM c metas signers ix mode slotIdxU curSlot rawClose freeCap legLock shortfall liqFee freshCtx
      (sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId)) side sPreFee = .ok () sPost) :
    let cPost := commitTx c metas signers sPost
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    ∃ vAcct2 : ChainAcct,
      (mode = 1 → shortfall = 0) ∧
      cPost.accts (metas[2]'h2).key = some vAcct2 ∧
      acctPflTotalCap vAcct2 + liqFee.toNat =
        (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (acctLegRawBasis vAcct2 slotIdxU.toNat).toNat =
        (if rawClose.toNat = (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat then 0
         else (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat - rawClose.toNat) ∧
      (0 < liqFee.toNat →
        ∃ lt1 vp1 lt2 vp2 : ChainAcct,
          c.accts (metas[3]'h3).key = some lt1 ∧ c.accts (metas[5]'h5).key = some vp1 ∧
          cPost.accts (metas[3]'h3).key = some lt2 ∧ cPost.accts (metas[5]'h5).key = some vp2 ∧
          lt1.owner = splTokenProgId ∧ vp1.owner = splTokenProgId ∧
          lt1.data.size = SPL_TOKEN_SIZE.toNat ∧ vp1.data.size = SPL_TOKEN_SIZE.toNat ∧
          (byteArrayReadU64 lt2.data 64).toNat = (byteArrayReadU64 lt1.data 64).toNat + liqFee.toNat ∧
          (byteArrayReadU64 vp2.data 64).toNat + liqFee.toNat = (byteArrayReadU64 vp1.data 64).toNat) ∧
      (mode = 0 →
        ∃ dAcct2 : ChainAcct,
          cPost.accts (metas[0]'h0).key = some dAcct2 ∧
          (acctDexTotalCapital dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.totalCapital)).toNat ∧
          (acctDexVaultBalance dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.vaultBalance)).toNat) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
  let lp := Program.legPtrAt fData slotIdxU
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hd1]; exact hdSz
  have hOr1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hm1]; exact hmSz
  have hOr2 : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hv1]; exact hvSz
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hNW_F := fun o ho => (hfV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hNW_L := fun o ho => (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
  have hMax10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPreFeeAgreeAll : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      sPreFee.mem x = sSet.mem x := fun x hx =>
    hAccSetPreFee x (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx)))
  have hPreFeeAgreeNonSettle : ∀ (j : Nat) (hj : j < metas.length)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 0 → j ≠ 1 → j ≠ 2 →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x → sPreFee.mem x = sPre.mem x := by
    intro j hj hndj hne0 hne1 hne2 x hx
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hD0 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 hj hne0.symm hnd0 hndj
    have hD1' := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 hj hne1.symm hnd1 hndj
    have hD2' := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 hj hne2.symm hnd2 hndj
    have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have h := hInfo0.2.1; rw [hMax10k] at h; omega)
    have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have h := hInfo1.2.1; rw [hMax10k] at h; omega)
    have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have h := hInfo2.2.1; rw [hMax10k] at h; omega)
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hIj.1; unfold inSpanNat at hx; omega
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h =>
      Nat.not_le_of_gt h (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hxLo)
    rw [hPreFeeAgreeAll x hxLo, hSetSpec1 x (fun h => h.elim hxSt fun hS => by
      rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt hS with h | h | h
      · unfold inSpan at h; unfold inSpanNat at hx; rw [hOr0] at hD0; rw [hDP0] at h; omega
      · unfold inSpan at h; unfold inSpanNat at hx; rw [hOr1] at hD1'; rw [hDP1] at h; omega
      · unfold inSpan at h; unfold inSpanNat at hx; rw [hOr2] at hD2'; rw [hDP2] at h; omega),
      hClkAcc x hxLo]
  have hFreePre : freeCap = sPreFee.readU64 (fData + PflOff.capital) := by
    rw [hFreeSetEq]
    have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hInfo2.2.1; rw [hMax10k] at this; omega)
    exact (readU64_eq_of_mem_agree (hNW_F PflOff.capital (by decide)) fun x hx =>
      hPreFeeAgreeAll x (by have := hInfo2.1; have := hfV.inSpan_sub (w := 8) (by decide) ⟨hx.1, by rw [h8n]; exact hx.2⟩; unfold inSpan at this; omega)).symm
  have hLockPre : legLock = sPreFee.readU64 (lp + LegOff.lockedMm) := by
    rw [hLockSetEq]
    have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hInfo2.2.1; rw [hMax10k] at this; omega)
    exact (readU64_eq_of_mem_agree (hNW_L LegOff.lockedMm (by decide)) fun x hx =>
      hPreFeeAgreeAll x (by have := hInfo2.1; have := legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (w := 8) (by decide) ⟨hx.1, by rw [h8n]; exact hx.2⟩); unfold inSpan at this; omega)).symm
  unfold op12PostPreFeeM at hPostPreFee
  rcases op12_fee_blk_step df c metas signers ix hB h0 h2 h3 h5 h6 hnd0 hnd2 hnd3 hnd5 hnd6
      hOr0 hOr2 hNe35Key hTokKey6 slotIdxU freeCap legLock liqFee hSlotLt sSet sPreFee sPost
      hSpPreFee hMetaPreFee hPreFeeAgreeAll hPreFeeAgreeNonSettle hFreePre hLockPre hFeeLe _ hPostPreFee with
    ⟨sFee, hSpFee, hFeeCapEq, hFeeDC, hFeeVB, hFeeFrame, hFeeSpl, hTail⟩
  rcases op12_tail_step df c metas signers ix hB h0 h1 h2 h3 h5 h6 hnd0 hnd1 hnd2 hnd3 hnd5 hnd6
      hOr0 hOr1 hOr2 mode hMode01 slotIdxU curSlot rawB rawClose shortfall liqFee freshCtx side hSlotLt
      sClk sSet sPreFee sFee sPost (hSpCk.mono (by omega)) hClkAcc hSet hPreFeeAgreeAll hSpFee hFeeFrame hFeeSpl hRawClkEq hTail with
    ⟨sMid, hMidCapEq, hMidRaw, hMidDex, hMidSpl, hMidHdr2, hMidDL2, hSpMid, hMidSf, hTail⟩
  rcases op12_post_commit_step df c metas signers ix hB h0 h1 h2 h3 h5 hnd0 hnd1 hnd2 hnd3 hnd5
      hWrt0 hWrt2 dAcct1 mAcct1 vAcct1 hd1 hm1 hv1 hdSz hmSz hvSz
      mode slotIdxU curSlot rawB rawClose shortfall liqFee hSlotLt hLeRaw
      sClk sSet sPreFee sFee sMid sPost (hSpCk.mono (by omega)) hClkAcc hSet hPreFeeAgreeAll
      hPreFeeAgreeNonSettle hFeeCapEq hFeeDC hFeeVB hFeeFrame hFeeSpl hRawEqV1
      hMidCapEq hMidRaw hMidDex hMidSpl hMidHdr2 hMidDL2 hSpMid hTail with
    ⟨vAcct2, hC2V, hV2Cap, hV2Raw, hTokPost, hDexPost⟩
  exact ⟨vAcct2, hMidSf, hC2V, hV2Cap, hV2Raw, hTokPost, hDexPost⟩

private def op12FromSettleM (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (mode : UInt8) (reqQty slotIdxU curSlot : UInt64) (sClk : SvmState) : SolanaM Unit := do
  let specs := txAccSpecs c metas signers
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  let lp := Program.legPtrAt fData slotIdxU
  let rawB := sClk.readU64 (lp + LegOff.rawBasis)
  let side := sClk.readU8 (lp + LegOff.side)
  let shortfall ← Program.settleAndRefreshLeg dData mData fData slotIdxU curSlot (mode == 0)
  let freeCap ← loadU64 fData PflOff.capital
  let legLock ← loadU64 lp LegOff.lockedMm
  let legMm ← loadU64 lp LegOff.cachedMm
  let posPnl ← loadU64 lp LegOff.posPnl
  let rawClose := if (decide (shortfall > 0) || freeCap == 0 && legLock == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) = true then rawB else reqQty
  let remRaw := rawB - rawClose
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 (accPtr ACC_MEM_LO specs 1)
  let n := UInt64.ofNat specs.length
  let (trailStart, trailCnt) ← if mode == 1 then do
      SolanaM.require (n >= 9) Err.notEnoughAccountKeys
      let lpTmp ← AccountView.nextCursor (accPtr ACC_MEM_LO specs 6)
      let loTmp ← AccountView.nextCursor lpTmp
      let tc := if n > 9 then n - 9 else 0
      let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure (0 : UInt64)
      pure (ts, tc)
    else do
      let tc := if n > 7 then n - 7 else 0
      let ts ← if tc > 0 then AccountView.nextCursor (accPtr ACC_MEM_LO specs 6) else pure (0 : UInt64)
      pure (ts, tc)
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size)
  storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1
  storeU64 freshCtx 24 trailStart; storeU64 freshCtx 32 trailCnt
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
    let minMm ← loadU64 mData MktOff.minMm
    let mmBps ← loadU64 mData MktOff.mmBps
    let remEff ← Math.mulDiv64 remRaw adlSide ADL_ONE
    let remMm ← Program.computeMarginWithFloor remEff markP mmBps minMm
    let postAvail := availCap - liqFee
    let postEq ← checkedAdd64 postAvail posPnl
    SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
  op12PostPreFeeM c metas signers ix mode slotIdxU curSlot rawClose freeCap legLock shortfall liqFee freshCtx
    (sClk.readU64 (mData + MktOff.marketId)) side

private theorem op12_rawClose_nat_aux (shortfall freeCap legLock reqQty rawB : UInt64) :
    (if (decide (shortfall > 0) || freeCap == 0 && legLock == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) = true
     then rawB else reqQty).toNat =
    (if 0 < shortfall.toNat ∨ (freeCap.toNat = 0 ∧ legLock.toNat = 0) ∨ reqQty.toNat = 0 ∨ rawB.toNat ≤ reqQty.toNat
     then rawB.toNat else reqQty.toNat) := by
  have hCondIff : (decide (shortfall > 0) || freeCap == 0 && legLock == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) = true ↔
      (0 < shortfall.toNat ∨ (freeCap.toNat = 0 ∧ legLock.toNat = 0) ∨ reqQty.toNat = 0 ∨ rawB.toNat ≤ reqQty.toNat) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro (((h1 | ⟨h2a, h2b⟩) | h3) | h4)
      · exact Or.inl (UInt64.lt_iff_toNat_lt.mp h1)
      · exact Or.inr (Or.inl ⟨congrArg UInt64.toNat h2a, congrArg UInt64.toNat h2b⟩)
      · exact Or.inr (Or.inr (Or.inl (congrArg UInt64.toNat h3)))
      · exact Or.inr (Or.inr (Or.inr (UInt64.le_iff_toNat_le.mp h4)))
    · rintro (h1 | ⟨h2a, h2b⟩ | h3 | h4)
      · exact Or.inl (Or.inl (Or.inl (UInt64.lt_iff_toNat_lt.mpr h1)))
      · exact Or.inl (Or.inl (Or.inr ⟨UInt64.toNat_inj.mp h2a, UInt64.toNat_inj.mp h2b⟩))
      · exact Or.inl (Or.inr (UInt64.toNat_inj.mp h3))
      · exact Or.inr (UInt64.le_iff_toNat_le.mpr h4)
  split
  · next hT => rw [ite_eq_left (hCondIff.mp hT)]
  · next hF => rw [ite_eq_right (fun h => hF (hCondIff.mpr h))]

private def op12AfterSettleM (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (mode : UInt8) (slotIdxU curSlot rawClose remRaw shortfall freeCap legLock legMm posPnl mktId : UInt64)
    (side : UInt8) : SolanaM Unit := do
  let specs := txAccSpecs c metas signers
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 (accPtr ACC_MEM_LO specs 1)
  let n := UInt64.ofNat specs.length
  let (trailStart, trailCnt) ← if mode == 1 then do
      SolanaM.require (n >= 9) Err.notEnoughAccountKeys
      let lpTmp ← AccountView.nextCursor (accPtr ACC_MEM_LO specs 6)
      let loTmp ← AccountView.nextCursor lpTmp
      let tc := if n > 9 then n - 9 else 0
      let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure (0 : UInt64)
      pure (ts, tc)
    else do
      let tc := if n > 7 then n - 7 else 0
      let ts ← if tc > 0 then AccountView.nextCursor (accPtr ACC_MEM_LO specs 6) else pure (0 : UInt64)
      pure (ts, tc)
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size)
  storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1
  storeU64 freshCtx 24 trailStart; storeU64 freshCtx 32 trailCnt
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
    let minMm ← loadU64 mData MktOff.minMm
    let mmBps ← loadU64 mData MktOff.mmBps
    let remEff ← Math.mulDiv64 remRaw adlSide ADL_ONE
    let remMm ← Program.computeMarginWithFloor remEff markP mmBps minMm
    let postAvail := availCap - liqFee
    let postEq ← checkedAdd64 postAvail posPnl
    SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
  op12PostPreFeeM c metas signers ix mode slotIdxU curSlot rawClose freeCap legLock shortfall liqFee freshCtx
    mktId side

private theorem op12_only_settle_step
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (mode : UInt8) (reqQty slotIdxU curSlot : UInt64)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat) (sClk sPost : SvmState)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size)
    (hDF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hMF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hSpCk : StackRoom sClk 3900)
    (hRawPos : 0 < (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis)).toNat)
    (hFromSettle : op12FromSettleM c metas signers ix mode reqQty slotIdxU curSlot sClk sClk = .ok () sPost) :
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    let lp := Program.legPtrAt fData slotIdxU
    ∃ (sSet : SvmState) (shortfall freeCap legLock legMm posPnl rawClose : UInt64),
      Program.settleAndRefreshLeg dData mData fData slotIdxU curSlot (mode == 0) sClk = .ok shortfall sSet ∧
      memEqOutside sSet.mem sClk.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdxU (mode == 0))) ∧
      StackStep sClk sSet 56 ∧
      StackRoom sSet 3844 ∧
      SvmMetaEq sClk sSet ∧
      freeCap = sSet.readU64 (fData + PflOff.capital) ∧
      legLock = sSet.readU64 (lp + LegOff.lockedMm) ∧
      legMm = sSet.readU64 (lp + LegOff.cachedMm) ∧
      posPnl = sSet.readU64 (lp + LegOff.posPnl) ∧
      rawClose.toNat =
        (if 0 < shortfall.toNat ∨ (freeCap.toNat = 0 ∧ legLock.toNat = 0) ∨
            reqQty.toNat = 0 ∨ (sClk.readU64 (lp + LegOff.rawBasis)).toNat ≤ reqQty.toNat
         then (sClk.readU64 (lp + LegOff.rawBasis)).toNat else reqQty.toNat) ∧
      0 < rawClose.toNat ∧ rawClose.toNat ≤ (sClk.readU64 (lp + LegOff.rawBasis)).toNat ∧
      op12AfterSettleM c metas signers ix mode slotIdxU curSlot rawClose
        (sClk.readU64 (lp + LegOff.rawBasis) - rawClose) shortfall freeCap legLock legMm posPnl
        (sClk.readU64 (mData + MktOff.marketId)) (sClk.readU8 (lp + LegOff.side)) sSet = .ok () sPost := by
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
  let lp := Program.legPtrAt fData slotIdxU
  unfold op12FromSettleM at hFromSettle
  rw [bind_ok_iff] at hFromSettle; rcases hFromSettle with ⟨shortfall, sSet, hSet, hPeel⟩
  have hSetSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdxU curSlot shortfall (mode == 0)
    sClk sSet hdV hmV hfV hSlotLt hDM hDF hMF (hSpCk.mono (by omega)) hSet
  have hMetaSet := settleAndRefreshLeg_meta dData mData fData slotIdxU curSlot (mode == 0) sClk shortfall sSet hSet
  have hSpSet : StackRoom sSet 3844 := hSetSpec.2.1.room_after (need := 3844) hSpCk
  have hPeel := bind_loadU64_ok hPeel
  have hPeel := bind_loadU64_ok hPeel
  have hPeel := bind_loadU64_ok hPeel
  have hPeel := bind_loadU64_ok hPeel
  let freeCap := sSet.readU64 (fData + PflOff.capital)
  let legLock := sSet.readU64 (lp + LegOff.lockedMm)
  let legMm   := sSet.readU64 (lp + LegOff.cachedMm)
  let posPnl  := sSet.readU64 (lp + LegOff.posPnl)
  let rawB    := sClk.readU64 (lp + LegOff.rawBasis)
  let rawClose := if (decide (shortfall > 0) || freeCap == 0 && legLock == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) = true then rawB else reqQty
  have hRawCloseNat : rawClose.toNat =
      (if 0 < shortfall.toNat ∨ (freeCap.toNat = 0 ∧ legLock.toNat = 0) ∨ reqQty.toNat = 0 ∨ rawB.toNat ≤ reqQty.toNat
       then rawB.toNat else reqQty.toNat) :=
    op12_rawClose_nat_aux shortfall freeCap legLock reqQty rawB
  have hRawClosePos : 0 < rawClose.toNat ∧ rawClose.toNat ≤ rawB.toNat := by
    rw [hRawCloseNat]; split
    · exact ⟨hRawPos, Nat.le_refl _⟩
    · next hF =>
      have hReqNz : reqQty.toNat ≠ 0 := fun h => hF (Or.inr (Or.inr (Or.inl h)))
      have hReqLt : reqQty.toNat < rawB.toNat := Nat.lt_of_not_ge fun h => hF (Or.inr (Or.inr (Or.inr h)))
      exact ⟨Nat.pos_of_ne_zero hReqNz, Nat.le_of_lt hReqLt⟩
  exact ⟨sSet, shortfall, freeCap, legLock, legMm, posPnl, rawClose,
    hSet, hSetSpec.1, hSetSpec.2.1, hSpSet, hMetaSet, rfl, rfl, rfl, rfl,
    hRawCloseNat, hRawClosePos.1, hRawClosePos.2, hPeel⟩

private theorem op12_settle_to_pre_fee_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h1 : 1 < metas.length)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (mAcct1 vAcct1 : ChainAcct)
    (hm1 : c.accts (metas[1]'h1).key = some mAcct1)
    (hmLive : isLiveMktAcct df.percProgId mAcct1)
    (mode : UInt8) (reqQty slotIdxU curSlot : UInt64)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat) (sClk sPost : SvmState)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size)
    (hDF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hMF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hAccM1 : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat)
    (hSpCk : StackRoom sClk 3900)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hRawPos : 0 < (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis)).toNat)
    (hLegSidePre : acctLegSide vAcct1 slotIdxU.toNat =
      sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side))
    (hFromSettle : op12FromSettleM c metas signers ix mode reqQty slotIdxU curSlot sClk sClk = .ok () sPost) :
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    let lp := Program.legPtrAt fData slotIdxU
    ∃ (sSet sPreFee : SvmState)
      (shortfall freeCap legLock legMm posPnl rawClose freshCtx liqFee : UInt64),
      Program.settleAndRefreshLeg dData mData fData slotIdxU curSlot (mode == 0) sClk = .ok shortfall sSet ∧
      memEqOutside sSet.mem sClk.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdxU (mode == 0))) ∧
      AccMemUnchanged sSet sPreFee ∧
      StackRoom sPreFee 3500 ∧
      SvmMetaEq sClk sPreFee ∧
      freeCap = sSet.readU64 (fData + PflOff.capital) ∧
      legLock = sSet.readU64 (lp + LegOff.lockedMm) ∧
      legMm = sSet.readU64 (lp + LegOff.cachedMm) ∧
      posPnl = sSet.readU64 (lp + LegOff.posPnl) ∧
      (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
      (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat < legMm.toNat) ∧
      (mode = 0 → 0 < shortfall.toNat) ∧
      liqFee.toNat ≤ freeCap.toNat + legLock.toNat ∧
      rawClose.toNat =
        (if 0 < shortfall.toNat ∨ (freeCap.toNat = 0 ∧ legLock.toNat = 0) ∨
            reqQty.toNat = 0 ∨ (sClk.readU64 (lp + LegOff.rawBasis)).toNat ≤ reqQty.toNat
         then (sClk.readU64 (lp + LegOff.rawBasis)).toNat else reqQty.toNat) ∧
      0 < rawClose.toNat ∧ rawClose.toNat ≤ (sClk.readU64 (lp + LegOff.rawBasis)).toNat ∧
      (let side := acctLegSide vAcct1 slotIdxU.toNat
       let adlSide := if side == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1
       let closeEff := floorMulDiv rawClose.toNat adlSide.toNat ADL_ONE.toNat
       let effNotional := ceilMulDiv closeEff (acctMktMarkPrice mAcct1).toNat POS_SCALE.toNat
       let maxFee := floorMulDiv effNotional (acctMktLiqFeeBps mAcct1).toNat BPS_DEN.toNat
       liqFee.toNat = min maxFee (freeCap.toNat + legLock.toNat)) ∧
      op12PostPreFeeM c metas signers ix mode slotIdxU curSlot rawClose freeCap legLock shortfall liqFee freshCtx
        (sClk.readU64 (mData + MktOff.marketId)) (sClk.readU8 (lp + LegOff.side)) sPreFee = .ok () sPost := by
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
  let lp := Program.legPtrAt fData slotIdxU
  obtain ⟨sSet, shortfall, freeCap, legLock, legMm, posPnl, rawClose,
      hSet, hSetMem, hStSet, hSpSet, hMetaSet, hFC, hLL, hLM, hPP, hRawCloseNat, hRawClosePos1, hRawClosePos2, hPeel⟩ :=
    op12_only_settle_step c metas signers ix mode reqQty slotIdxU curSlot hSlotLt sClk sPost
      hdV hmV hfV hDM hDF hMF hSpCk hRawPos hFromSettle
  unfold op12AfterSettleM at hPeel
  have ⟨sPreFee, freshCtx, availCap, liqFee, hAccSetPreFee, hStPreFee, hMetaPreFee,
      hAvNat, hTrig, hTrigAvail, hS1a, hFeeLeCap, hFeeFormula', hPeel⟩ :=
    op12_pre_fee_step df c metas signers ix hB h1 hnd1 mAcct1 vAcct1 hm1 hmLive
      hdV hmV hfV hDM hMF mode slotIdxU curSlot rawClose (sClk.readU64 (lp + LegOff.rawBasis) - rawClose)
      shortfall freeCap legLock legMm posPnl
      hSlotLt sClk sSet sPost hAccM1 hLegSidePre hSpCk hSpSet hClkAcc hSetMem hStSet hMetaSet
      (fun freshCtx _availCap liqFee =>
        op12PostPreFeeM c metas signers ix mode slotIdxU curSlot rawClose freeCap legLock shortfall liqFee freshCtx
          (sClk.readU64 (mData + MktOff.marketId)) (sClk.readU8 (lp + LegOff.side)))
      hPeel
  have hFeeLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat := by rw [← hAvNat]; exact hFeeLeCap
  have hMode0Pos : mode = 0 → 0 < shortfall.toNat :=
    fun hm => hS1a.elim (fun h1'' => absurd (hm.symm.trans h1'') (by decide)) (fun hPos => hPos)
  exact ⟨sSet, sPreFee, shortfall, freeCap, legLock, legMm, posPnl, rawClose, freshCtx, liqFee,
    hSet, hSetMem, hAccSetPreFee, hStPreFee, hMetaPreFee, hFC, hLL, hLM, hPP,
    hTrig, hTrigAvail, hMode0Pos, hFeeLe, hRawCloseNat, hRawClosePos1, hRawClosePos2, hFeeFormula', hPeel⟩

private theorem op12_from_settle_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length) (h6 : 6 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hWrt0 : metaIsWritable metas (metas[0]'h0).key = true)
    (hWrt2 : metaIsWritable metas (metas[2]'h2).key = true)
    (dAcct1 mAcct1 vAcct1 : ChainAcct)
    (hd1 : c.accts (metas[0]'h0).key = some dAcct1)
    (hm1 : c.accts (metas[1]'h1).key = some mAcct1)
    (hv1 : c.accts (metas[2]'h2).key = some vAcct1)
    (hdSz : dAcct1.data.size = DexOff.size.toNat)
    (hmLive : isLiveMktAcct df.percProgId mAcct1)
    (hvLive : isLivePflAcct df.percProgId vAcct1)
    (hNe35Key : (metas[3]'h3).key ≠ (metas[5]'h5).key)
    (hTokKey6 : accKey (serializeTx c metas signers ix df.percProgId)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId)
    (mode : UInt8) (hMode01 : mode = 0 ∨ mode = 1) (reqQty slotIdxU curSlot : UInt64)
    (hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat) (sClk sPost : SvmState)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size)
    (hDF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hMF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hAccM1 : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat)
    (hSpCk : StackRoom sClk 3900) (hMetaCk : SvmMetaEq (serializeTx c metas signers ix df.percProgId) sClk)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hRawPos : 0 < (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis)).toNat)
    (hLegSidePre : acctLegSide vAcct1 slotIdxU.toNat =
      sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side))
    (hLegRawPre : acctLegRawBasis vAcct1 slotIdxU.toNat =
      sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis))
    (hFromSettle : op12FromSettleM c metas signers ix mode reqQty slotIdxU curSlot sClk sClk = .ok () sPost) :
    let cPost := commitTx c metas signers sPost
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    let lp := Program.legPtrAt fData slotIdxU
    ∃ (vAcct2 : ChainAcct) (sSet : SvmState)
      (shortfall freeCap legLock legMm posPnl rawClose liqFee : UInt64),
      Program.settleAndRefreshLeg dData mData fData slotIdxU curSlot (mode == 0) sClk = .ok shortfall sSet ∧
      cPost.accts (metas[2]'h2).key = some vAcct2 ∧
      freeCap = sSet.readU64 (fData + PflOff.capital) ∧
      legLock = sSet.readU64 (lp + LegOff.lockedMm) ∧
      legMm = sSet.readU64 (lp + LegOff.cachedMm) ∧
      posPnl = sSet.readU64 (lp + LegOff.posPnl) ∧
      (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
      (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat < legMm.toNat) ∧
      (mode = 0 → 0 < shortfall.toNat) ∧
      (mode = 1 → shortfall = 0) ∧
      rawClose.toNat =
        (if 0 < shortfall.toNat ∨ (freeCap.toNat = 0 ∧ legLock.toNat = 0) ∨
            reqQty.toNat = 0 ∨ (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat ≤ reqQty.toNat
         then (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat else reqQty.toNat) ∧
      0 < rawClose.toNat ∧ rawClose.toNat ≤ (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat ∧
      (let side := acctLegSide vAcct1 slotIdxU.toNat
       let adlSide := if side == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1
       let closeEff := floorMulDiv rawClose.toNat adlSide.toNat ADL_ONE.toNat
       let effNotional := ceilMulDiv closeEff (acctMktMarkPrice mAcct1).toNat POS_SCALE.toNat
       let maxFee := floorMulDiv effNotional (acctMktLiqFeeBps mAcct1).toNat BPS_DEN.toNat
       liqFee.toNat = min maxFee (freeCap.toNat + legLock.toNat)) ∧
      acctPflTotalCap vAcct2 + liqFee.toNat =
        (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (acctLegRawBasis vAcct2 slotIdxU.toNat).toNat =
        (if rawClose.toNat = (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat then 0
         else (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat - rawClose.toNat) ∧
      (0 < liqFee.toNat →
        ∃ lt1 vp1 lt2 vp2 : ChainAcct,
          c.accts (metas[3]'h3).key = some lt1 ∧ c.accts (metas[5]'h5).key = some vp1 ∧
          cPost.accts (metas[3]'h3).key = some lt2 ∧ cPost.accts (metas[5]'h5).key = some vp2 ∧
          lt1.owner = splTokenProgId ∧ vp1.owner = splTokenProgId ∧
          lt1.data.size = SPL_TOKEN_SIZE.toNat ∧ vp1.data.size = SPL_TOKEN_SIZE.toNat ∧
          (byteArrayReadU64 lt2.data 64).toNat = (byteArrayReadU64 lt1.data 64).toNat + liqFee.toNat ∧
          (byteArrayReadU64 vp2.data 64).toNat + liqFee.toNat = (byteArrayReadU64 vp1.data 64).toNat) ∧
      (mode = 0 →
        ∃ dAcct2 : ChainAcct,
          cPost.accts (metas[0]'h0).key = some dAcct2 ∧
          (acctDexTotalCapital dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.totalCapital)).toNat ∧
          (acctDexVaultBalance dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.vaultBalance)).toNat) := by
  obtain ⟨sSet, sPreFee, shortfall, freeCap, legLock, legMm, posPnl, rawClose, freshCtx, liqFee,
      hSet, hSetMemOut, hAccSetPreFee, hStPreFee, hMetaPreFee, hFC, hLL, hLM, hPP,
      hTrig, hTrigAvail, hMode0Pos, hFeeLe, hRawCloseNat, hRawClosePos1, hRawCloseLeClk, hFeeFormula', hPeel⟩ :=
    op12_settle_to_pre_fee_step df c metas signers ix hB h1 hnd1 mAcct1 vAcct1 hm1 hmLive
      mode reqQty slotIdxU curSlot hSlotLt sClk sPost hdV hmV hfV hDM hDF hMF hAccM1
      hSpCk hClkAcc hRawPos hLegSidePre hFromSettle
  have hRawCloseLeRawB : rawClose.toNat ≤ (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis)).toNat :=
    hRawCloseLeClk
  obtain ⟨vAcct2, hMidSf, hC2V, hV2Cap, hV2Raw, hTokPost, hDexPost⟩ :=
    op12_after_pre_fee_step df c metas signers ix hB h0 h1 h2 h3 h5 h6 hnd0 hnd1 hnd2 hnd3 hnd5 hnd6
      hWrt0 hWrt2 dAcct1 mAcct1 vAcct1 hd1 hm1 hv1 hdSz hmLive.2.1 hvLive.2.1 hNe35Key hTokKey6
      mode hMode01 slotIdxU curSlot (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis))
      rawClose shortfall freeCap legLock liqFee freshCtx
      (sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side))
      hSlotLt hRawCloseLeRawB sClk sSet sPreFee sPost hdV hmV hfV (hSpCk.mono (by omega)) hStPreFee
      (hMetaCk.trans hMetaPreFee) hClkAcc hAccSetPreFee hSet hSetMemOut hFeeLe hLegRawPre rfl hFC hLL hPeel
  have hRawCloseNat' : rawClose.toNat =
      (if 0 < shortfall.toNat ∨ (freeCap.toNat = 0 ∧ legLock.toNat = 0) ∨
          reqQty.toNat = 0 ∨ (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat ≤ reqQty.toNat
       then (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat else reqQty.toNat) := by
    rw [hRawCloseNat, hLegRawPre]
  have hRawCloseLeV : rawClose.toNat ≤ (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat := by
    rw [hLegRawPre]; exact hRawCloseLeClk
  exact ⟨vAcct2, sSet, shortfall, freeCap, legLock, legMm, posPnl, rawClose, liqFee,
    hSet, hC2V, hFC, hLL, hLM, hPP, hTrig, hTrigAvail, hMode0Pos, hMidSf,
    hRawCloseNat', hRawClosePos1, hRawCloseLeV, hFeeFormula', hV2Cap, hV2Raw, hTokPost, hDexPost⟩

private def op12PostSetupM (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (mode : UInt8) (reqQty : UInt64) : SolanaM Unit := do
  let specs := txAccSpecs c metas signers
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus
  let curSlot ← Program.getClockSlot
  Program.checkOracleFresh mData curSlot
  let mktId ← loadU64 mData MktOff.marketId
  let slotIdx ← Program.findLegLoop fData mktId 0
  SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
  let lp := Program.legPtrAt fData slotIdx
  Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) (lp + LegOff.market) PErr.marketMismatch
  let side ← loadU8 lp LegOff.side
  let rawB ← loadU64 lp LegOff.rawBasis
  SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.invalidSide
  let shortfall ← Program.settleAndRefreshLeg dData mData fData slotIdx curSlot (mode == 0)
  let freeCap ← loadU64 fData PflOff.capital
  let legLock ← loadU64 lp LegOff.lockedMm
  let legMm ← loadU64 lp LegOff.cachedMm
  let posPnl ← loadU64 lp LegOff.posPnl
  let rawClose := if (decide (shortfall > 0) || freeCap == 0 && legLock == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) = true then rawB else reqQty
  let remRaw := rawB - rawClose
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 (accPtr ACC_MEM_LO specs 1)
  let n := UInt64.ofNat specs.length
  let (trailStart, trailCnt) ← if mode == 1 then do
      SolanaM.require (n >= 9) Err.notEnoughAccountKeys
      let lpTmp ← AccountView.nextCursor (accPtr ACC_MEM_LO specs 6)
      let loTmp ← AccountView.nextCursor lpTmp
      let tc := if n > 9 then n - 9 else 0
      let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure (0 : UInt64)
      pure (ts, tc)
    else do
      let tc := if n > 7 then n - 7 else 0
      let ts ← if tc > 0 then AccountView.nextCursor (accPtr ACC_MEM_LO specs 6) else pure (0 : UInt64)
      pure (ts, tc)
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size)
  storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1
  storeU64 freshCtx 24 trailStart; storeU64 freshCtx 32 trailCnt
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
    let minMm ← loadU64 mData MktOff.minMm
    let mmBps ← loadU64 mData MktOff.mmBps
    let remEff ← Math.mulDiv64 remRaw adlSide ADL_ONE
    let remMm ← Program.computeMarginWithFloor remEff markP mmBps minMm
    let postAvail := availCap - liqFee
    let postEq ← checkedAdd64 postAvail posPnl
    SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
  op12PostPreFeeM c metas signers ix mode slotIdx curSlot rawClose freeCap legLock shortfall liqFee freshCtx
    mktId side

private theorem op12_setup_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    let mode : UInt8 := if 2 ≤ ix.size then byteArrayRead ix 1 else 0
    let reqQty : UInt64 := if 10 ≤ ix.size then byteArrayReadU64 ix 2 else 0
    7 ≤ metas.length ∧ (mode = 0 ∨ mode = 1) ∧
    ∀ (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
      (h3 : 3 < metas.length) (h5 : 5 < metas.length) (h6 : 6 < metas.length),
      ∃ (dAcct1 mAcct1 vAcct1 : ChainAcct),
        ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false ∧
        ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false ∧
        ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false ∧
        ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false ∧
        ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false ∧
        ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false ∧
        metaIsWritable metas (metas[0]'h0).key = true ∧
        metaIsWritable metas (metas[2]'h2).key = true ∧
        c.accts (metas[0]'h0).key = some dAcct1 ∧
        c.accts (metas[1]'h1).key = some mAcct1 ∧
        c.accts (metas[2]'h2).key = some vAcct1 ∧
        isLiveDexAcct df.percProgId dAcct1 ∧
        isLiveMktAcct df.percProgId mAcct1 ∧
        isLivePflAcct df.percProgId vAcct1 ∧
        (metas[0]'h0).key ≠ (metas[1]'h1).key ∧
        (metas[0]'h0).key ≠ (metas[2]'h2).key ∧
        (metas[1]'h1).key ≠ (metas[2]'h2).key ∧
        (metas[3]'h3).key ≠ (metas[5]'h5).key ∧
        accKey (serializeTx c metas signers ix df.percProgId)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId ∧
        acctMktDex mAcct1 = (metas[0]'h0).key ∧
        acctPflDex vAcct1 = (metas[0]'h0).key ∧
        DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) ∧
        MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) ∧
        PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) ∧
        spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size ∧
        spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size ∧
        spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size ∧
        ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat ∧
        op12PostSetupM c metas signers ix mode reqQty (serializeTx c metas signers ix df.percProgId) = .ok () sPost := by
  intro mode reqQty
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId
  have hSpPre : StackRoom sPre 4096 := ⟨by change (4096 : Nat) ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  have hPeel := hCall; unfold Program.handleLiquidate at hPeel
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨⟨n, dex, ixS, progId⟩, sP, hP0, hPeel⟩
  have hP0' := hP0; rw [hv.parseIxOnly_valid] at hP0'
  rcases Prod.mk.inj (SvmStep.ok.inj hP0').1 with ⟨rfl, rfl, rfl, rfl⟩
  cases (SvmStep.ok.inj hP0').2
  have ⟨hN7B, hPeel⟩ := bind_require_ok hPeel
  have hLen7 : 7 ≤ metas.length := by
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN7B)
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    rw [UInt64.toNat_ofNat_of_lt' (by rw [txAccSpecs_length]; have := hB.1; omega), txAccSpecs_length] at hGe
    exact hGe
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  have h4 : 4 < metas.length := by omega
  have h5 : 5 < metas.length := by omega
  have h6 : 6 < metas.length := by omega
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨mkt, hN1, hPeel⟩
  rw [hv.nextCursor_at (k := 0) (by rw [txAccSpecs_length]; omega)] at hN1; cases hN1
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨pfl, hN2, hPeel⟩
  rw [hv.nextCursor_at (k := 1) (by rw [txAccSpecs_length]; omega)] at hN2; cases hN2
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨liqTok, hN3, hPeel⟩
  rw [hv.nextCursor_at (k := 2) (by rw [txAccSpecs_length]; omega)] at hN3; cases hN3
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨mint, hN4, hPeel⟩
  rw [hv.nextCursor_at (k := 3) (by rw [txAccSpecs_length]; omega)] at hN4; cases hN4
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨vaultPda, hN5, hPeel⟩
  rw [hv.nextCursor_at (k := 4) (by rw [txAccSpecs_length]; omega)] at hN5; cases hN5
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨tokProg, hN6, hPeel⟩
  rw [hv.nextCursor_at (k := 5) (by rw [txAccSpecs_length]; omega)] at hN6; cases hN6
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd2, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd3, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd4, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd5, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd6, hPeel⟩
  have hnd0 := nonDup_of_requireNonDup hB h0 hNd0
  have hnd1 := nonDup_of_requireNonDup hB h1 hNd1
  have hnd2 := nonDup_of_requireNonDup hB h2 hNd2
  have hnd3 := nonDup_of_requireNonDup hB h3 hNd3
  have hnd4 := nonDup_of_requireNonDup hB h4 hNd4
  have hnd5 := nonDup_of_requireNonDup hB h5 hNd5
  have hnd6 := nonDup_of_requireNonDup hB h6 hNd6
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨modeP, sM, hM, hPeel⟩
  rcases loadOptU8_ok _ _ _ _ _ _ hM with ⟨hsM, hModeEq⟩; subst sM
  have ⟨hModeLeB, hPeel⟩ := bind_require_ok hPeel
  have hMode01 : modeP = 0 ∨ modeP = 1 := by
    have hLe : modeP.toNat ≤ 1 := by exact UInt8.le_iff_toNat_le.mp (of_decide_eq_true hModeLeB)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hLe with h | h
    · exact Or.inl (UInt8.toNat_inj.mp h)
    · exact Or.inr (UInt8.toNat_inj.mp h)
  have hIxLt64 : ix.size < UInt64.size := by
    have hB2 := hB.2.2; change ix.size < 2 ^ 64
    have : 0 ≤ ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := Nat.zero_le _
    omega
  have hIxU : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' hIxLt64
  have hModeP_eq : modeP = mode := by
    rw [hModeEq]; dsimp only [mode]
    by_cases h2le : 2 ≤ ix.size
    · have ht : UInt64.ofNat ix.size > 1 := UInt64.lt_iff_toNat_lt.mpr (by rw [hIxU]; exact Nat.lt_of_lt_of_le (by decide) h2le)
      simp only [h2le, ht, ↓reduceIte]
      rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl]
      exact serializeTx_ix_readU8 c metas signers ix df.percProgId hB 1 (by omega)
    · have hf : ¬ UInt64.ofNat ix.size > 1 := fun h => h2le (by
        have h' := UInt64.lt_iff_toNat_lt.mp h; rw [hIxU] at h'
        have : (1 : UInt64).toNat = 1 := rfl; omega)
      simp only [h2le, hf, ↓reduceIte]
  subst hModeP_eq
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨reqQtyP, sQ, hQ, hPeel⟩
  rcases loadOptU64_ok _ _ _ _ _ _ hQ with ⟨hsQ, hReqEq⟩; subst sQ
  have hReqP_eq : reqQtyP = reqQty := by
    rw [hReqEq]; dsimp only [reqQty]
    by_cases h10le : 10 ≤ ix.size
    · have ht : UInt64.ofNat ix.size ≥ 2 + 8 := UInt64.le_iff_toNat_le.mpr (by rw [hIxU]; exact h10le)
      simp only [h10le, ht, ↓reduceIte]
      exact serializeTx_ix_readU64 c metas signers ix df.percProgId hB 2 h10le
    · have hf : ¬ UInt64.ofNat ix.size ≥ 2 + 8 := fun h => h10le (by
        have h' := UInt64.le_iff_toNat_le.mp h; rw [hIxU] at h'
        have : (2 + 8 : UInt64).toNat = 10 := rfl; omega)
      simp only [h10le, hf, ↓reduceIte]
  subst hReqP_eq
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr2, hPeel⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hWr0).1
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hWr1).1
  have hWrt2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 ((prog_requireWritable_ok_iff ..).mp hWr2).1
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk2, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hDexM, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hDexP, hPeel⟩
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sDv, hDv, hPeel⟩
  have ⟨hsDv, hTokKey6⟩ : sDv = sPre ∧ accKey sPre (accPtr ACC_MEM_LO specs 6) = splTokenProgId := by
    unfold Program.checkDexVaultAndMint at hDv
    rcases bind_pureM_ok (PureM.rawLoadU8 _) hDv with ⟨_, _, hDv⟩
    rcases bind_pureM_ok (PureM.require _ _) hDv with ⟨_, _, hDv⟩
    rcases bind_pureM_ok (PureM.rawLoadU8 _) hDv with ⟨_, _, hDv⟩
    rcases bind_pureM_ok (PureM.require _ _) hDv with ⟨_, _, hDv⟩
    rcases bind_pureM_ok (PureM.rawLoadU8 _) hDv with ⟨_, _, hDv⟩
    rcases bind_pureM_ok (PureM.require _ _) hDv with ⟨_, _, hDv⟩
    rw [bind_ok_iff] at hDv; rcases hDv with ⟨_, sTp, hTp, hDv⟩
    unfold Program.checkTokenProg at hTp
    have hTp := bind_loadU64_ok hTp; have ⟨hW0, hTp⟩ := bind_require_ok hTp
    have hTp := bind_loadU64_ok hTp; have ⟨hW1, hTp⟩ := bind_require_ok hTp
    have hTp := bind_loadU64_ok hTp; have ⟨hW2, hTp⟩ := bind_require_ok hTp
    have hTp := bind_loadU64_ok hTp; rw [require_ok_iff] at hTp; rcases hTp with ⟨hW3, hsTp⟩
    subst hsTp
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hDv with ⟨_, _, hDv⟩
    have hEqV := ((prog_requireKeyEq_ok_iff _ _ _ sPre sDv).mp hDv).2
    refine ⟨hEqV, ?_⟩
    unfold accKey readPubkey splTokenProgId
    rw [beq_iff_eq] at hW0 hW1 hW2 hW3
    rw [u64_add_0] at hW0; rw [hW0, hW1, hW2, hW3]; rfl
  subst hsDv
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hPeel with ⟨_, hNe35, hPeel⟩
  have hNe35Key : (metas[3]'h3).key ≠ (metas[5]'h5).key :=
    txAccSpecs_nonDup_key_ne c metas signers h3 h5 (by omega) hnd3 hnd5
  have hNe01Key : (metas[0]'h0).key ≠ (metas[1]'h1).key :=
    txAccSpecs_nonDup_key_ne c metas signers h0 h1 (by omega) hnd0 hnd1
  have hNe02Key : (metas[0]'h0).key ≠ (metas[2]'h2).key :=
    txAccSpecs_nonDup_key_ne c metas signers h0 h2 (by omega) hnd0 hnd2
  have hNe12Key : (metas[1]'h1).key ≠ (metas[2]'h2).key :=
    txAccSpecs_nonDup_key_ne c metas signers h1 h2 (by omega) hnd1 hnd2
  obtain ⟨dAcct1, hd1, hdOwn, hdSz, hdMag, hdSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  obtain ⟨mAcct1, hm1, hmLive, hmDexRaw, hmSpan, _, _, _⟩ := Spec.requireMktAcct_ok rfl hB h0 h1 hnd0 hnd1 hChk1 hDexM
  obtain ⟨vAcct1, hv1, hvLive, hvDexRaw, hvSpan, _, _, _⟩ := Spec.requirePflAcct_ok rfl hB h0 h2 hnd0 hnd2 hChk2 hDexP
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := ⟨hdSpan.1, hdSpan.2⟩
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) := ⟨hmSpan.1, hmSpan.2⟩
  have hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) := ⟨hvSpan.1, hvSpan.2⟩
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dAcct1 := by unfold Chain.acctOrEmpty; rw [hd1]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hm1]
  have hOr2 : c.acctOrEmpty (metas[2]'h2).key = vAcct1 := by unfold Chain.acctOrEmpty; rw [hv1]
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have h10k' : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hAccM1 : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat := by
    dsimp only [specs]; rw [dataPtr_toNat_of_lt (by have := hInfo1.2.1; rw [h10k'] at this; omega)]; have := hInfo1.1; omega
  have hMktDex : acctMktDex mAcct1 = (metas[0]'h0).key := by
    have hK0 := hInfo0.2.2.2.1
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ sPre sPre).mp hDexM).1
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.dex.toNat) (by rw [hOr1, hmLive.2.1]; decide)
    rw [hOr1] at hR; unfold acctMktDex; rw [← hR]; exact hEq.symm.trans hK0
  have hPflDex : acctPflDex vAcct1 = (metas[0]'h0).key := by
    have hK0 := hInfo0.2.2.2.1
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ sPre sPre).mp hDexP).1
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 (off := PflOff.dex.toNat) (by rw [hOr2, hvLive.2.1]; decide)
    rw [hOr2] at hR; unfold acctPflDex; rw [← hR]; exact hEq.symm.trans hK0
  have hDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr0, hdSz]; exact Nat.le_refl _) (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _)
  have hDF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h2 (by omega) hnd0 hnd2 (by rw [hOr0, hdSz]; exact Nat.le_refl _) (by rw [hOr2, hvLive.2.1]; exact Nat.le_refl _)
  have hMF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _) (by rw [hOr2, hvLive.2.1]; exact Nat.le_refl _)
  have hPostSetup : op12PostSetupM c metas signers ix mode reqQty sPre = .ok () sPost := hPeel
  exact ⟨hLen7, hMode01, fun _ _ _ _ _ _ =>
    ⟨dAcct1, mAcct1, vAcct1,
      hnd0, hnd1, hnd2, hnd3, hnd5, hnd6,
      hWrt0, hWrt2, hd1, hm1, hv1,
      ⟨hdOwn, hdSz, hdMag⟩, hmLive, hvLive,
      hNe01Key, hNe02Key, hNe12Key, hNe35Key, hTokKey6,
      hMktDex, hPflDex, hdV, hmV, hfV,
      hDM, hDF, hMF, hAccM1, hPostSetup⟩⟩

private theorem op12_parse_to_open_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (mAcct1 vAcct1 : ChainAcct)
    (hm1 : c.accts (metas[1]'h1).key = some mAcct1)
    (hv1 : c.accts (metas[2]'h2).key = some vAcct1)
    (hmLive : isLiveMktAcct df.percProgId mAcct1)
    (hvLive : isLivePflAcct df.percProgId vAcct1)
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (mode : UInt8) (reqQty : UInt64)
    (hPostSetup : op12PostSetupM c metas signers ix mode reqQty (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ (slotIdxU curSlot : UInt64) (sClk : SvmState),
      acctMktStatus mAcct1 = STATUS_ACTIVE ∧
      slotIdxU.toNat < MAX_LEGS.toNat ∧
      StackRoom sClk 3900 ∧
      SvmMetaEq (serializeTx c metas signers ix df.percProgId) sClk ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      acctLegActive vAcct1 slotIdxU.toNat ≠ 0 ∧
      acctLegMarket vAcct1 slotIdxU.toNat = (metas[1]'h1).key ∧
      acctLegMarketId vAcct1 slotIdxU.toNat = acctMktMarketId mAcct1 ∧
      acctLegSide vAcct1 slotIdxU.toNat =
        sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side) ∧
      acctLegRawBasis vAcct1 slotIdxU.toNat =
        sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis) ∧
      sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.side) ≠ SIDE_FLAT ∧
      0 < (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdxU + LegOff.rawBasis)).toNat ∧
      op12FromSettleM c metas signers ix mode reqQty slotIdxU curSlot sClk sClk = .ok () sPost := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hSpPre : StackRoom sPre 4096 := ⟨by change (4096 : Nat) ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hm1]
  have hPeel := hPostSetup; unfold op12PostSetupM at hPeel
  have hPeel := bind_loadU8_ok hPeel
  have ⟨hStActB, hPeel⟩ := bind_require_ok hPeel
  have hStAct : acctMktStatus mAcct1 = STATUS_ACTIVE := by
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.status.toNat) (by rw [hOr1, hmLive.2.1]; decide)
    rw [hOr1] at hR; unfold acctMktStatus; rw [← hR]; exact beq_iff_eq.mp hStActB
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨curSlot, sClk, hClk, hPeel⟩
  have ⟨_, hAccCk, hStCk⟩ := getClockSlot_step curSlot sPre sClk (hSpPre.mono (by omega)) hClk
  have hMetaCk := getClockSlot_meta hClk
  have hSpCk : StackRoom sClk 3900 := hStCk.room_after (need := 3900) (hSpPre.mono (by omega))
  have hChkOrPure : PureM (Program.checkOracleFresh (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) curSlot) := by
    unfold Program.checkOracleFresh
    exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ => PureM.require _ _
  rcases bind_pureM_ok hChkOrPure hPeel with ⟨_, _, hPeel⟩
  have hPeel := bind_loadU64_ok hPeel
  rcases bind_pureM_ok (findLegLoop_pure _ _ _) hPeel with ⟨slotIdxU, hFind, hPeel⟩
  have ⟨hSlotLtB, hPeel⟩ := bind_require_ok hPeel
  have hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotLtB)
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hLegMktKey, hPeel⟩
  have hPeel := bind_loadU8_ok hPeel
  have hPeel := bind_loadU64_ok hPeel
  have ⟨hOpenB, hPeel⟩ := bind_require_ok hPeel
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = sPre.mem x :=
    fun x hx => hAccCk x fun hlt => Nat.not_le_of_gt hlt (Nat.le_trans hStLo hx)
  have hSideRaw : sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.side) ≠ SIDE_FLAT ∧
      0 < (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.rawBasis)).toNat := by
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hOpenB
    exact ⟨hOpenB.1, UInt64.lt_iff_toNat_lt.mp hOpenB.2⟩
  have ⟨hLegActPre, hLegMktPre, hLegMidPre, hLegSidePre, hLegRawPre⟩ :=
    op12_leg_pre_reads df c metas signers ix hB h1 h2 hnd1 hnd2 mAcct1 vAcct1 hm1 hv1 hmLive hvLive
      hmV hfV slotIdxU hSlotLt sClk hClkAcc hFind hLegMktKey
  exact ⟨slotIdxU, curSlot, sClk, hStAct, hSlotLt, hSpCk, hMetaCk, hClkAcc,
    hLegActPre, hLegMktPre, hLegMidPre, hLegSidePre, hLegRawPre, hSideRaw.1, hSideRaw.2, hPeel⟩

/-- **Proof A, Rules 2 & 3 (`proofA_op12_chain_exact_trigger_and_flat_fee`)**:
    Non-vacuous compiled chain-state theorem directly on
    `Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost`
    and `cPost := commitTx c metas signers sPost`:
    1. Pins `dAcct1` (`metas[0]`), `mAcct1` (`metas[1]`), `vAcct1` (`metas[2]`), and victim leg
       `slotIdx < 8` (`acctLegActive ≠ 0 ∧ acctLegMarket = metas[1].key ∧ side ≠ SIDE_FLAT ∧ rawB > 0`),
    2. **Rule 2 (Unhealthy trigger on settled `sSet`):**
       `0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat`
       (and therefore `0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat < legMm.toNat`),
       plus `mode = 0 → 0 < shortfall.toNat` and `mode = 1 → shortfall = 0`,
    3. **Rule 3 (Exact Cut 9b flat liquidation fee & `cPost` delta):**
       `liqFee.toNat = min (floorMulDiv (ceilMulDiv (floorMulDiv rawClose adlSide ADL_ONE) markP POS_SCALE) liqFeeBps BPS_DEN) (freeCap + legLock)`,
       victim `cPost` total capital debits exact `liqFee`, `rawBasis` drops by `rawClose`,
       when `0 < liqFee` SPL transfer moves exact `liqFee` from `vaultPda` (`metas[5]`) to `liqTok` (`metas[3]`),
       and in `mode = 0` DEX `totalCapital` & `vaultBalance` drop by exact `liqFee` from `sSet`. -/
theorem proofA_op12_chain_exact_trigger_and_flat_fee
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    let mode : UInt8 := if 2 ≤ ix.size then byteArrayRead ix 1 else 0
    let reqQty : UInt64 := if 10 ≤ ix.size then byteArrayReadU64 ix 2 else 0
    let cPost := commitTx c metas signers sPost
    7 ≤ metas.length ∧ (mode = 0 ∨ mode = 1) ∧
    ∀ (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
      (h3 : 3 < metas.length) (h5 : 5 < metas.length),
      (metas[0]'h0).key ≠ (metas[1]'h1).key ∧
      (metas[0]'h0).key ≠ (metas[2]'h2).key ∧
      (metas[1]'h1).key ≠ (metas[2]'h2).key ∧
      (metas[3]'h3).key ≠ (metas[5]'h5).key ∧
      ∃ (dAcct1 mAcct1 vAcct1 vAcct2 : ChainAcct) (slotIdx : Nat)
        (curSlot : UInt64) (sClk sSet : SvmState)
        (shortfall freeCap legLock legMm posPnl rawClose liqFee : UInt64),
        let specs := txAccSpecs c metas signers
        let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
        let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
        let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
        let lp := Program.legPtrAt fData (UInt64.ofNat slotIdx)
        c.accts (metas[0]'h0).key = some dAcct1 ∧
        c.accts (metas[1]'h1).key = some mAcct1 ∧
        c.accts (metas[2]'h2).key = some vAcct1 ∧
        cPost.accts (metas[2]'h2).key = some vAcct2 ∧
        isLiveDexAcct df.percProgId dAcct1 ∧
        isLiveMktAcct df.percProgId mAcct1 ∧
        isLivePflAcct df.percProgId vAcct1 ∧
        acctMktDex mAcct1 = (metas[0]'h0).key ∧
        acctPflDex vAcct1 = (metas[0]'h0).key ∧
        acctMktStatus mAcct1 = STATUS_ACTIVE ∧
        slotIdx < MAX_LEGS.toNat ∧
        acctLegActive vAcct1 slotIdx ≠ 0 ∧
        acctLegMarket vAcct1 slotIdx = (metas[1]'h1).key ∧
        acctLegMarketId vAcct1 slotIdx = acctMktMarketId mAcct1 ∧
        acctLegSide vAcct1 slotIdx ≠ SIDE_FLAT ∧
        0 < (acctLegRawBasis vAcct1 slotIdx).toNat ∧
        StackRoom sClk 56 ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
        Program.settleAndRefreshLeg dData mData fData (UInt64.ofNat slotIdx) curSlot (mode == 0) sClk = .ok shortfall sSet ∧
        freeCap = sSet.readU64 (fData + PflOff.capital) ∧
        legLock = sSet.readU64 (lp + LegOff.lockedMm) ∧
        legMm = sSet.readU64 (lp + LegOff.cachedMm) ∧
        posPnl = sSet.readU64 (lp + LegOff.posPnl) ∧
        (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
        (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat < legMm.toNat) ∧
        (mode = 0 → 0 < shortfall.toNat) ∧
        (mode = 1 → shortfall = 0) ∧
        rawClose.toNat =
          (if 0 < shortfall.toNat ∨ (freeCap.toNat = 0 ∧ legLock.toNat = 0) ∨
              reqQty.toNat = 0 ∨ (acctLegRawBasis vAcct1 slotIdx).toNat ≤ reqQty.toNat
           then (acctLegRawBasis vAcct1 slotIdx).toNat else reqQty.toNat) ∧
        0 < rawClose.toNat ∧ rawClose.toNat ≤ (acctLegRawBasis vAcct1 slotIdx).toNat ∧
        (let side := acctLegSide vAcct1 slotIdx
         let adlSide := if side == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1
         let closeEff := floorMulDiv rawClose.toNat adlSide.toNat ADL_ONE.toNat
         let effNotional := ceilMulDiv closeEff (acctMktMarkPrice mAcct1).toNat POS_SCALE.toNat
         let maxFee := floorMulDiv effNotional (acctMktLiqFeeBps mAcct1).toNat BPS_DEN.toNat
         liqFee.toNat = min maxFee (freeCap.toNat + legLock.toNat)) ∧
        acctPflTotalCap vAcct2 + liqFee.toNat =
          (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
        (acctLegRawBasis vAcct2 slotIdx).toNat =
          (if rawClose.toNat = (acctLegRawBasis vAcct1 slotIdx).toNat then 0
           else (acctLegRawBasis vAcct1 slotIdx).toNat - rawClose.toNat) ∧
        (0 < liqFee.toNat →
          ∃ lt1 vp1 lt2 vp2 : ChainAcct,
            c.accts (metas[3]'h3).key = some lt1 ∧ c.accts (metas[5]'h5).key = some vp1 ∧
            cPost.accts (metas[3]'h3).key = some lt2 ∧ cPost.accts (metas[5]'h5).key = some vp2 ∧
            lt1.owner = splTokenProgId ∧ vp1.owner = splTokenProgId ∧
            lt1.data.size = SPL_TOKEN_SIZE.toNat ∧ vp1.data.size = SPL_TOKEN_SIZE.toNat ∧
            (byteArrayReadU64 lt2.data 64).toNat = (byteArrayReadU64 lt1.data 64).toNat + liqFee.toNat ∧
            (byteArrayReadU64 vp2.data 64).toNat + liqFee.toNat = (byteArrayReadU64 vp1.data 64).toNat) ∧
        (mode = 0 →
          ∃ dAcct2 : ChainAcct,
            cPost.accts (metas[0]'h0).key = some dAcct2 ∧
            (acctDexTotalCapital dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.totalCapital)).toNat ∧
            (acctDexVaultBalance dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.vaultBalance)).toNat) := by
  intro mode reqQty cPost
  obtain ⟨hLen7, hMode01, hBody⟩ := op12_setup_step df c metas signers ix sPost hB hCall
  refine ⟨hLen7, hMode01, fun h0 h1 h2 h3 h5 => ?_⟩
  have h6 : 6 < metas.length := by omega
  obtain ⟨dAcct1, mAcct1, vAcct1,
      hnd0, hnd1, hnd2, hnd3, hnd5, hnd6,
      hWrt0, hWrt2, hd1, hm1, hv1, hdLive, hmLive, hvLive,
      hNe01Key, hNe02Key, hNe12Key, hNe35Key, hTokKey6,
      hMktDex, hPflDex, hdV, hmV, hfV,
      hDM, hDF, hMF, hAccM1, hPostSetup⟩ := hBody h0 h1 h2 h3 h5 h6
  obtain ⟨slotIdxU, curSlot, sClk, hStAct, hSlotLt, hSpCk, hMetaCk, hClkAcc,
      hLegActPre, hLegMktPre, hLegMidPre, hLegSidePre, hLegRawPre,
      hSideNe, hRawPos, hPeel⟩ :=
    op12_parse_to_open_step df c metas signers ix sPost hB h1 h2 hnd1 hnd2 mAcct1 vAcct1
      hm1 hv1 hmLive hvLive hmV hfV mode reqQty hPostSetup
  obtain ⟨vAcct2, sSet, shortfall, freeCap, legLock, legMm, posPnl, rawClose, liqFee,
      hSet, hC2V, hFC, hLL, hLM, hPP, hTrig, hTrigAvail, hMode0Pos, hMidSf',
      hRawCloseNat', hRawClosePos1, hRawCloseLeV, hFeeFormula', hV2Cap, hV2Raw, hTokPost, hDexPost⟩ :=
    op12_from_settle_step df c metas signers ix hB h0 h1 h2 h3 h5 h6 hnd0 hnd1 hnd2 hnd3 hnd5 hnd6
      hWrt0 hWrt2 dAcct1 mAcct1 vAcct1 hd1 hm1 hv1 hdLive.2.1 hmLive hvLive hNe35Key hTokKey6
      mode hMode01 reqQty slotIdxU curSlot hSlotLt sClk sPost hdV hmV hfV hDM hDF hMF hAccM1
      hSpCk hMetaCk hClkAcc hRawPos hLegSidePre hLegRawPre hPeel
  have hSetChain : Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      (UInt64.ofNat slotIdxU.toNat) curSlot (mode == 0) sClk = .ok shortfall sSet := by
    rw [UInt64.ofNat_toNat]; exact hSet
  have hLL' : legLock = sSet.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      (UInt64.ofNat slotIdxU.toNat) + LegOff.lockedMm) := by rw [UInt64.ofNat_toNat]; exact hLL
  have hLM' : legMm = sSet.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      (UInt64.ofNat slotIdxU.toNat) + LegOff.cachedMm) := by rw [UInt64.ofNat_toNat]; exact hLM
  have hPP' : posPnl = sSet.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      (UInt64.ofNat slotIdxU.toNat) + LegOff.posPnl) := by rw [UInt64.ofNat_toNat]; exact hPP
  have hSideV : acctLegSide vAcct1 slotIdxU.toNat ≠ SIDE_FLAT := by rw [hLegSidePre]; exact hSideNe
  have hRawV : 0 < (acctLegRawBasis vAcct1 slotIdxU.toNat).toNat := by rw [hLegRawPre]; exact hRawPos
  exact ⟨hNe01Key, hNe02Key, hNe12Key, hNe35Key,
    dAcct1, mAcct1, vAcct1, vAcct2, slotIdxU.toNat, curSlot, sClk, sSet,
    shortfall, freeCap, legLock, legMm, posPnl, rawClose, liqFee,
    hd1, hm1, hv1, hC2V,
    hdLive, hmLive, hvLive,
    hMktDex, hPflDex, hStAct, hSlotLt, hLegActPre, hLegMktPre, hLegMidPre, hSideV, hRawV,
    hSpCk.mono (by omega), hClkAcc, hSetChain, hFC, hLL', hLM', hPP', hTrig, hTrigAvail,
    hMode0Pos, hMidSf', hRawCloseNat', hRawClosePos1, hRawCloseLeV,
    hFeeFormula', hV2Cap, hV2Raw, hTokPost, hDexPost⟩

/-- **Proof A, Rule 2 Non-Vacuous Contrapositive (`proofA_op12_chain_healthy_cannot_liquidate`)**:
    Suppose `Program.handleLiquidate` succeeds on `(c, metas, signers, ix)` with market `metas[1]` = `mAcct1`
    and victim portfolio `metas[2]` = `vAcct1`. If EVERY open active leg `slotIdx < 8` of `vAcct1` on
    `mAcct1` can absorb its own settlement loss `loss` and still meet `mmReq` out of
    `freeCap + legLock + posPnl` (`loss ≤ preAvail ∧ mmReq ≤ preAvail - loss`), then `False`!
    (Directly non-vacuous: cannot be proved without `hCall`!) -/
theorem proofA_op12_chain_healthy_cannot_liquidate
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost)
    (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (mAcct1 vAcct1 : ChainAcct)
    (hm1 : c.accts (metas[1]'h1).key = some mAcct1)
    (hv1 : c.accts (metas[2]'h2).key = some vAcct1)
    (hHealthy : ∀ slotIdx : Nat, slotIdx < MAX_LEGS.toNat →
      acctLegActive vAcct1 slotIdx ≠ 0 →
      acctLegMarket vAcct1 slotIdx = (metas[1]'h1).key →
      acctLegMarketId vAcct1 slotIdx = acctMktMarketId mAcct1 →
      acctLegSide vAcct1 slotIdx ≠ SIDE_FLAT →
      0 < (acctLegRawBasis vAcct1 slotIdx).toNat →
      let side := acctLegSide vAcct1 slotIdx
      let rawB := (acctLegRawBasis vAcct1 slotIdx).toNat
      let adlSide := if side == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1
      let effQty := floorMulDiv rawB adlSide.toNat ADL_ONE.toNat
      let mmReq := marginWithFloorActiveNat side rawB effQty
        (acctMktMarkPrice mAcct1).toNat (acctMktMmBps mAcct1).toNat (acctMktMinMm mAcct1).toNat
      let loss := acctLegSettleLoss mAcct1 vAcct1 slotIdx
      let preAvail := (acctPflCapital vAcct1).toNat + (acctLegLockedMm vAcct1 slotIdx).toNat + (acctLegPosPnl vAcct1 slotIdx).toNat
      loss ≤ preAvail ∧ mmReq ≤ preAvail - loss) : False := by
  have hMain := proofA_op12_chain_exact_trigger_and_flat_fee df c metas signers ix sPost hB hCall
  have hLen7 : 7 ≤ metas.length := hMain.1
  have h0 : 0 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  have h5 : 5 < metas.length := by omega
  obtain ⟨hNe01, hNe02, hNe12, _, dAcct1, mAcct1', vAcct1', _, slotIdx, curSlot, sClk, sSet,
    shortfall, freeCap, legLock, legMm, posPnl, _, _, hd1, hm1', hv1', _,
    hdLive, hmLive, hvLive, _, _, _, hSlotLt, hAct, hMkt, hMid, hSideNe, hRawPos,
    hSpClk, hClkAcc, hSet, hFC, hLL, hLM, hPP, hTrig, _⟩ := hMain.2.2 h0 h1 h2 h3 h5
  have hmEq : mAcct1' = mAcct1 := Option.some.inj (hm1'.symm.trans hm1)
  have hvEq : vAcct1' = vAcct1 := Option.some.inj (hv1'.symm.trans hv1)
  cases hmEq; cases hvEq
  have hH := hHealthy slotIdx hSlotLt hAct hMkt hMid hSideNe hRawPos
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  let slotIdxU := UInt64.ofNat slotIdx
  let lp := Program.legPtrAt fData slotIdxU
  have hv := hB.valid_input df.percProgId
  have hP0 := hCall; unfold Program.handleLiquidate at hP0
  rw [bind_ok_iff] at hP0; rcases hP0 with ⟨⟨_, _, _, _⟩, _, hP, hP0⟩
  rw [hv.parseIxOnly_valid] at hP; cases hP; have ⟨_, hP0⟩ := bind_require_ok hP0
  rcases bind_pureM_ok (PureM.nextCursor _) hP0 with ⟨_, hN1, hP0⟩
  rw [hv.nextCursor_at (k := 0) (by rw [txAccSpecs_length]; exact h0)] at hN1; cases hN1
  rcases bind_pureM_ok (PureM.nextCursor _) hP0 with ⟨_, hN2, hP0⟩
  rw [hv.nextCursor_at (k := 1) (by rw [txAccSpecs_length]; exact h1)] at hN2; cases hN2
  rcases bind_pureM_ok (PureM.nextCursor _) hP0 with ⟨_, _, hP0⟩
  rcases bind_pureM_ok (PureM.nextCursor _) hP0 with ⟨_, _, hP0⟩
  rcases bind_pureM_ok (PureM.nextCursor _) hP0 with ⟨_, _, hP0⟩
  rcases bind_pureM_ok (PureM.nextCursor _) hP0 with ⟨_, _, hP0⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hP0 with ⟨_, hNd0, hP0⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hP0 with ⟨_, hNd1, hP0⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hP0 with ⟨_, hNd2, _⟩
  have hnd0 := nonDup_of_requireNonDup hB h0 hNd0
  have hnd1 := nonDup_of_requireNonDup hB h1 hNd1
  have hnd2 := nonDup_of_requireNonDup hB h2 hNd2
  have hOr0 : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hd1]; exact hdLive.2.1
  have hOr1 : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hm1]; exact hmLive.2.1
  have hOr2 : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hv1]; exact hvLive.2.1
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDexSz : DexOff.size.toNat = 136 := rfl
  have hMktSz : MktOff.size.toNat = 464 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; rw [h10k] at this; omega)
  have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; rw [h10k] at this; omega)
  have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hI2.2.1; rw [h10k] at this; omega)
  have hdV : DexPtrValid dData := ⟨by dsimp only [dData, specs]; rw [hDP0]; have := hI0.1; omega,
    by dsimp only [dData, specs]; rw [hDP0]; have h := hI0.2.1; rw [hOr0] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hmV : MktPtrValid mData := ⟨by dsimp only [mData, specs]; rw [hDP1]; have := hI1.1; omega,
    by dsimp only [mData, specs]; rw [hDP1]; have h := hI1.2.1; rw [hOr1] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hfV : PflPtrValid fData := ⟨by dsimp only [fData, specs]; rw [hDP2]; have := hI2.1; omega,
    by dsimp only [fData, specs]; rw [hDP2]; have h := hI2.2.1; rw [hOr2] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hDisjDM := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by decide) hnd0 hnd1 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _)
  have hDisjDF := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h2 (by decide) hnd0 hnd2 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hDisjMF := slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h2 (by decide) hnd1 hnd2 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hAccM : ACC_MEM_LO.toNat ≤ mData.toNat := by dsimp only [mData, specs]; rw [hDP1]; have := hI1.1; omega
  have hAccF : ACC_MEM_LO.toNat ≤ fData.toNat := by dsimp only [fData, specs]; rw [hDP2]; have := hI2.1; omega
  have hMax8 : MAX_LEGS.toNat = 8 := rfl
  have hLegS : PflOff.legStride.toNat = 104 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hSz64 : UInt64.size = 2 ^ 64 := rfl
  have hSlotToN : slotIdxU.toNat = slotIdx := UInt64.toNat_ofNat_of_lt' (by rw [hSz64]; omega)
  have hSlotULt : slotIdxU.toNat < MAX_LEGS.toNat := by rw [hSlotToN]; exact hSlotLt
  have hLb := settleAndRefreshLeg_health_lower_bound dData mData fData slotIdxU curSlot shortfall _ sClk sSet
    hdV hmV hfV hSlotULt hDisjDM hDisjDF hDisjMF hSpClk hSet
  have hLpV := legPtrAt_spanValid hfV hSlotULt
  have hLpNat := legPtrAt_toNat hfV hSlotULt
  have hLegOff : legOffNat slotIdx = 144 + slotIdx * 104 := rfl
  have hClkMkt64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      sClk.readU64 (mData + o) = byteArrayReadU64 mAcct1.data o.toNat := fun o ho =>
    (readU64_eq_of_mem_agree (hmV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx =>
      hClkAcc x (by have := hmV.inSpan_sub (w := 8) ho ⟨hx.1, by rw [h8n]; exact hx.2⟩; unfold inSpan at this; omega)).trans
      (slot_rdU64 hB h1 hnd1 hm1 o (by rw [hmLive.2.1]; exact ho))
  have hClkPfl64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat →
      sClk.readU64 (fData + o) = byteArrayReadU64 vAcct1.data o.toNat := fun o ho =>
    (readU64_eq_of_mem_agree (hfV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx =>
      hClkAcc x (by have := hfV.inSpan_sub (w := 8) ho ⟨hx.1, by rw [h8n]; exact hx.2⟩; unfold inSpan at this; omega)).trans
      (slot_rdU64 hB h2 hnd2 hv1 o (by rw [hvLive.2.1]; exact ho))
  have hLegPtrEq : ∀ (o : UInt64), o.toNat + 8 ≤ PflOff.legStride.toNat →
      lp + o = fData + UInt64.ofNat (legOffNat slotIdx + o.toNat) := fun o ho => by
    apply UInt64.toNat_inj.mp
    rw [u64_add_toNat_noWrap (by dsimp only [lp]; have := hLpV.2; omega),
      u64_add_ofNat_toNat_noWrap (by have := hfV.2; omega), hLpNat, hSlotToN]
    omega
  have hClkLeg64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat →
      sClk.readU64 (lp + o) = byteArrayReadU64 vAcct1.data (legOffNat slotIdx + o.toNat) := fun o ho => by
    refine (readU64_eq_of_mem_agree (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx =>
      hClkAcc x (by
        have := legPtrAt_inSpan_pfl hfV hSlotULt (hLpV.inSpan_sub (w := 8) ho ⟨hx.1, by rw [h8n]; exact hx.2⟩)
        unfold inSpan at this; omega)).trans ?_
    rw [hLegPtrEq o ho]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h2 hnd2
      (off := legOffNat slotIdx + o.toNat) (by rw [hOr2]; omega)
    rw [show Chain.acctOrEmpty c (metas[2]'h2).key = vAcct1 from by unfold Chain.acctOrEmpty; rw [hv1]] at hR
    dsimp only [fData, specs]; exact hR
  have hClkLegSide : sClk.readU8 (lp + LegOff.side) = acctLegSide vAcct1 slotIdx := by
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have hS1 : LegOff.side.toNat = 1 := rfl
    have hIn : inSpan (lp + LegOff.side) 1 (lp + LegOff.side) := ⟨Nat.le_refl _, by rw [h1n]; omega⟩
    have hMem := hClkAcc (lp + LegOff.side) (by
      have := legPtrAt_inSpan_pfl hfV hSlotULt (hLpV.inSpan_sub (w := 1) (by decide) hIn)
      unfold inSpan at this; omega)
    have hPtr : lp + LegOff.side = fData + UInt64.ofNat (legOffNat slotIdx + LegOff.side.toNat) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_toNat_noWrap (by dsimp only [lp]; have := hLpV.2; omega),
        u64_add_ofNat_toNat_noWrap (by have := hfV.2; omega), hLpNat, hSlotToN]
      omega
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h2 hnd2
      (off := legOffNat slotIdx + LegOff.side.toNat) (by rw [hOr2]; omega)
    rw [show Chain.acctOrEmpty c (metas[2]'h2).key = vAcct1 from by unfold Chain.acctOrEmpty; rw [hv1]] at hR
    change sClk.mem _ = _; rw [hMem, hPtr]; dsimp only [fData, specs]; exact hR
  have hSideEq : sClk.readU8 (lp + LegOff.side) = acctLegSide vAcct1 slotIdx := hClkLegSide
  have hRawEq : sClk.readU64 (lp + LegOff.rawBasis) = acctLegRawBasis vAcct1 slotIdx := hClkLeg64 LegOff.rawBasis (by decide)
  have hEkEq : sClk.readU64 (lp + LegOff.entryK) = acctLegEntryK vAcct1 slotIdx := hClkLeg64 LegOff.entryK (by decide)
  have hCapEq : sClk.readU64 (fData + PflOff.capital) = acctPflCapital vAcct1 := hClkPfl64 PflOff.capital (by decide)
  have hLockEq : sClk.readU64 (lp + LegOff.lockedMm) = acctLegLockedMm vAcct1 slotIdx := hClkLeg64 LegOff.lockedMm (by decide)
  have hPnlEq : sClk.readU64 (lp + LegOff.posPnl) = acctLegPosPnl vAcct1 slotIdx := hClkLeg64 LegOff.posPnl (by decide)
  have hKlEq : sClk.readU64 (mData + MktOff.kLong) = acctMktKLong mAcct1 := hClkMkt64 MktOff.kLong (by decide)
  have hKsEq : sClk.readU64 (mData + MktOff.kShort) = acctMktKShort mAcct1 := hClkMkt64 MktOff.kShort (by decide)
  have hAlEq : sClk.readU64 (mData + MktOff.adlLong) = acctMktAdlLong mAcct1 := hClkMkt64 MktOff.adlLong (by decide)
  have hAsEq : sClk.readU64 (mData + MktOff.adlShort) = acctMktAdlShort mAcct1 := hClkMkt64 MktOff.adlShort (by decide)
  have hMpEq : sClk.readU64 (mData + MktOff.markPrice) = acctMktMarkPrice mAcct1 := hClkMkt64 MktOff.markPrice (by decide)
  have hMmEq : sClk.readU64 (mData + MktOff.mmBps) = acctMktMmBps mAcct1 := hClkMkt64 MktOff.mmBps (by decide)
  have hMinEq : sClk.readU64 (mData + MktOff.minMm) = acctMktMinMm mAcct1 := hClkMkt64 MktOff.minMm (by decide)
  have hSideNz : (sClk.readU8 (lp + LegOff.side) == SIDE_FLAT || sClk.readU64 (lp + LegOff.rawBasis) == 0) = false := by
    rw [hSideEq, hRawEq, Bool.or_eq_false_iff]
    exact ⟨beq_false_of_ne hSideNe, beq_false_of_ne (UInt64.pos_iff_ne_zero.mp (UInt64.lt_iff_toNat_lt.mpr hRawPos))⟩
  have hLossEq : (if sClk.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (sClk.readU64 (lp + LegOff.rawBasis)).toNat ∧
        (sClk.readU64 (mData + if sClk.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat < (sClk.readU64 (lp + LegOff.entryK)).toNat
      then mulDivCeilSatNat (sClk.readU64 (lp + LegOff.rawBasis)).toNat
        ((sClk.readU64 (lp + LegOff.entryK)).toNat - (sClk.readU64 (mData + if sClk.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat)
        (POS_SCALE * K_SCALE).toNat else 0) = acctLegSettleLoss mAcct1 vAcct1 slotIdx := by
    unfold acctLegSettleLoss; dsimp only
    rw [hSideEq, hRawEq, hEkEq]
    by_cases hSL : acctLegSide vAcct1 slotIdx = SIDE_LONG
    · have hSLB : (acctLegSide vAcct1 slotIdx == SIDE_LONG) = true := beq_iff_eq.mpr hSL
      rw [hSLB]; simp only [↓reduceIte, hKlEq, hSL, hAct, hMid, hRawPos, ne_eq, not_false_eq_true, true_and]
    · have hSLB : (acctLegSide vAcct1 slotIdx == SIDE_LONG) = false := beq_false_of_ne hSL
      rw [hSLB]; simp only [Bool.false_eq_true, ↓reduceIte, hKsEq, hSL, hAct, hMid, hRawPos, ne_eq, not_false_eq_true, true_and]
  have hMmEqNat : (sSet.readU64 (lp + LegOff.cachedMm)).toNat =
      marginWithFloorActiveNat (acctLegSide vAcct1 slotIdx) (acctLegRawBasis vAcct1 slotIdx).toNat
        (floorMulDiv (acctLegRawBasis vAcct1 slotIdx).toNat
          (if acctLegSide vAcct1 slotIdx == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1).toNat ADL_ONE.toNat)
        (acctMktMarkPrice mAcct1).toNat (acctMktMmBps mAcct1).toNat (acctMktMinMm mAcct1).toNat := by
    rw [hLb.1, hSideNz]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hSideEq, hRawEq, hMpEq, hMmEq, hMinEq]
    by_cases hSL : (acctLegSide vAcct1 slotIdx == SIDE_LONG) = true
    · simp only [hSL, ↓reduceIte, hAlEq]
    · simp only [hSL, Bool.false_eq_true, ↓reduceIte, hAsEq]
  dsimp only at hLb hH
  rw [hCapEq, hLockEq, hPnlEq, hLossEq] at hLb
  have ⟨hSf0, hPostGe⟩ := hLb.2 hH.1
  rw [← hFC, ← hLL, ← hPP] at hPostGe
  rw [← hMmEqNat, ← hLM] at hH
  rcases hTrig with hSfPos | hLt
  · rw [hSf0] at hSfPos; exact absurd hSfPos (by decide)
  · omega

/-! ## Section 3: Rule 4 — `Op 11` & `Op 23` User Limit Price & Cut 9a (`openCapBps = imBps - mmBps`) -/

private theorem inSpan_self_one (p : Ptr) : inSpan p 1 p :=
  ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩

private theorem bind_rawLoadU8_ok {α : Type} {p : Ptr} {k : UInt8 → SolanaM α}
    {s s' : SvmState} {r : α} (h : (rawLoadU8 p >>= k) s = .ok r s') :
    k (s.mem p) s = .ok r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨v, s1, hv, hk⟩
  rcases (rawLoadU8_ok_iff p _ s s1).mp hv with ⟨rfl, rfl⟩; exact hk

private theorem readU8_writeU64_same_b (s : SvmState) (p v : UInt64) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).readU8 p = v.toUInt8 := by
  have hNe : ∀ k : UInt64, 0 < k.toNat → k.toNat < 8 → p + k ≠ p := fun k hk1 hk2 heq => by
    have hAdd : (p + k).toNat = p.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    have hNat := congrArg UInt64.toNat heq; rw [hAdd] at hNat; omega
  have hNe41 : p + 4 + 1 ≠ p := by
    have : p + 4 + 1 = p + 5 := by rw [UInt64.add_assoc]; rfl
    rw [this]; exact hNe 5 (by decide) (by decide)
  have hNe42 : p + 4 + 2 ≠ p := by
    have : p + 4 + 2 = p + 6 := by rw [UInt64.add_assoc]; rfl
    rw [this]; exact hNe 6 (by decide) (by decide)
  have hNe421 : p + 4 + 2 + 1 ≠ p := by
    have : p + 4 + 2 + 1 = p + 7 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
    rw [this]; exact hNe 7 (by decide) (by decide)
  have hNe21 : p + 2 + 1 ≠ p := by
    have : p + 2 + 1 = p + 3 := by rw [UInt64.add_assoc]; rfl
    rw [this]; exact hNe 3 (by decide) (by decide)
  unfold SvmState.readU8 SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [beq_eq_false_iff_ne.mpr (hNe 1 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr (hNe 2 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr (hNe 4 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr hNe41.symm, beq_eq_false_iff_ne.mpr hNe42.symm,
    beq_eq_false_iff_ne.mpr hNe421.symm, beq_eq_false_iff_ne.mpr hNe21.symm,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  apply UInt8.toNat_inj.mp
  change ((v.toNat % 2 ^ 32) % 2 ^ 16) % 2 ^ 8 = v.toNat % 2 ^ 8
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 16), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32)]

private theorem op11_dispatch_core_step
    (input mktPtr ownSRawPtr ixPtr ixLen pidPtr dData mData fLData fSData : Ptr)
    (sPre sPost : SvmState)
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfLV : PflPtrValid fLData) (hfSV : PflPtrValid fSData)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDisjDS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hDisjML : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hDisjMS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hDisjLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSpPre : StackRoom sPre 4096)
    (hBody : (do
      let mode ← loadU8 ixPtr 1
      let qty  ← loadU64 ixPtr 2
      let execPrice ← if ixLen >= 18 then loadU64 ixPtr 10 else pure 0
      SolanaM.require (execPrice <= MAX_PRICE) PErr.invalidParams
      let nAccs ← Input.numAccounts input
      let trailCnt := if nAccs > 6 then nAccs - 6 else 0
      let trailStart ← if trailCnt > 0 then AccountView.nextCursor ownSRawPtr else pure 0
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 mktPtr
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 pidPtr
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 trailStart
      storeU64 freshCtx 32 trailCnt
      let args ← stackAlloc 40
      storeU64 args 0 (AccountView.keyPtr mktPtr)
      storeU64 args 8 mode.toUInt64
      storeU8  args 9 1
      storeU64 args 16 qty
      storeU64 args 24 execPrice
      storeU64 args 32 freshCtx
      if mode == 4 then
        Program.tradeNettedCore dData mData fLData fSData args
      else
        Program.tradeCore dData mData fLData fSData args) sPre = .ok () sPost) :
    let mode := sPre.readU8 (ixPtr + 1)
    let qty := sPre.readU64 (ixPtr + 2)
    let execPrice := if ixLen >= 18 then sPre.readU64 (ixPtr + 10) else 0
    0 < qty.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
    (mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4) ∧
    memEqOutside sPost.mem sPre.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) ∧
    ((mode = 0 ∨ mode = 2 ∨ mode = 3) → execPrice.toNat ≠ 0 →
      natAbsDiff execPrice.toNat (sPre.readU64 (mData + MktOff.markPrice)).toNat ≤
        mulDivNat (sPre.readU64 (mData + MktOff.markPrice)).toNat
          (svmMktOpenSpreadCapBps mData sPre).toNat BPS_DEN.toNat) := by
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hR25 := bind_loadU8_ok hBody
  have hR26 := bind_loadU64_ok hR25
  let mode := sPre.readU8 (ixPtr + 1)
  let qty  := sPre.readU64 (ixPtr + 2)
  rcases do_if_val_jp_ok hR26 with ⟨execPrice, sEP, hEP, hR27⟩
  have hExecEq : sEP = sPre ∧ execPrice = (if ixLen >= 18 then sPre.readU64 (ixPtr + 10) else 0) := by
    by_cases h18 : ixLen >= 18
    · simp only [h18, ↓reduceIte] at hEP ⊢
      rw [loadU64_ok_iff] at hEP; exact ⟨hEP.2, hEP.1⟩
    · simp only [h18, ↓reduceIte] at hEP ⊢
      rw [pure_ok_iff] at hEP; exact ⟨hEP.2, hEP.1⟩
  rcases hExecEq with ⟨hsEP, hExecVal⟩
  subst sEP
  rcases bind_require_ok hR27 with ⟨hMaxB, hR28⟩
  have hExecMax : execPrice.toNat ≤ MAX_PRICE.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hMaxB)
  rw [bind_ok_iff] at hR28; rcases hR28 with ⟨nAccs, sNA, hNA, hR29⟩
  have hsNA : sNA = sPre := by unfold Input.numAccounts rawLoadU64 at hNA; cases hNA; rfl
  subst sNA
  rcases do_if_val_jp_ok hR29 with ⟨trailStart, sTS, hTS, hR30⟩
  have hsTS : sTS = sPre := by
    rcases ite_sol_cases hTS with h | h
    · exact PureM.nextCursor _ sPre trailStart sTS h
    · rw [pure_ok_iff] at h; exact h.2
  subst sTS
  have hStackWrite : ∀ (base off w : UInt64) (sz : Nat),
      base.toNat + sz ≤ STACK_MEM_HI.toNat → off.toNat + w.toNat ≤ sz → 0 < w.toNat →
      ∀ x : UInt64, inSpan (base + off) w x → x.toNat < STACK_MEM_HI.toNat := by
    intro base off w sz hSub hFit hw x hx
    have hHi := STACK_MEM_HI.toNat_lt
    have hAdd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    unfold inSpan at hx; rw [hAdd] at hx; omega
  have hStackStore64 : ∀ (base off v : UInt64) (sz : Nat) (st : SvmState),
      base.toNat + sz ≤ STACK_MEM_HI.toNat → off.toNat + 8 ≤ sz →
      AccMemUnchanged st (st.writeU64 (base + off) v) := by
    intro base off v sz st hSub hFit x hx
    have hHi := STACK_MEM_HI.toNat_lt
    have hNW : (base + off).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    exact mem_writeU64_outside_span st (base + off) x v hNW fun hin => hx (hStackWrite base off 8 sz hSub hFit (by decide) x hin)
  have hStackStore8 : ∀ (base off : UInt64) (v : UInt8) (sz : Nat) (st : SvmState),
      base.toNat + sz ≤ STACK_MEM_HI.toNat → off.toNat + 1 ≤ sz →
      AccMemUnchanged st (st.writeU8 (base + off) v) := by
    intro base off v sz st hSub hFit x hx
    exact mem_writeU8_outside st (base + off) x v fun hin => hx (hStackWrite base off 1 sz hSub hFit (by decide) x hin)
  have h8u : (8 : UInt64).toNat = 8 := rfl
  have h40u : (40 : UInt64).toNat = 40 := rfl
  have hAlign8  : ((8  : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 8  := by decide
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [bind_ok_iff] at hR30; rcases hR30 with ⟨mktArr, sM1, hAl1, hR31⟩
  rw [stackAlloc_ok_iff] at hAl1; rcases hAl1 with ⟨hMktArrEq, hsM1⟩; rw [hAlign8] at hMktArrEq
  have hGePre8 : (8 : UInt64).toNat ≤ sPre.stackSp.toNat := by have := hSpPre.1; omega
  have hMktArr8 : mktArr.toNat + 8 ≤ STACK_MEM_HI.toNat := by
    rw [hMktArrEq, u64_sub_toNat_noWrap hGePre8, h8u]; have := hSpPre.1; have := hSpPre.2; omega
  rw [bind_ok_iff] at hR31; rcases hR31 with ⟨_, sM2, hStM0, hR32⟩; rw [storeU64_ok_iff] at hStM0
  rw [bind_ok_iff] at hR32; rcases hR32 with ⟨freshCtx, sF0, hAl2, hR33⟩
  rw [stackAlloc_ok_iff] at hAl2; rcases hAl2 with ⟨hFreshEq, hsF0⟩; rw [hAlign40] at hFreshEq
  have hSpM2 : StackRoom sM2 4088 := by
    have hEqSp : sM2.stackSp = sPre.stackSp - 8 := by rw [hStM0, hsM1]; simp only [writeU64_stackSp]; exact hMktArrEq
    exact ⟨by rw [hEqSp, u64_sub_toNat_noWrap hGePre8, h8u]; have := hSpPre.1; omega,
           by rw [hEqSp, u64_sub_toNat_noWrap hGePre8, h8u]; have := hSpPre.2; omega⟩
  have hGeM2_40 : (40 : UInt64).toNat ≤ sM2.stackSp.toNat := by have := hSpM2.1; omega
  have hFresh40 : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [hFreshEq, u64_sub_toNat_noWrap hGeM2_40, h40u]; have := hSpM2.1; have := hSpM2.2; omega
  rw [bind_ok_iff] at hR33; rcases hR33 with ⟨_, sF1, hStF0, hR34⟩; rw [storeU64_ok_iff] at hStF0
  rw [bind_ok_iff] at hR34; rcases hR34 with ⟨_, sF2, hStF1, hR35⟩; rw [storeU64_ok_iff] at hStF1
  rw [bind_ok_iff] at hR35; rcases hR35 with ⟨_, sF3, hStF2, hR36⟩; rw [storeU64_ok_iff] at hStF2
  rw [bind_ok_iff] at hR36; rcases hR36 with ⟨_, sF4, hStF3, hR37⟩; rw [storeU64_ok_iff] at hStF3
  rw [bind_ok_iff] at hR37; rcases hR37 with ⟨_, sF5, hStF4, hR38⟩; rw [storeU64_ok_iff] at hStF4
  rw [bind_ok_iff] at hR38; rcases hR38 with ⟨args, sA0, hAl3, hR39⟩
  rw [stackAlloc_ok_iff] at hAl3; rcases hAl3 with ⟨hArgsEq, hsA0⟩; rw [hAlign40] at hArgsEq
  have hSpF5 : StackRoom sF5 4048 := by
    have hEqSp : sF5.stackSp = sM2.stackSp - 40 := by
      rw [hStF4, hStF3, hStF2, hStF1, hStF0, hsF0]; simp only [writeU64_stackSp]; exact hFreshEq
    exact ⟨by rw [hEqSp, u64_sub_toNat_noWrap hGeM2_40, h40u]; have := hSpM2.1; omega,
           by rw [hEqSp, u64_sub_toNat_noWrap hGeM2_40, h40u]; have := hSpM2.2; omega⟩
  have hGeF5_40 : (40 : UInt64).toNat ≤ sF5.stackSp.toNat := by have := hSpF5.1; omega
  have hArgs40 : args.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [hArgsEq, u64_sub_toNat_noWrap hGeF5_40, h40u]; have := hSpF5.1; have := hSpF5.2; omega
  rw [bind_ok_iff] at hR39; rcases hR39 with ⟨_, sA1, hStA0, hR40⟩; rw [storeU64_ok_iff] at hStA0
  rw [bind_ok_iff] at hR40; rcases hR40 with ⟨_, sA2, hStA1, hR41⟩; rw [storeU64_ok_iff] at hStA1
  rw [bind_ok_iff] at hR41; rcases hR41 with ⟨_, sA3, hStA2, hR42⟩; rw [storeU8_ok_iff] at hStA2
  rw [bind_ok_iff] at hR42; rcases hR42 with ⟨_, sA4, hStA3, hR43⟩; rw [storeU64_ok_iff] at hStA3
  rw [bind_ok_iff] at hR43; rcases hR43 with ⟨_, sA5, hStA4, hR44⟩; rw [storeU64_ok_iff] at hStA4
  rw [bind_ok_iff] at hR44; rcases hR44 with ⟨_, sArgs, hStA5, hCore⟩; rw [storeU64_ok_iff] at hStA5
  have hAccArgs : AccMemUnchanged sPre sArgs := by
    have h01 : AccMemUnchanged sPre sM1 := fun _ _ => by rw [hsM1]
    have h12 : AccMemUnchanged sM1 sM2 := by rw [hStM0]; exact hStackStore64 mktArr 0 _ 8 sM1 hMktArr8 (by decide)
    have h2f : AccMemUnchanged sM2 sF0 := fun _ _ => by rw [hsF0]
    have hf1 : AccMemUnchanged sF0 sF1 := by rw [hStF0]; exact hStackStore64 freshCtx 0 _ 40 sF0 hFresh40 (by decide)
    have hf2 : AccMemUnchanged sF1 sF2 := by rw [hStF1]; exact hStackStore64 freshCtx 8 _ 40 sF1 hFresh40 (by decide)
    have hf3 : AccMemUnchanged sF2 sF3 := by rw [hStF2]; exact hStackStore64 freshCtx 16 _ 40 sF2 hFresh40 (by decide)
    have hf4 : AccMemUnchanged sF3 sF4 := by rw [hStF3]; exact hStackStore64 freshCtx 24 _ 40 sF3 hFresh40 (by decide)
    have hf5 : AccMemUnchanged sF4 sF5 := by rw [hStF4]; exact hStackStore64 freshCtx 32 _ 40 sF4 hFresh40 (by decide)
    have h5a : AccMemUnchanged sF5 sA0 := fun _ _ => by rw [hsA0]
    have ha1 : AccMemUnchanged sA0 sA1 := by rw [hStA0]; exact hStackStore64 args 0 _ 40 sA0 hArgs40 (by decide)
    have ha2 : AccMemUnchanged sA1 sA2 := by rw [hStA1]; exact hStackStore64 args 8 _ 40 sA1 hArgs40 (by decide)
    have ha3 : AccMemUnchanged sA2 sA3 := by rw [hStA2]; exact hStackStore8 args 9 _ 40 sA2 hArgs40 (by decide)
    have ha4 : AccMemUnchanged sA3 sA4 := by rw [hStA3]; exact hStackStore64 args 16 _ 40 sA3 hArgs40 (by decide)
    have ha5 : AccMemUnchanged sA4 sA5 := by rw [hStA4]; exact hStackStore64 args 24 _ 40 sA4 hArgs40 (by decide)
    have ha6 : AccMemUnchanged sA5 sArgs := by rw [hStA5]; exact hStackStore64 args 32 _ 40 sA5 hArgs40 (by decide)
    exact (((((((((((((h01.trans h12).trans h2f).trans hf1).trans hf2).trans hf3).trans hf4).trans hf5).trans h5a).trans ha1).trans ha2).trans ha3).trans ha4).trans ha5).trans ha6
  have hSpArgs : StackRoom sArgs 4008 := by
    have hEqSp : sArgs.stackSp = sF5.stackSp - 40 := by
      rw [hStA5, hStA4, hStA3, hStA2, hStA1, hStA0, hsA0]; simp only [writeU64_stackSp, writeU8_stackSp]; exact hArgsEq
    exact ⟨by rw [hEqSp, u64_sub_toNat_noWrap hGeF5_40, h40u]; have := hSpF5.1; omega,
           by rw [hEqSp, u64_sub_toNat_noWrap hGeF5_40, h40u]; have := hSpF5.2; omega⟩
  have hArgsNW : ∀ o : UInt64, o.toNat + 8 ≤ 40 → (args + o).toNat = args.toNat + o.toNat ∧ (args + o).toNat + 8 ≤ 2 ^ 64 := by
    intro o ho; have hHi := STACK_MEM_HI.toNat_lt
    have h1 : (args + o).toNat = args.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact ⟨h1, by omega⟩
  have hArgsDisj : ∀ o1 w1 o2 w2 : UInt64, o1.toNat + w1.toNat ≤ 40 → o2.toNat + w2.toNat ≤ 40 →
      (o1.toNat + w1.toNat ≤ o2.toNat ∨ o2.toNat + w2.toNat ≤ o1.toNat) →
      ∀ x, inSpan (args + o1) w1 x → ¬ inSpan (args + o2) w2 x := by
    intro o1 w1 o2 w2 h1 h2 hd x hx1 hx2
    have hHi := STACK_MEM_HI.toNat_lt
    have ha1 : (args + o1).toNat = args.toNat + o1.toNat := u64_add_toNat_noWrap (by omega)
    have ha2 : (args + o2).toNat = args.toNat + o2.toNat := u64_add_toNat_noWrap (by omega)
    unfold inSpan at hx1 hx2; rw [ha1] at hx1; rw [ha2] at hx2; omega
  have hArgsQty : sArgs.readU64 (args + 16) = qty := by
    have hEq := readU64_eq_of_memEqRange (s1 := sArgs) (s2 := sA4) (hArgsNW 16 (by decide)).2 fun x hx => by
      rw [hStA5, mem_writeU64_outside_span _ _ x _ (hArgsNW 32 (by decide)).2 (hArgsDisj 16 8 32 8 (by decide) (by decide) (by decide) x hx),
          hStA4, mem_writeU64_outside_span _ _ x _ (hArgsNW 24 (by decide)).2 (hArgsDisj 16 8 24 8 (by decide) (by decide) (by decide) x hx)]
    rw [hEq, hStA3, SvmState.readU64_writeU64_same]
  have hArgsExec : sArgs.readU64 (args + 24) = execPrice := by
    have hEq := readU64_eq_of_memEqRange (s1 := sArgs) (s2 := sA5) (hArgsNW 24 (by decide)).2 fun x hx => by
      rw [hStA5, mem_writeU64_outside_span _ _ x _ (hArgsNW 32 (by decide)).2 (hArgsDisj 24 8 32 8 (by decide) (by decide) (by decide) x hx)]
    rw [hEq, hStA4, SvmState.readU64_writeU64_same]
  have hArgsAllow : sArgs.readU8 (args + 9) = 1 := by
    change sArgs.mem (args + 9) = 1
    rw [hStA5, mem_writeU64_outside_span _ _ _ _ (hArgsNW 32 (by decide)).2 (hArgsDisj 9 1 32 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
        hStA4, mem_writeU64_outside_span _ _ _ _ (hArgsNW 24 (by decide)).2 (hArgsDisj 9 1 24 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
        hStA3, mem_writeU64_outside_span _ _ _ _ (hArgsNW 16 (by decide)).2 (hArgsDisj 9 1 16 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
        hStA2, mem_writeU8_same]
  have hArgsMode : sArgs.readU8 (args + 8) = mode := by
    have hEq : sArgs.readU8 (args + 8) = sA2.readU8 (args + 8) := by
      change sArgs.mem (args + 8) = sA2.mem (args + 8)
      rw [hStA5, mem_writeU64_outside_span _ _ _ _ (hArgsNW 32 (by decide)).2 (hArgsDisj 8 1 32 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
          hStA4, mem_writeU64_outside_span _ _ _ _ (hArgsNW 24 (by decide)).2 (hArgsDisj 8 1 24 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
          hStA3, mem_writeU64_outside_span _ _ _ _ (hArgsNW 16 (by decide)).2 (hArgsDisj 8 1 16 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
          hStA2, mem_writeU8_ne _ _ _ _ fun hEq' => hArgsDisj 8 1 9 1 (by decide) (by decide) (by decide) _ (inSpan_self_one _) (by rw [← hEq']; exact inSpan_self_one _)]
    rw [hEq, hStA1, readU8_writeU64_same_b sA1 (args + 8) mode.toUInt64 (hArgsNW 8 (by decide)).2]
    exact UInt8.toNat_inj.mp (by rw [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt mode.toNat_lt])
  have hMktEqArgs : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      sArgs.readU64 (mData + o) = sPre.readU64 (mData + o) := fun o ho =>
    hmV.memEqOutside_readU64 ho (memEqOutside_weaken hAccArgs fun _ h => Or.inl h) (fun _ _ h => h)
  have hCapEqArgs : svmMktOpenSpreadCapBps mData sArgs = svmMktOpenSpreadCapBps mData sPre := by
    unfold svmMktOpenSpreadCapBps
    rw [hMktEqArgs MktOff.imBps (by decide), hMktEqArgs MktOff.mmBps (by decide)]
  have hPostArgs : TradeCorePost dData mData fLData fSData 2232 mode qty.toNat execPrice.toNat 1 sArgs sPost := by
    by_cases hM4 : (mode == 4) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hM4)] at hCore
      have hM4Eq : mode = 4 := beq_iff_eq.mp hM4
      have hPost := kernel_tradeNettedCore_spec dData mData fLData fSData args sArgs sPost
        hdV hmV hfLV hfSV hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS (hSpArgs.mono (by omega)) hCore
      rw [hArgsQty, hArgsExec, hArgsAllow] at hPost
      rw [hM4Eq]; exact hPost
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hM4)] at hCore
      have hPost := kernel_tradeCore_spec dData mData fLData fSData args sArgs sPost
        hdV hmV hfLV hfSV hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS (hSpArgs.mono (by omega)) hCore
      rw [hArgsMode, hArgsQty, hArgsExec, hArgsAllow] at hPost
      exact hPost.mono (by omega)
  have hMemOut : memEqOutside sPost.mem sPre.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) := by
    intro x hx
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
    exact (hPostArgs.core.memOut x hx).trans (hAccArgs x (by omega))
  refine ⟨hPostArgs.cap.1, by rw [← hExecVal]; exact hExecMax, hPostArgs.cap.2.1, hMemOut, fun hm => ?_⟩
  have hCl := hPostArgs.cap.2.2.1 (Or.inl hm)
  rw [hMktEqArgs MktOff.markPrice (by decide), hCapEqArgs, hExecVal] at hCl
  exact hCl

/-- **Proof A, Rule 4 (`Op 11` `handleTrade` Exec-Price Clamp & Cut 9a `openCapBps`)**:
    For EVERY succeeding `Program.handleTrade` transaction on `(c, metas, signers, ix)` directly
    on the pre-state `c` and post-state `commitTx c metas signers sPost`:
    - reads `(mode, qty, execPrice)` directly from `ix` bytes (`execPrice = 0` when `ix.size < 18`),
    - enforces `0 < qty`, `execPrice ≤ MAX_PRICE`, `mode ∈ {0,1,2,3,4}`, distinct portfolios `metas[2].key ≠ metas[4].key`,
      and both owner signers `metas[3].key, metas[5].key ∈ signers`,
    - preserves live market `metas[1]` (`markPrice, imBps, mmBps, maxMoveBps`) and pins Cut 9a
      `openCapBps = imBps - mmBps` (`issue20_openSpreadCapBps_bounds`),
    - clamps `|execPrice - markPrice| ≤ ⌊markPrice * openCapBps / 10_000⌋` whenever opening/increasing
      (`mode ∈ {0, 2, 3}`) with nonzero `execPrice`. -/
theorem proofA_op11_chain_trade_exec_price_exact
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleTrade ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    6 ≤ metas.length ∧ 10 ≤ ix.size ∧
    let mode := byteArrayRead ix 1
    let qty := byteArrayReadU64 ix 2
    let execPrice := if 18 ≤ ix.size then byteArrayReadU64 ix 10 else 0
    0 < qty.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
    (mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4) ∧
    ∀ (_h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
      (h3 : 3 < metas.length) (h4 : 4 < metas.length) (h5 : 5 < metas.length),
      (metas[2]'h2).key ≠ (metas[4]'h4).key ∧
      (metas[3]'h3).key ∈ signers ∧ (metas[5]'h5).key ∈ signers ∧
      ∃ mAcct1 mAcct2 : ChainAcct,
        c.accts (metas[1]'h1).key = some mAcct1 ∧
        (commitTx c metas signers sPost).accts (metas[1]'h1).key = some mAcct2 ∧
        isLiveMktAcct df.percProgId mAcct1 ∧ isLiveMktAcct df.percProgId mAcct2 ∧
        acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
        acctMktImBps mAcct2 = acctMktImBps mAcct1 ∧
        acctMktMmBps mAcct2 = acctMktMmBps mAcct1 ∧
        acctMktMaxMoveBps mAcct2 = acctMktMaxMoveBps mAcct1 ∧
        ((acctMktMmBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
          (acctMktOpenSpreadCapBps mAcct1).toNat =
            (acctMktImBps mAcct1).toNat - (acctMktMmBps mAcct1).toNat ∧
          ((acctMktMmBps mAcct1).toNat + (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
            (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktOpenSpreadCapBps mAcct1).toNat ∧
            (acctMktMmBps mAcct1).toNat + (acctMktOpenSpreadCapBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat)) ∧
        ((mode = 0 ∨ mode = 2 ∨ mode = 3) → execPrice.toNat ≠ 0 →
          natAbsDiff execPrice.toNat (acctMktMarkPrice mAcct1).toNat ≤
            mulDivNat (acctMktMarkPrice mAcct1).toNat
              (acctMktOpenSpreadCapBps mAcct1).toNat BPS_DEN.toNat) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hProgIdEq : readPubkey sPre (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = df.percProgId :=
    serializeTx_progId_eq c metas signers ix df.percProgId hB
  unfold Program.handleTrade at hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ixSl, pidPtr⟩, sP0, hP0, hCall⟩
  obtain ⟨rfl, h6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv.parse6_ok hP0
  rw [txAccSpecs_length] at h6
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd0Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd1Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd2Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd3Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd4Ok, hCall⟩
  have hnd0 := nonDup_of_requireNonDup hB (by omega) hNd0Ok
  have hnd1 := nonDup_of_requireNonDup hB (by omega) hNd1Ok
  have hnd2 := nonDup_of_requireNonDup hB (by omega) hNd2Ok
  have hnd3 := nonDup_of_requireNonDup hB (by omega) hNd3Ok
  have hnd4 := nonDup_of_requireNonDup hB (by omega) hNd4Ok
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨ownerS, sRs, hRs, hCall⟩
  obtain ⟨hsRs, o5Idx, ho5Lt, _, hO5Eq, hndO5, ho5Key⟩ :=
    resolveDup_txAccSpecs_ok hB (progId := df.percProgId) (k := 5) (prev := 3) rfl (by omega) (by omega) hRs
  subst ownerS sRs
  have ⟨hIx10B, hCall⟩ := bind_require_ok hCall
  have hIx10 : 10 ≤ ix.size := by
    have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIx10B)
    have h10n : (10 : UInt64).toNat = 10 := rfl
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    have hSz : (UInt64.ofNat ix.size).toNat = ix.size := by have := hB.2.2; exact UInt64.toNat_ofNat_of_lt' (by omega)
    rw [hSz, h10n] at hLe; exact hLe
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, hSig3Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, hSig5Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrt0Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrt1Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrt2Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrt4Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hCall with ⟨_, hNe24Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hCm0Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hCm1Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hCm2Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hCm4Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  have hSig3 := ((prog_requireSigner_ok_iff ..).mp hSig3Ok).1
  have hSig5 := ((prog_requireSigner_ok_iff ..).mp hSig5Ok).1
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (by omega) hnd1
    ((prog_requireWritable_ok_iff ..).mp hWrt1Ok).1
  have hK24 : (metas[2]'(by omega)).key ≠ (metas[4]'(by omega)).key := by
    have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd2
    have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd4
    have hNe := ((prog_requireKeyNe_ok_iff ..).mp hNe24Ok).1
    rw [hI2.2.2.2.1, hI4.2.2.2.1] at hNe; exact hNe
  have hInSig3 : (metas[3]'(by omega)).key ∈ signers :=
    (serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd3).2.2.2.2.2.2.2.1.mp hSig3
  have hInSig5 : (metas[5]'(by omega)).key ∈ signers := by
    rw [← ho5Key]
    exact (serializeTx_slot_info c metas signers ix df.percProgId hB ho5Lt hndO5).2.2.2.2.2.2.2.1.mp hSig5
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm0Ok with ⟨hOwn0, hLen0, hMag0, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm1Ok with ⟨hOwn1, hLen1, hMag1, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm2Ok with ⟨hOwn2, hLen2, hMag2, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm4Ok with ⟨hOwn4, hLen4, hMag4, _⟩
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd2
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd4
  have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSz64 : UInt64.size = 2 ^ 64 := rfl
  have hOr0 : (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = DexOff.size.toNat := by
    have h := congrArg UInt64.toNat (hI0.2.2.2.2.2.2.1.symm.trans hLen0)
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hI0.2.1; omega)] at h
  have hOr1 : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = MktOff.size.toNat := by
    have h := congrArg UInt64.toNat (hI1.2.2.2.2.2.2.1.symm.trans hLen1)
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hI1.2.1; omega)] at h
  have hOr2 : (c.acctOrEmpty (metas[2]'(by omega)).key).data.size = PflOff.size.toNat := by
    have h := congrArg UInt64.toNat (hI2.2.2.2.2.2.2.1.symm.trans hLen2)
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hI2.2.1; omega)] at h
  have hOr4 : (c.acctOrEmpty (metas[4]'(by omega)).key).data.size = PflOff.size.toNat := by
    have h := congrArg UInt64.toNat (hI4.2.2.2.2.2.2.1.symm.trans hLen4)
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hI4.2.1; omega)] at h
  have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; rw [h10k] at this; omega)
  have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; rw [h10k] at this; omega)
  have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hI2.2.1; rw [h10k] at this; omega)
  have hDP4 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (by have := hI4.2.1; rw [h10k] at this; omega)
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) :=
    ⟨by rw [hDP0]; have := hI0.1; omega, by rw [hDP0]; have h := hI0.2.1; rw [hOr0] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) :=
    ⟨by rw [hDP1]; have := hI1.1; omega, by rw [hDP1]; have h := hI1.2.1; rw [hOr1] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hfLV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) :=
    ⟨by rw [hDP2]; have := hI2.1; omega, by rw [hDP2]; have h := hI2.2.1; rw [hOr2] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hfSV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) :=
    ⟨by rw [hDP4]; have := hI4.1; omega, by rw [hDP4]; have h := hI4.2.1; rw [hOr4] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hSpPre : StackRoom sPre 4096 := by unfold StackRoom; rw [hRes.1]; decide
  have hCore := op11_dispatch_core_step ACC_MEM_LO (accPtr ACC_MEM_LO specs 1) (accPtr ACC_MEM_LO specs 5)
    (afterAccsPtr ACC_MEM_LO specs + 8) (UInt64.ofNat ix.size) (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size)
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4))
    sPre sPost hdV hmV hfLV hfSV
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd0 hnd1 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd0 hnd2 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd0 hnd4 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr4]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd1 hnd2 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd1 hnd4 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr4]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd2 hnd4 (by rw [hOr2]; exact Nat.le_refl _) (by rw [hOr4]; exact Nat.le_refl _))
    hSpPre hCall
  rcases hCore with ⟨hQtyPos, hExecMax, hModeValid, hMemOut, hClamp⟩
  have hIxMode : sPre.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) = byteArrayRead ix 1 :=
    serializeTx_ix_readU8 c metas signers ix df.percProgId hB 1 (by omega)
  have hIxQty : sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 2) = byteArrayReadU64 ix 2 :=
    serializeTx_ix_readU64 c metas signers ix df.percProgId hB 2 (by omega)
  have hIx18Iff : (UInt64.ofNat ix.size >= 18) ↔ 18 ≤ ix.size := by
    have hSzIx : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' (by have := hB.2.2; omega)
    constructor
    · intro h; exact (UInt64.le_iff_toNat_le.mp h) |> fun h' => by rwa [hSzIx] at h'
    · intro h; exact UInt64.le_iff_toNat_le.mpr (by rw [hSzIx]; exact h)
  have hIxExec : (if UInt64.ofNat ix.size >= 18 then sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 10) else 0) =
      (if 18 ≤ ix.size then byteArrayReadU64 ix 10 else 0) := by
    by_cases h18 : 18 ≤ ix.size
    · have h18U : UInt64.ofNat ix.size >= 18 := hIx18Iff.mpr h18
      simp only [h18, h18U, ↓reduceIte]
      exact serializeTx_ix_readU64 c metas signers ix df.percProgId hB 10 (by omega)
    · have hn18U : ¬ (UInt64.ofNat ix.size >= 18) := fun h => h18 (hIx18Iff.mp h)
      simp only [h18, hn18U, ↓reduceIte]
  rw [hIxQty] at hQtyPos
  rw [hIxExec] at hExecMax
  rw [hIxMode] at hModeValid
  rw [hIxMode, hIxExec] at hClamp
  refine ⟨h6, hIx10, hQtyPos, hExecMax, hModeValid, fun h0 h1 h2 h3 h4 h5 => ⟨hK24, hInSig3, hInSig5, ?_⟩⟩
  have hPreM1 : ∃ mAcct1 : ChainAcct, c.accts (metas[1]'h1).key = some mAcct1 ∧ isLiveMktAcct df.percProgId mAcct1 := by
    have hMktSzPos : 0 < (c.acctOrEmpty (metas[1]'h1).key).data.size := by rw [hOr1]; decide
    obtain ⟨mAcct1, hm1⟩ : ∃ mAcct1 : ChainAcct, c.accts (metas[1]'h1).key = some mAcct1 := by
      cases hc : c.accts (metas[1]'h1).key with
      | none => exfalso; have : (c.acctOrEmpty (metas[1]'h1).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hc]; rfl
                omega
      | some a => exact ⟨a, rfl⟩
    have hOr1Eq : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hm1]
    have hm1Sz : mAcct1.data.size = MktOff.size.toNat := by rw [← hOr1Eq]; exact hOr1
    have hOwn1Eq : mAcct1.owner = df.percProgId := by
      unfold accOwner at hOwn1
      have := hI1.2.2.2.2.1; rw [hOr1Eq] at this; rw [← this, hOwn1, hProgIdEq]
    have hMag1Eq : acctMagic mAcct1 = MAGIC_MARKET := by
      have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h1 hnd1 (off := 0) (by rw [hOr1Eq, hm1Sz]; decide)
      rw [hOr1Eq] at hR; unfold acctMagic; rw [← hR]; simpa [u64_add_0] using hMag1
    exact ⟨mAcct1, hm1, hOwn1Eq, hm1Sz, hMag1Eq⟩
  rcases hPreM1 with ⟨mAcct1, hm1, hLiveM1⟩
  have hC2M := commitTx_writable_at_slot c metas signers sPost hWrt1 h1 rfl hnd1
  let mAcct2 := readChainAcctFromSlot sPost (metas[1]'h1).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (c.acctOrEmpty (metas[1]'h1).key).executable
  have hDisjSlot1 : ∀ {i : Nat} (hi : i < metas.length) (_hne : i ≠ 1)
      (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) {sz : UInt64},
      sz.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size →
      ∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) sz x := fun hi _ hnd sz hsz x hxLo hxHi =>
    slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 hi hnd1 hnd hsz hxLo hxHi
  have hHdr1Eq : ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat → sPost.mem x = sPre.mem x := fun x hxLo hxHi => by
    apply hMemOut x; rintro (hSt | hFt)
    · have := hI1.1; have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    · rcases hFt with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact hDisjSlot1 h0 (by decide) hnd0 (by rw [hOr0]; exact Nat.le_refl _) x hxLo hxHi (hdV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact hDisjSlot1 h0 (by decide) hnd0 (by rw [hOr0]; exact Nat.le_refl _) x hxLo hxHi (hdV.inSpan_sub (by decide) h)
      · exact hDisjSlot1 h0 (by decide) hnd0 (by rw [hOr0]; exact Nat.le_refl _) x hxLo hxHi (hdV.inSpan_sub (by decide) h)
      · exact hDisjSlot1 h0 (by decide) hnd0 (by rw [hOr0]; exact Nat.le_refl _) x hxLo hxHi (hdV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1]; exact Nat.le_refl _) hxLo hxHi (hmV.inSpan_sub (by decide) h)
      · exact hDisjSlot1 h2 (by decide) hnd2 (by rw [hOr2]; exact Nat.le_refl _) x hxLo hxHi (h.subset_pfl hfLV)
      · exact hDisjSlot1 h4 (by decide) hnd4 (by rw [hOr4]; exact Nat.le_refl _) x hxLo hxHi (h.subset_pfl hfSV)
  have hM2Own : mAcct2.owner = df.percProgId := by
    have h40n : ABI.accOwnerOffset.toNat = 40 := rfl
    have hOwnPtr : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 40 :=
      ownerPtr_toNat_of_lt (by have := hI1.2.1; rw [h10k] at this; omega)
    have hEqO := readPubkey_eq_of_mem_agree (by rw [hOwnPtr]; omega) fun x hx =>
      hHdr1Eq x (by unfold inSpanNat at hx; rw [hOwnPtr] at hx; omega) (by unfold inSpanNat at hx; rw [hOwnPtr] at hx; rw [hDP1]; omega)
    change readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) = df.percProgId
    unfold accOwner at hOwn1; dsimp only [specs] at hOwn1 hProgIdEq
    rw [hEqO, hOwn1, hProgIdEq]
  have hM2DL : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accDataLenOffset)).toNat = MktOff.size.toNat := by
    have h80n : ABI.accDataLenOffset.toNat = 80 := rfl
    have hDL : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 80 :=
      ptr_add_nat ABI.accDataLenOffset 80 (by have := hI1.2.1; rw [h10k] at this; omega) h80n
    have hEqDL := readU64_eq_of_mem_agree (by rw [hDL]; omega) fun x hx =>
      hHdr1Eq x (by unfold inSpanNat at hx; rw [hDL] at hx; omega) (by unfold inSpanNat at hx; rw [hDL] at hx; rw [hDP1]; omega)
    rw [hEqDL, hI1.2.2.2.2.2.2.1, hOr1, UInt64.toNat_ofNat_of_lt' (by decide)]
  have hM2Sz : mAcct2.data.size = MktOff.size.toNat := by
    have hS := readChainAcctFromSlot_size sPost (metas[1]'h1).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
      (c.acctOrEmpty (metas[1]'h1).key).executable
    change mAcct2.data.size = (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accDataLenOffset)).toNat at hS
    rw [hS, hM2DL]
  have hDisjDM := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by decide) hnd0 hnd1 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _)
  have hDisjML := slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h2 (by decide) hnd1 hnd2 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr2]; exact Nat.le_refl _)
  have hDisjMS := slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h4 (by decide) hnd1 hnd4 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr4]; exact Nat.le_refl _)
  have hM2Mag : acctMagic mAcct2 = MAGIC_MARKET := by
    unfold acctMagic
    have hR := readChainAcctFromSlot_readU32 sPost (metas[1]'h1).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
      (c.acctOrEmpty (metas[1]'h1).key).executable 0 (by rw [hM2DL]; decide) (by have := hI1.2.1; rw [h10k] at this; omega)
    change byteArrayReadU32 mAcct2.data 0 = sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) at hR
    have hEq32 : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) =
        sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) := by
      have hNW := (hmV.off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
      refine readU32_eq_of_mem_agree hNW fun x hx => hMemOut x ?_
      have hxM4 : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) 4 x := by
        unfold inSpanNat at hx; rw [u64_add_0] at hx; unfold inSpan; have : (4 : UInt64).toNat = 4 := rfl; omega
      have hxM : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size x :=
        hmV.inSpan_sub (off := 0) (w := 4) (by decide) (by simpa [u64_add_0] using hxM4)
      have hGe4 : ∀ {off : UInt64}, off.toNat + 8 ≤ MktOff.size.toNat → 4 ≤ off.toNat →
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + off) 8 x := fun {off} hFit hGe => by
        intro hIn
        unfold inSpan at hIn hxM4; have hN := (hmV.off_noWrap (off := off) (w := 8) hFit (by decide)).1
        have : (4 : UInt64).toNat = 4 := rfl; rw [hN] at hIn; omega
      rintro (hSt | hFt)
      · have := hmV.1; unfold inSpan at hxM; omega
      · rcases hFt with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint hDisjDM hxM (hdV.inSpan_sub (by decide) h)
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact not_inSpan_of_spansDisjoint hDisjDM hxM (hdV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjDM hxM (hdV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint hDisjDM hxM (hdV.inSpan_sub (by decide) h)
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact hGe4 (by decide) (by decide) h
        · exact not_inSpan_of_spansDisjoint hDisjML (h.subset_pfl hfLV) hxM
        · exact not_inSpan_of_spansDisjoint hDisjMS (h.subset_pfl hfSV) hxM
    rw [hR, hEq32]; simpa [u64_add_0] using hMag1
  have hPreMktRd : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + o) = byteArrayReadU64 mAcct1.data o.toNat :=
    fun o ho => slot_rdU64 (progId := df.percProgId) hB h1 hnd1 hm1 o (by rw [hLiveM1.2.1]; exact ho)
  have hPostMktRd : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      byteArrayReadU64 mAcct2.data o.toNat = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + o) := fun o ho => by
    have hR := readChainAcctFromSlot_readU64 sPost (metas[1]'h1).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
      (c.acctOrEmpty (metas[1]'h1).key).executable o.toNat (by rw [hM2DL]; exact ho) (by have := hI1.2.1; rw [h10k] at this; omega)
    simpa [UInt64.ofNat_toNat] using hR
  have hMpEq : acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 :=
    (hPostMktRd MktOff.markPrice (by decide)).trans
      ((TradeCoreFootprint.preserves_mkt_readU64 hdV hmV hfLV hfSV hDisjDM hDisjML hDisjMS (by decide) (by decide) hMemOut).trans
        (hPreMktRd MktOff.markPrice (by decide)))
  have hImEq : acctMktImBps mAcct2 = acctMktImBps mAcct1 :=
    (hPostMktRd MktOff.imBps (by decide)).trans
      ((TradeCoreFootprint.preserves_mkt_readU64 hdV hmV hfLV hfSV hDisjDM hDisjML hDisjMS (by decide) (by decide) hMemOut).trans
        (hPreMktRd MktOff.imBps (by decide)))
  have hMmEq : acctMktMmBps mAcct2 = acctMktMmBps mAcct1 :=
    (hPostMktRd MktOff.mmBps (by decide)).trans
      ((TradeCoreFootprint.preserves_mkt_readU64 hdV hmV hfLV hfSV hDisjDM hDisjML hDisjMS (by decide) (by decide) hMemOut).trans
        (hPreMktRd MktOff.mmBps (by decide)))
  have hMaxMvEq : acctMktMaxMoveBps mAcct2 = acctMktMaxMoveBps mAcct1 :=
    (hPostMktRd MktOff.maxMoveBps (by decide)).trans
      ((TradeCoreFootprint.preserves_mkt_readU64 hdV hmV hfLV hfSV hDisjDM hDisjML hDisjMS (by decide) (by decide) hMemOut).trans
        (hPreMktRd MktOff.maxMoveBps (by decide)))
  refine ⟨mAcct1, mAcct2, hm1, hC2M, hLiveM1, ⟨hM2Own, hM2Sz, hM2Mag⟩, hMpEq, hImEq, hMmEq, hMaxMvEq, ?_, ?_⟩
  · intro hMmLe
    have hCapNat : (acctMktOpenSpreadCapBps mAcct1).toNat = (acctMktImBps mAcct1).toNat - (acctMktMmBps mAcct1).toNat := by
      unfold acctMktOpenSpreadCapBps openExecSpreadCapBps
      exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hMmLe)
    refine ⟨hCapNat, fun hGap => ?_⟩
    rw [hCapNat]
    exact T7T8.issue20_openSpreadCapBps_bounds _ _ _ hGap
  · intro hm0 hEpNz
    have hPreCap : (svmMktOpenSpreadCapBps (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) sPre).toNat =
        (acctMktOpenSpreadCapBps mAcct1).toNat := by
      unfold svmMktOpenSpreadCapBps acctMktOpenSpreadCapBps openExecSpreadCapBps
      rw [hPreMktRd MktOff.imBps (by decide), hPreMktRd MktOff.mmBps (by decide)]; rfl
    have hC := hClamp hm0 hEpNz
    rwa [hPreMktRd MktOff.markPrice (by decide), hPreCap] at hC

private theorem op23_checkDistinctMkt_eq (mktArr mid j k : UInt64) (s s' : SvmState)
    (h : Program.checkDistinctMarketIdLoop mktArr mid j k s = .ok () s') : s' = s := by
  unfold Program.checkDistinctMarketIdLoop at h
  by_cases hj : j < k
  · simp only [hj, ↓reduceDIte] at h
    have h := bind_loadU64_ok (bind_loadU64_ok h)
    have ⟨_, h⟩ := bind_require_ok h
    exact op23_checkDistinctMkt_eq mktArr mid (j + 1) k s s' h
  · simp only [hj, ↓reduceDIte] at h
    rw [pure_ok_iff] at h; exact h.2
termination_by (k.toNat - j.toNat)
decreasing_by
  have hlt : j.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hj
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (j + 1).toNat = j.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := k.toNat_lt; omega)]
  omega

private theorem op23_prepLoop_rule4_spec
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    (dex pidPtr ixPtr mktArr reqBuf ctxBuf k curSlot : Ptr)
    (hK : k.toNat ≤ 8) (hLen : 6 + k.toNat ≤ metas.length)
    (hMktArrLo : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hReqBufLo : reqBuf.toNat + 416 ≤ STACK_MEM_HI.toNat)
    (hCtxLo : ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hDisjCM : ctxBuf.toNat + 56 ≤ mktArr.toNat ∨ mktArr.toNat + 64 ≤ ctxBuf.toNat)
    (hDisjCR : ctxBuf.toNat + 56 ≤ reqBuf.toNat ∨ reqBuf.toNat + 416 ≤ ctxBuf.toNat)
    (hDisjMR : mktArr.toNat + 64 ≤ reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ mktArr.toNat)
    (i : UInt64) (hi : i.toNat ≤ k.toNat)
    (ret : Ptr) (s s' : SvmState)
    (hAccEq : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (serializeTx c metas signers ix progId).mem x)
    (hCtx0 : s.readU64 (ctxBuf + 0) = AccountView.keyPtr dex)
    (hCtx8 : s.readU64 (ctxBuf + 8) = pidPtr)
    (hCtx16 : s.readU64 (ctxBuf + 16) = ixPtr)
    (hCtx24 : s.readU64 (ctxBuf + 24) = mktArr)
    (hCtx32 : s.readU64 (ctxBuf + 32) = reqBuf)
    (hCtx40 : s.readU64 (ctxBuf + 40) = k)
    (hCtx48 : s.readU64 (ctxBuf + 48) = curSlot)
    (hIxOk : ACC_MEM_LO.toNat ≤ ixPtr.toNat ∧ ixPtr.toNat + 2 + k.toNat * 18 < 2 ^ 64)
    (hProgOk : ACC_MEM_LO.toNat ≤ pidPtr.toNat ∧ pidPtr.toNat + 32 ≤ 2 ^ 64)
    (hDexOk : ACC_MEM_LO.toNat ≤ dex.toNat ∧ dex.toNat + 88 ≤ 2 ^ 64)
    (hPrev : ∀ j0 : Nat, j0 < i.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j0 * 8)) = accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j0))
    (hok : Program.prepMatcherOffersLoop (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i.toNat)) ctxBuf i s = .ok ret s') :
    ret = accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + k.toNat) ∧
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    AccMemUnchanged s s' ∧
    (∀ x : UInt64, (x.toNat < reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ x.toNat) →
      (x.toNat < mktArr.toNat + i.toNat * 8 ∨ mktArr.toNat + 64 ≤ x.toNat) → s'.mem x = s.mem x) ∧
    (∀ x : UInt64, ctxBuf.toNat ≤ x.toNat → x.toNat < ctxBuf.toNat + 56 → s'.mem x = s.mem x) ∧
    (∀ (j : Nat) (_hj1 : i.toNat ≤ j) (hj2 : j < k.toNat),
      let sOrig := serializeTx c metas signers ix progId
      let specs := txAccSpecs c metas signers
      let m := accPtr ACC_MEM_LO specs (6 + j)
      ((specs[6 + j]'(by rw [txAccSpecs_length]; omega)).isDup = false) ∧
      sOrig.mem (m + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey sOrig (AccountView.ownerPtr m) = readPubkey sOrig pidPtr ∧
      sOrig.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
      sOrig.readU32 (AccountView.dataPtr m + 0) = MAGIC_MARKET ∧
      s'.readU64 (mktArr + UInt64.ofNat (j * 8)) = m ∧
      (let mode := sOrig.readU8 (ixPtr + UInt64.ofNat (2 + j * 18))
       (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧
       0 < (sOrig.readU64 (ixPtr + UInt64.ofNat (2 + j * 18) + 2)).toNat)) := by
  let sOrig := serializeTx c metas signers ix progId
  let specs := txAccSpecs c metas signers
  have hv := hB.valid_input progId
  have hHiLt := STACK_MEM_HI.toNat_lt
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hMax10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold Program.prepMatcherOffersLoop at hok
  by_cases hLt8 : i < MAX_LEGS
  · simp only [hLt8, ↓reduceDIte] at hok
    have hok := bind_loadU64_ok hok; rw [hCtx40] at hok
    by_cases hLtK : i < k
    · simp only [hLtK, ↓reduceIte] at hok
      have hiLtK : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hLtK
      have hiM : 6 + i.toNat < metas.length := by omega
      let m := accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i.toNat)
      have hok := bind_loadU64_ok hok; rw [hCtx0] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx8] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx16] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx24] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx32] at hok
      have hok := bind_rawLoadU8_ok hok
      have ⟨hNdB, hok⟩ := bind_require_ok hok
      have hSlotLo : ACC_MEM_LO.toNat ≤ m.toNat := by
        dsimp only [m]
        rw [hv.accPtr_toNat (by rw [txAccSpecs_length]; omega)]; have := hv.aboveAccLo; omega
      have hNd : ((txAccSpecs c metas signers)[6 + i.toNat]'(by rw [txAccSpecs_length]; exact hiM)).isDup = false :=
        nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact hiM)
          (by rw [← hAccEq (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i.toNat)) (by dsimp only [m] at hSlotLo; exact hSlotLo)]
              exact beq_iff_eq.mp hNdB)
      have hInfoM := serializeTx_slot_info c metas signers ix progId hB hiM hNd
      have hmDefNat : m.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i.toNat)).toNat := rfl
      have hMktSz : MktOff.size.toNat = 464 := rfl
      have h464Le : MktOff.size.toNat ≤ (c.acctOrEmpty (metas[6 + i.toNat]'hiM).key).data.size ∨ True := Or.inr trivial
      have hEqRd64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → s.readU64 p = sOrig.readU64 p :=
        fun p h1 h2 => readU64_eq_of_mem_agree h2 fun x hx => hAccEq x (by unfold inSpanNat at hx; omega)
      have hEqPk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey s p = readPubkey sOrig p :=
        fun p h1 h2 => readPubkey_eq_of_mem_agree h2 fun x hx => hAccEq x (by unfold inSpanNat at hx; omega)
      rcases bind_pureM_ok (pureM_prog_requireWritable _) hok with ⟨_, hWrtOk, hok⟩
      have hWrtOrig : sOrig.mem (m + ABI.accIsWritableOffset) ≠ 0 := by
        have hW := ((prog_requireWritable_ok_iff ..).mp hWrtOk).1
        have h2 : (m + ABI.accIsWritableOffset).toNat = m.toNat + 2 :=
          ptr_add_nat ABI.accIsWritableOffset 2 (by rw [hmDefNat]; have := hInfoM.2.1; rw [hMax10k] at this; omega) rfl
        rwa [← hAccEq (m + ABI.accIsWritableOffset) (by omega)]
      rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hok with ⟨_, hCh, hok⟩
      rcases (prog_checkOwnedMagic_ok_iff ..).mp hCh with ⟨hOwnS, hLenS, hMagS, _⟩
      have hOwnPtr : (AccountView.ownerPtr m).toNat = m.toNat + 40 :=
        ownerPtr_toNat_of_lt (by rw [hmDefNat]; have := hInfoM.2.1; rw [hMax10k] at this; omega)
      have hDL80 : (m + ABI.accDataLenOffset).toNat = m.toNat + 80 :=
        ptr_add_nat ABI.accDataLenOffset 80 (by rw [hmDefNat]; have := hInfoM.2.1; rw [hMax10k] at this; omega) rfl
      have hOwnOrig : readPubkey sOrig (AccountView.ownerPtr m) = readPubkey sOrig pidPtr := by
        rw [← hEqPk (AccountView.ownerPtr m) (by omega) (by rw [hmDefNat] at hOwnPtr; have := hInfoM.2.1; rw [hMax10k] at this; omega)]
        exact hOwnS.trans (hEqPk _ hProgOk.1 hProgOk.2)
      have hLenOrig : sOrig.readU64 (m + ABI.accDataLenOffset) = MktOff.size := by
        rw [← hEqRd64 _ (by omega) (by rw [hmDefNat] at hDL80; have := hInfoM.2.1; rw [hMax10k] at this; omega)]; exact hLenS
      have hMagOrig : sOrig.readU32 (AccountView.dataPtr m + 0) = MAGIC_MARKET := by
        have hDP_m : (AccountView.dataPtr m).toNat = m.toNat + 88 :=
          dataPtr_toNat_of_lt (by rw [hmDefNat]; have := hInfoM.2.1; rw [hMax10k] at this; omega)
        rw [← readU32_eq_of_mem_agree (s1 := s) (s2 := sOrig) (by rw [u64_add_0, hDP_m, hmDefNat]; have := hInfoM.2.1; rw [hMax10k] at this; omega)
          fun x hx => hAccEq x (by unfold inSpanNat at hx; rw [u64_add_0, hDP_m] at hx; omega)]; exact hMagS
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hok with ⟨_, _, hok⟩
      have hok := bind_loadU64_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sDist, hDistOk, hok⟩
      have hDistEq := op23_checkDistinctMkt_eq mktArr _ 0 i s sDist hDistOk
      subst sDist
      have hi8 : (i * 8).toNat = i.toNat * 8 := by
        rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hMktI : (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 := by
        rw [u64_add_toNat_noWrap (by rw [hi8]; omega), hi8]
      have hMktNW : (mktArr + i * 8).toNat + 8 ≤ 2 ^ 64 := by rw [hMktI]; omega
      stepStore64 hok
      let s1 := s.writeU64 (mktArr + i * 8) m
      have mMktI : ∀ x : UInt64, ¬ inSpan (mktArr + i * 8) 8 x → s1.mem x = s.mem x := fun x hx =>
        mem_writeU64_outside_span _ _ x _ hMktNW hx
      have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      have ⟨hModeQty, hok⟩ := bind_require_ok hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      have hi48 : (i * 48).toNat = i.toNat * 48 := by
        rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hROff : (reqBuf + 32 + i * 48).toNat = reqBuf.toNat + 32 + i.toNat * 48 := by
        have h32 : (reqBuf + 32).toNat = reqBuf.toNat + 32 :=
          u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
        rw [u64_add_toNat_noWrap (by omega), h32, hi48]
      have hROffAdd : ∀ c : UInt64, c.toNat ≤ 48 →
          (reqBuf + 32 + i * 48 + c).toNat = reqBuf.toNat + 32 + i.toNat * 48 + c.toNat :=
        fun c hc => by rw [u64_add_toNat_noWrap (by omega), hROff]
      have hStoreU8 : ∀ (st : SvmState) (off : UInt64) (v : UInt8), off.toNat < 48 →
          let st' := st.writeU8 (reqBuf + 32 + i * 48 + off) v
          st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler ∧
          ∀ x : UInt64, (x.toNat < reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ x.toNat) → st'.mem x = st.mem x := by
        intro st off v hoff; refine ⟨rfl, rfl, fun x hx => ?_⟩
        exact mem_writeU8_ne _ _ x _ fun he => by
          have := congrArg UInt64.toNat he; rw [hROffAdd off (by omega)] at this; omega
      have hStoreU64 : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 48 →
          let st' := st.writeU64 (reqBuf + 32 + i * 48 + off) v
          st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler ∧
          ∀ x : UInt64, (x.toNat < reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ x.toNat) → st'.mem x = st.mem x := by
        intro st off v hoff
        have hNW : (reqBuf + 32 + i * 48 + off).toNat + 8 ≤ 2 ^ 64 := by rw [hROffAdd off (by omega)]; omega
        refine ⟨rfl, rfl, fun x hx => mem_writeU64_outside_span _ _ x _ hNW fun hin => ?_⟩
        unfold inSpan at hin; rw [hROffAdd off (by omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, hs2, hok⟩; rw [storeU8_ok_iff] at hs2
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hs3, hok⟩; rw [storeU8_ok_iff] at hs3
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hs4, hok⟩; rw [storeU8_ok_iff] at hs4
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s5, hs5, hok⟩; rw [storeU64_ok_iff] at hs5
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s6, hs6, hok⟩; rw [storeU64_ok_iff] at hs6
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s7, hs7, hok⟩; rw [storeU64_ok_iff] at hs7
      have hok := bind_loadU64_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s8, hs8, hok⟩; rw [storeU64_ok_iff] at hs8
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s9, hs9, hok⟩; rw [storeU64_ok_iff] at hs9
      have hR8_0 := hStoreU8 s1 0
      have hR8_1 := hStoreU8 s2 1
      have hR8_2 := hStoreU8 s3 2
      have hR64_8 := hStoreU64 s4 8
      have hR64_16 := hStoreU64 s5 16
      have hR64_24 := hStoreU64 s6 24
      have hR64_32 := hStoreU64 s7 32
      have hR64_40 := hStoreU64 s8 40
      have hS9Frame : ∀ x : UInt64, (x.toNat < reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ x.toNat) → s9.mem x = s1.mem x := fun x hx => by
        rw [hs9, (hR64_40 _ (by decide)).2.2 x hx, hs8, (hR64_32 _ (by decide)).2.2 x hx,
            hs7, (hR64_24 _ (by decide)).2.2 x hx, hs6, (hR64_16 _ (by decide)).2.2 x hx,
            hs5, (hR64_8 _ (by decide)).2.2 x hx, hs4, (hR8_2 _ (by decide)).2.2 x hx,
            hs3, (hR8_1 _ (by decide)).2.2 x hx, hs2, (hR8_0 _ (by decide)).2.2 x hx]
      have hS9Sp : s9.stackSp = s.stackSp := by rw [hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]; rfl
      have hS9Cpi : s9.cpiHandler = s.cpiHandler := by rw [hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]; rfl
      have mMktI_out : ∀ x : UInt64, (x.toNat < mktArr.toNat + i.toNat * 8 ∨ mktArr.toNat + i.toNat * 8 + 8 ≤ x.toNat) →
          s1.mem x = s.mem x := fun x hx => mMktI x fun hin => by unfold inSpan at hin; rw [hMktI] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega
      have hS9Acc : AccMemUnchanged s s9 := fun x hx => by
        rw [hS9Frame x (Or.inr (by omega)), mMktI_out x (Or.inr (by omega))]
      have hS9Orig : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s9.mem x = sOrig.mem x := fun x hx =>
        (hS9Acc x (by omega)).trans (hAccEq x hx)
      rw [bind_ok_iff] at hok; rcases hok with ⟨nxt, s10, hNxt, hok⟩
      have hs10 : s10 = s9 := PureM.nextCursor m s9 nxt s10 hNxt
      subst s10
      have hNxtEq : nxt = accPtr ACC_MEM_LO specs (6 + (i + 1).toNat) := by
        have hNxtOrig : AccountView.nextCursor m sOrig = .ok (accPtr ACC_MEM_LO specs (6 + i.toNat + 1)) sOrig :=
          hv.nextCursor_at (k := 6 + i.toNat) (by rw [txAccSpecs_length]; exact hiM)
        rw [nextCursor_ok_iff] at hNxt hNxtOrig
        have hEqU8 : s9.readU8 m = sOrig.readU8 m := hS9Orig m hSlotLo
        have hEqDL : s9.readU64 (m + ABI.accDataLenOffset) = sOrig.readU64 (m + ABI.accDataLenOffset) :=
          readU64_eq_of_mem_agree (by rw [hDL80]; omega) fun x hx => hS9Orig x (by unfold inSpanNat at hx; rw [hDL80] at hx; omega)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
        rw [hi1, ← Nat.add_assoc, hNxt.2, hEqU8, hEqDL, ← hNxtOrig.2]
      subst hNxtEq
      have hS9Ctx : ∀ x : UInt64, ctxBuf.toNat ≤ x.toNat → x.toNat < ctxBuf.toNat + 56 → s9.mem x = s.mem x := fun x hx1 hx2 => by
        rw [hS9Frame x (by rcases hDisjCR with h | h <;> omega),
            mMktI_out x (by rcases hDisjCM with h | h <;> omega)]
      have hCtxRd : ∀ o : UInt64, o.toNat + 8 ≤ 56 → s9.readU64 (ctxBuf + o) = s.readU64 (ctxBuf + o) := fun o ho =>
        readU64_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx =>
          hS9Ctx x (by unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by omega)] at hx; omega)
            (by unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by omega)] at hx; omega)
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
      have hOf : UInt64.ofNat (i.toNat * 8) = i * 8 :=
        UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hi8])
      have hPrev9 : ∀ j0 : Nat, j0 < (i + 1).toNat →
          s9.readU64 (mktArr + UInt64.ofNat (j0 * 8)) = accPtr ACC_MEM_LO specs (6 + j0) := fun j0 hj0 => by
        by_cases hEqJ : j0 = i.toNat
        · subst hEqJ
          have hRd9 : s9.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) = s1.readU64 (mktArr + i * 8) := by
            rw [hOf]; apply readU64_eq_of_mem_agree hMktNW; intro x hx
            exact hS9Frame x (by unfold inSpanNat at hx; rw [hMktI] at hx; rcases hDisjMR with h | h <;> omega)
          exact hRd9.trans (by dsimp only [s1]; exact SvmState.readU64_writeU64_same _ _ _)
        · have hj0Lt : j0 < i.toNat := by omega
          have hRd9 : s9.readU64 (mktArr + UInt64.ofNat (j0 * 8)) = s.readU64 (mktArr + UInt64.ofNat (j0 * 8)) := by
            have hA : (mktArr + UInt64.ofNat (j0 * 8)).toNat = mktArr.toNat + j0 * 8 := u64_add_ofNat_toNat_noWrap (by omega)
            apply readU64_eq_of_mem_agree (by rw [hA]; omega); intro x hx
            unfold inSpanNat at hx; rw [hA] at hx
            rw [hS9Frame x (by rcases hDisjMR with h | h <;> omega), mMktI_out x (by omega)]
          exact hRd9.trans (hPrev j0 hj0Lt)
      have hRec := op23_prepLoop_rule4_spec hB dex pidPtr ixPtr mktArr reqBuf ctxBuf k curSlot
        hK hLen hMktArrLo hReqBufLo hCtxLo hDisjCM hDisjCR hDisjMR
        (i + 1) (by omega) ret s9 s' hS9Orig
        ((hCtxRd 0 (by decide)).trans hCtx0) ((hCtxRd 8 (by decide)).trans hCtx8)
        ((hCtxRd 16 (by decide)).trans hCtx16) ((hCtxRd 24 (by decide)).trans hCtx24)
        ((hCtxRd 32 (by decide)).trans hCtx32) ((hCtxRd 40 (by decide)).trans hCtx40)
        ((hCtxRd 48 (by decide)).trans hCtx48) hIxOk hProgOk hDexOk hPrev9 hok
      rcases hRec with ⟨hRet, hSpR, hCpR, hAccR, hReqR, hCtxR, hAllR⟩
      refine ⟨hRet, hSpR.trans hS9Sp, hCpR.trans hS9Cpi,
        fun x hx => (hAccR x hx).trans (hS9Acc x hx),
        fun x hx1 hx2 => (hReqR x hx1 (by rw [hi1]; omega)).trans ((hS9Frame x hx1).trans (mMktI_out x (by omega))),
        fun x hx1 hx2 => (hCtxR x hx1 hx2).trans (hS9Ctx x hx1 hx2),
        fun j hj1 hj2 => ?_⟩
      by_cases hEqJ : j = i.toNat
      · subst hEqJ
        have hMktEq : s'.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) = m := by
          have hA : (mktArr + UInt64.ofNat (i.toNat * 8)).toNat = mktArr.toNat + i.toNat * 8 := u64_add_ofNat_toNat_noWrap (by omega)
          have hRd9 : s9.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) = m := by
            rw [hOf]
            exact (readU64_eq_of_mem_agree hMktNW fun x hx =>
              hS9Frame x (by unfold inSpanNat at hx; rw [hMktI] at hx; rcases hDisjMR with h | h <;> omega)).trans
                (by dsimp only [s1]; exact SvmState.readU64_writeU64_same _ _ _)
          have hRdS' : s'.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) = s9.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) :=
            readU64_eq_of_mem_agree (by rw [hA]; omega) fun x hx => by
              unfold inSpanNat at hx; rw [hA] at hx
              exact hReqR x (by rcases hDisjMR with h | h <;> omega) (Or.inl (by rw [hi1]; omega))
          exact hRdS'.trans hRd9
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hModeQty
        have hIxOff : (2 + i * 18).toNat = 2 + i.toNat * 18 := by
          have h18 : (i * 18).toNat = i.toNat * 18 := by
            rw [UInt64.toNat_mul, show (18 : UInt64).toNat = 18 from rfl, Nat.mod_eq_of_lt (by omega)]
          rw [u64_add_toNat_noWrap (by have : (2 : UInt64).toNat = 2 := rfl; omega), show (2 : UInt64).toNat = 2 from rfl, h18]
        have hIxOf : UInt64.ofNat (2 + i.toNat * 18) = 2 + i * 18 :=
          UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hIxOff])
        have hModeOrig : sOrig.readU8 (ixPtr + UInt64.ofNat (2 + i.toNat * 18)) = s1.readU8 (ixPtr + (2 + i * 18)) := by
          rw [hIxOf]; unfold SvmState.readU8
          have hP : (ixPtr + (2 + i * 18)).toNat = ixPtr.toNat + 2 + i.toNat * 18 := by
            rw [u64_add_toNat_noWrap (by rw [hIxOff]; omega), hIxOff]; omega
          rw [mMktI_out _ (by omega), hAccEq _ (by omega)]
        have hQtyOrig : sOrig.readU64 (ixPtr + UInt64.ofNat (2 + i.toNat * 18) + 2) = s1.readU64 (ixPtr + (2 + i * 18 + 2)) := by
          rw [hIxOf, u64_add_assoc]
          have hA2 : (2 + i * 18 + 2).toNat = 2 + i.toNat * 18 + 2 := by
            rw [u64_add_toNat_noWrap (by have : (2 : UInt64).toNat = 2 := rfl; omega), hIxOff, show (2 : UInt64).toNat = 2 from rfl]
          have hP : (ixPtr + (2 + i * 18 + 2)).toNat = ixPtr.toNat + 2 + i.toNat * 18 + 2 := by
            rw [u64_add_toNat_noWrap (by omega), hA2]; omega
          exact (readU64_eq_of_mem_agree (by rw [hP]; omega) fun x hx => by
            unfold inSpanNat at hx; rw [hP] at hx
            exact (hAccEq x (by omega)).symm.trans (mMktI_out x (by omega)).symm)
        refine ⟨hNd, hWrtOrig, hOwnOrig, hLenOrig, hMagOrig, hMktEq, ?_, ?_⟩
        · rw [hModeOrig]; rcases hModeQty.1 with (h0 | h1') | h4
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1')
          · exact Or.inr (Or.inr h4)
        · rw [hQtyOrig]; exact UInt64.lt_iff_toNat_lt.mp hModeQty.2
      · exact hAllR j (by rw [hi1]; omega) hj2
    · simp only [hLtK, ↓reduceIte, pure_ok_iff] at hok
      rcases hok with ⟨rfl, hs'⟩; subst s'
      have hEqIK : i.toNat = k.toNat := by
        have hNotLt : ¬ i.toNat < k.toNat := fun h => hLtK (UInt64.lt_iff_toNat_lt.mpr h)
        omega
      rw [hEqIK]
      exact ⟨rfl, rfl, rfl, AccMemUnchanged.refl _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun j hj1 hj2 => by omega⟩
  · simp only [hLt8, ↓reduceDIte, pure_ok_iff] at hok
    rcases hok with ⟨rfl, hs'⟩; subst s'
    have hEqIK : i.toNat = k.toNat := by
      have hNotLt : ¬ i.toNat < 8 := fun h => hLt8 (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    rw [hEqIK]
    exact ⟨rfl, rfl, rfl, AccMemUnchanged.refl _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun j hj1 hj2 => by omega⟩
termination_by (MAX_LEGS.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hLt8
  have h8 : MAX_LEGS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have _hadd : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem op23_cpi_frame
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    (matcherProg matcherCtx extraAcc lpPfl reqPtr : Ptr) (packedMeta : UInt64) (s s' : SvmState)
    (hCpiEq : s.cpiHandler = hCpi)
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNInfos : (packedMeta &&& 3) = 1 ∨ (packedMeta &&& 3) = 3)
    (hReqOp : s.mem reqPtr = 2) (hReqHi : s.stackSp.toNat ≤ reqPtr.toNat)
    (hNotSelf : readPubkey s (AccountView.keyPtr matcherProg) ≠ progId)
    (hMpOk : ACC_MEM_LO.toNat ≤ matcherProg.toNat ∧ matcherProg.toNat + 88 ≤ 2 ^ 64)
    (hMcOk : ACC_MEM_LO.toNat ≤ matcherCtx.toNat ∧
      matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hExtra3 : (packedMeta &&& 3) = 3 →
      ACC_MEM_LO.toNat ≤ extraAcc.toNat ∧ extraAcc.toNat + 88 ≤ 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ lpPfl.toNat ∧ lpPfl.toNat + 88 ≤ 2 ^ 64 ∧
      readPubkey s (AccountView.keyPtr extraAcc) ≠ readPubkey s (AccountView.keyPtr matcherCtx) ∧
      readPubkey s (AccountView.keyPtr lpPfl) ≠ readPubkey s (AccountView.keyPtr matcherCtx))
    (hok : Program.cpiCallMatcher matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta s = .ok () s') :
    s'.stackSp = s.stackSp - 256 ∧
    (∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → s'.mem a = s.mem a) ∧
    (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ (matcherCtx.toNat + 40 ≤ a.toNat ∧
         a.toNat < matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240) →
      s'.mem a = s.mem a) := by
  have hHiLt := STACK_MEM_HI.toNat_lt
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  unfold Program.cpiCallMatcher at hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨buf, s0, hAl, hok⟩
  rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨hBufEq, hs0⟩; subst s0
  have hAlign256 : ((256 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 256 := by decide
  rw [hAlign256] at hBufEq; subst hBufEq
  let buf : Ptr := s.stackSp - 256
  have hBufN : buf.toNat = s.stackSp.toNat - 256 := u64_sub_toNat_noWrap (by have : (256 : UInt64).toNat = 256 := rfl; omega)
  have hBOff : ∀ c : UInt64, c.toNat ≤ 256 → (buf + c).toNat = buf.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have hBAdd : ∀ a b : UInt64, a.toNat + b.toNat ≤ 256 → (buf + a + b).toNat = buf.toNat + a.toNat + b.toNat := by
    intro a b hab; rw [u64_add_assoc, hBOff (a + b) (by rw [u64_add_toNat_noWrap (by omega)]; omega), u64_add_toNat_noWrap (by omega)]; omega
  have h40n : (40 : UInt64).toNat = 40 := rfl; have h88n : (88 : UInt64).toNat = 88 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
  have h56n : (56 : UInt64).toNat = 56 := rfl; have h112n : (112 : UInt64).toNat = 112 := rfl
  have hB40 := hBOff 40 (by decide); have hB88 := hBOff 88 (by decide)
  have hB56 := hBAdd 40 16 (by decide); have hB72 := hBAdd 40 32 (by decide)
  have hB144 := hBAdd 88 56 (by decide); have hB200 := hBAdd 88 112 (by decide)
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hM0, hok⟩
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, hI0, hok⟩
  have hM0s := writeMeta_ok_spec (buf + 40) matcherCtx 1 0 _ s1 (by omega) hM0
  have hI0s := writeAccountInfo_ok_spec (buf + 88) matcherCtx s1 s2 (by omega) hI0
  have h2Out : ∀ x : UInt64, x.toNat < buf.toNat + 40 ∨ buf.toNat + 50 ≤ x.toNat ∧ x.toNat < buf.toNat + 88 ∨ buf.toNat + 139 ≤ x.toNat → s2.mem x = s.mem x :=
    fun x hx => (hI0s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans (hM0s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega))
  have hTail : ∀ (nInfos : UInt64) (sMid : SvmState),
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sMid.mem x = s.mem x) →
      sMid.stackSp = buf → sMid.cpiHandler = hCpi →
      (∀ c : UInt64, c.toNat + 8 ≤ 51 → memReadU64 sMid.mem (buf + 88 + c) = s2.readU64 (buf + 88 + c)) →
      sMid.readU64 buf = AccountView.keyPtr matcherProg →
      sMid.readU64 (buf + 8) = buf + 40 → sMid.readU64 (buf + 16) = nInfos → sMid.readU64 (buf + 24) = reqPtr →
      (let inv := decodeCpiInvocation sMid.mem buf (buf + 88) nInfos 0 0 sMid.callerProgramId sMid.txDataAllocated
       (∀ idx info, cpiCalleeIsSigner sMid.mem inv idx info = false) ∧
       (∀ info ∈ inv.infos, cpiMetaAllowsWrite sMid.mem inv info = true →
         info = { infoPtr := buf + 88, keyPtr := memReadU64 sMid.mem (buf + 88),
                  lamportsPtr := memReadU64 sMid.mem (buf + 88 + 8), dataLen := memReadU64 sMid.mem (buf + 88 + 16),
                  dataPtr := memReadU64 sMid.mem (buf + 88 + 24), ownerPtr := memReadU64 sMid.mem (buf + 88 + 32),
                  isSigner := sMid.mem (buf + 88 + 48) != 0, isWritable := sMid.mem (buf + 88 + 49) != 0 })) →
      sysInvokeSignedC buf (buf + 88) nInfos 0 0 sMid = .ok 0 s' →
      s'.stackSp = s.stackSp - 256 ∧
      (∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → s'.mem a = s.mem a) ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ (matcherCtx.toNat + 40 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240) →
        s'.mem a = s.mem a) := by
    intro nInfos sMid hMidOut hMidSp hMidCpi hMidI0Rd64 hIx0 hIx8 hIx16 hIx24 ⟨hNoSig, hOnlyWrt⟩ hSys
    let inv := decodeCpiInvocation sMid.mem buf (buf + 88) nInfos 0 0 sMid.callerProgramId sMid.txDataAllocated
    have hInvProg : inv.progKeyPtr = AccountView.keyPtr matcherProg := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIx0
    have hInvDP : inv.dataPtr = reqPtr := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIx24
    have hNe1 : sMid.mem inv.dataPtr ≠ 1 := by rw [hInvDP, hMidOut reqPtr hReqHi, hReqOp]; decide
    have hNe18 : sMid.mem inv.dataPtr ≠ 18 := by rw [hInvDP, hMidOut reqPtr hReqHi, hReqOp]; decide
    have hDL80n : ABI.accDataLenOffset.toNat = 80 := rfl
    have hMidMcDL : sMid.readU64 (matcherCtx + ABI.accDataLenOffset) = s.readU64 (matcherCtx + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx =>
        hMidOut x (by unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by omega)] at hx; omega)
    have hMpEq : readPubkey sMid (AccountView.keyPtr matcherProg) = readPubkey s (AccountView.keyPtr matcherProg) := by
      have hKp := keyPtr_toNat_of_lt (a := matcherProg) (by omega)
      exact readPubkey_eq_of_mem_agree (by omega) fun x hx => hMidOut x (by unfold inSpanNat at hx; omega)
    have hF := cpiPolicyAgave_single_writable_no_signer_frame hPol hMidCpi hSys hInvProg hNe1 hNe18 hNoSig
      (by rw [hMpEq]; exact hNotSelf) hOnlyWrt
      (by exact (hMidI0Rd64 32 (by decide)).trans hI0s.2.2.2.2.2.2.2.2.1)
      (by exact (hMidI0Rd64 8 (by decide)).trans hI0s.2.2.2.2.2.1)
      (by rw [hMidI0Rd64 16 (by decide), hI0s.2.2.2.2.2.2.1, hMidMcDL]
          exact readU64_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by omega)]; omega)
            fun x hx => hM0s.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; rw [hB40]; rw [u64_add_toNat_noWrap (by omega)] at hx; omega))
      (by exact (hMidI0Rd64 24 (by decide)).trans hI0s.2.2.2.2.2.2.2.1)
      (callerStackHi := s.stackSp) (by dsimp only; omega) (by omega) hMcOk.1 (by rw [hMidMcDL]; exact hMcOk.2)
    rw [hMidSp, hMidMcDL] at hF
    exact ⟨hF.2.2.1, fun a ha1 ha2 => (hF.2.2.2.1 a ha1 ha2).trans (hMidOut a ha1),
      fun a ha1 ha2 => (hF.2.2.2.2 a ha1 ha2).trans (hMidOut a (by omega))⟩
  rcases hNInfos with hN1 | hN3
  · rw [hN1] at hok
    rw [ite_eq_right (fun h => absurd h (by decide : ¬ ((1 : UInt64) ≥ 2)))] at hok; dsimp only at hok
    rw [ite_eq_right (fun h => absurd h (by decide : ¬ ((1 : UInt64) == 3) = true))] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, sMid, hIx, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨rc, sSys, hSys, hReq⟩
    rw [require_ok_iff] at hReq; rcases hReq with ⟨hRc0, hs'⟩; subst sSys; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
    have hIxs := writeInstruction_ok_spec buf (AccountView.keyPtr matcherProg) (buf + 40) 1 reqPtr (packedMeta >>> 8) s2 sMid (by omega) hIx
    have hM0Sig : sMid.mem (buf + 40 + 9) = 0 := by
      have hB49 := hBAdd 40 9 (by decide); have : (9 : UInt64).toNat = 9 := rfl
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI0s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM0s.2.2.2.2.2.2.1
    apply hTail 1 sMid
      (fun x hx => (hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans (h2Out x (Or.inr (Or.inr (by omega)))))
      (hIxs.1.trans (hI0s.1.trans hM0s.1)) ((hIxs.2.1.trans (hI0s.2.1.trans hM0s.2.1)).trans hCpiEq)
      (fun c hc => by
        rw [memReadU64_eq_readU64]; apply readU64_eq_of_mem_agree (by rw [hBAdd 88 c (by omega)]; omega); intro x hx
        exact hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; rw [hBAdd 88 c (by omega)] at hx; omega))
      hIxs.2.2.2.2.1 hIxs.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.2.1 ⟨?_, ?_⟩ hSys
    · intro idx info; unfold cpiCalleeIsSigner
      have hMP : (decodeCpiInvocation sMid.mem buf (buf + 88) 1 0 0 sMid.callerProgramId sMid.txDataAllocated).metasPtr = buf + 40 := by
        dsimp only [decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.1
      have hML : (decodeCpiInvocation sMid.mem buf (buf + 88) 1 0 0 sMid.callerProgramId sMid.txDataAllocated).metasLen = 1 := by
        dsimp only [decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.2.1
      split; · rfl
      · rw [hMP, hML, show (1 : UInt64).toNat = 1 from rfl]; unfold decodeCpiMetas decodeCpiMetas
        cases idx with | zero => simp [hM0Sig] | succ _ => rfl
    · intro info hMem _; dsimp only [decodeCpiInvocation] at hMem
      rw [show (1 : UInt64).toNat = 1 from rfl] at hMem; unfold decodeCpiInfos decodeCpiInfos at hMem
      exact List.mem_singleton.mp hMem
  · have ⟨hExLo, hExNW, hLpLo, hLpNW, hExNe, hLpNe⟩ := hExtra3 hN3
    rw [hN3] at hok; simp only [show (3 : UInt64) ≥ 2 by decide, show ((3 : UInt64) == 3) = true by decide, ↓reduceIte] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hM1, hok⟩; rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hI1, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s5, hM2, hok⟩; rw [bind_ok_iff] at hok; rcases hok with ⟨_, s6, hI2, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, sMid, hIx, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨rc, sSys, hSys, hReq⟩
    rw [require_ok_iff] at hReq; rcases hReq with ⟨hRc0, hs'⟩; subst sSys; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
    have hM1s := writeMeta_ok_spec (buf + 40 + 16) extraAcc 0 0 s2 s3 (by omega) hM1
    have hI1s := writeAccountInfo_ok_spec (buf + 88 + 56) extraAcc s3 s4 (by omega) hI1
    have hM2s := writeMeta_ok_spec (buf + 40 + 32) lpPfl 0 0 s4 s5 (by omega) hM2
    have hI2s := writeAccountInfo_ok_spec (buf + 88 + 112) lpPfl s5 s6 (by omega) hI2
    have hIxs := writeInstruction_ok_spec buf (AccountView.keyPtr matcherProg) (buf + 40) 3 reqPtr (packedMeta >>> 8) s6 sMid (by omega) hIx
    have hMidOut : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx =>
      (hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans ((hI2s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans
      ((hM2s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans ((hI1s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans
      ((hM1s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans (h2Out x (Or.inr (Or.inr (by omega))))))))
    have hSt_s2 : ∀ x : UInt64, buf.toNat + 40 ≤ x.toNat → x.toNat < buf.toNat + 56 ∨ (buf.toNat + 88 ≤ x.toNat ∧ x.toNat < buf.toNat + 144) → sMid.mem x = s2.mem x := fun x hx1 hx2 => by
      rw [hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
          hM2s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega), hI1s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
          hM1s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)]
    have hM0_p : memReadU64 sMid.mem (buf + 40) = AccountView.keyPtr matcherCtx := by
      rw [memReadU64_eq_readU64]; exact (readU64_eq_of_mem_agree (by rw [hB40]; omega) fun x hx => by
        unfold inSpanNat at hx; rw [hB40] at hx
        exact (hSt_s2 x (by omega) (Or.inl (by omega))).trans (hI0s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega))).trans hM0s.2.2.2.2.1
    have hM0_sg : sMid.mem (buf + 40 + 9) = 0 := by
      have hA := hBAdd 40 9 (by decide); have : (9 : UInt64).toNat = 9 := rfl
      rw [hSt_s2 _ (by omega) (Or.inl (by omega)), hI0s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM0s.2.2.2.2.2.2.1
    have hM1_w : sMid.mem (buf + 40 + 16 + 8) = 0 := by
      have hA : (buf + 40 + 16 + 8).toNat = buf.toNat + 64 := by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), hB56]; have : (8 : UInt64).toNat = 8 := rfl; omega
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI1s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM1s.2.2.2.2.2.1
    have hM1_sg : sMid.mem (buf + 40 + 16 + 9) = 0 := by
      have hA : (buf + 40 + 16 + 9).toNat = buf.toNat + 65 := by rw [u64_add_toNat_noWrap (by have : (9 : UInt64).toNat = 9 := rfl; omega), hB56]; have : (9 : UInt64).toNat = 9 := rfl; omega
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI1s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM1s.2.2.2.2.2.2.1
    have hM2_w : sMid.mem (buf + 40 + 32 + 8) = 0 := by
      have hA : (buf + 40 + 32 + 8).toNat = buf.toNat + 80 := by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), hB72]; have : (8 : UInt64).toNat = 8 := rfl; omega
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM2s.2.2.2.2.2.1
    have hM2_sg : sMid.mem (buf + 40 + 32 + 9) = 0 := by
      have hA : (buf + 40 + 32 + 9).toNat = buf.toNat + 81 := by rw [u64_add_toNat_noWrap (by have : (9 : UInt64).toNat = 9 := rfl; omega), hB72]; have : (9 : UInt64).toNat = 9 := rfl; omega
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM2s.2.2.2.2.2.2.1
    have hI1K : memReadU64 sMid.mem (buf + 88 + 56) = AccountView.keyPtr extraAcc := by
      rw [memReadU64_eq_readU64]; exact (readU64_eq_of_mem_agree (by rw [hB144]; omega) fun x hx => by
        unfold inSpanNat at hx; rw [hB144] at hx
        rw [hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
            hM2s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)]).trans hI1s.2.2.2.2.1
    have hI2K : memReadU64 sMid.mem (buf + 88 + 112) = AccountView.keyPtr lpPfl := by
      rw [memReadU64_eq_readU64]; exact (readU64_eq_of_mem_agree (by rw [hB200]; omega) fun x hx => by
        unfold inSpanNat at hx; rw [hB200] at hx
        exact hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans hI2s.2.2.2.2.1
    have hMidKeyEq : ∀ (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 ≤ 2 ^ 64 →
        readPubkey sMid (AccountView.keyPtr acc) = readPubkey s (AccountView.keyPtr acc) := fun acc hLo hNW => by
      have hKp := keyPtr_toNat_of_lt (a := acc) (by omega)
      exact readPubkey_eq_of_mem_agree (by omega) fun x hx => hMidOut x (by unfold inSpanNat at hx; omega)
    let inv := decodeCpiInvocation sMid.mem buf (buf + 88) 3 0 0 sMid.callerProgramId sMid.txDataAllocated
    have hMetas3 : decodeCpiMetas sMid.mem inv.metasPtr inv.metasLen.toNat =
        [{ pubkeyPtr := memReadU64 sMid.mem (buf + 40), isWritable := sMid.mem (buf + 40 + 8) != 0, isSigner := sMid.mem (buf + 40 + 9) != 0 },
         { pubkeyPtr := memReadU64 sMid.mem (buf + 40 + 16), isWritable := sMid.mem (buf + 40 + 16 + 8) != 0, isSigner := sMid.mem (buf + 40 + 16 + 9) != 0 },
         { pubkeyPtr := memReadU64 sMid.mem (buf + 40 + 32), isWritable := sMid.mem (buf + 40 + 32 + 8) != 0, isSigner := sMid.mem (buf + 40 + 32 + 9) != 0 }] := by
      have hMP : inv.metasPtr = buf + 40 := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.1
      have hML : inv.metasLen = 3 := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.2.1
      rw [hMP, hML, show (3 : UInt64).toNat = 3 from rfl]
      unfold decodeCpiMetas decodeCpiMetas decodeCpiMetas decodeCpiMetas; rw [show buf + 40 + 16 + 16 = buf + 40 + 32 by rw [u64_add_assoc]; rfl]
    apply hTail 3 sMid hMidOut
      (hIxs.1.trans (hI2s.1.trans (hM2s.1.trans (hI1s.1.trans (hM1s.1.trans (hI0s.1.trans hM0s.1))))))
      ((hIxs.2.1.trans (hI2s.2.1.trans (hM2s.2.1.trans (hI1s.2.1.trans (hM1s.2.1.trans (hI0s.2.1.trans hM0s.2.1)))))).trans hCpiEq)
      (fun c hc => by
        rw [memReadU64_eq_readU64]; apply readU64_eq_of_mem_agree (by rw [hBAdd 88 c (by omega)]; omega); intro x hx
        unfold inSpanNat at hx; rw [hBAdd 88 c (by omega)] at hx
        exact hSt_s2 x (by omega) (Or.inr (by omega)))
      hIxs.2.2.2.2.1 hIxs.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.2.1 ⟨?_, ?_⟩ hSys
    · intro idx info; unfold cpiCalleeIsSigner; split; · rfl
      · rw [hMetas3]; cases idx with | zero => simp [hM0_sg] | succ k => cases k with | zero => simp [hM1_sg] | succ k => cases k with | zero => simp [hM2_sg] | succ _ => rfl
    · intro info hMem hW
      have hDis : ∀ (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 ≤ 2 ^ 64 →
          readPubkey s (AccountView.keyPtr acc) ≠ readPubkey s (AccountView.keyPtr matcherCtx) →
          info.keyPtr = AccountView.keyPtr acc → False := fun acc hLo hNW hNe hK => by
        unfold cpiMetaAllowsWrite at hW; split at hW; · cases hW
        · rw [hMetas3] at hW; simp only [List.any_cons, List.any_nil, Bool.or_false] at hW
          rw [hM0_p, hM1_w, hM2_w, hK] at hW; simp only [bne_self_eq_false, Bool.false_and, Bool.or_false, Bool.and_eq_true] at hW
          have hEq := (memEq32_iff_readPubkey sMid _ _).mp hW.2
          rw [hMidKeyEq acc hLo hNW, hMidKeyEq matcherCtx hMcOk.1 (by omega)] at hEq; exact hNe hEq
      dsimp only [decodeCpiInvocation] at hMem; rw [show (3 : UInt64).toNat = 3 from rfl] at hMem
      unfold decodeCpiInfos decodeCpiInfos decodeCpiInfos decodeCpiInfos at hMem
      rw [show buf + 88 + 56 + 56 = buf + 88 + 112 by rw [u64_add_assoc]; rfl] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · rfl
      · exact False.elim (hDis extraAcc hExLo hExNW hExNe hI1K)
      · exact False.elim (hDis lpPfl hLpLo hLpNW hLpNe hI2K)

private theorem op23_req_ctx_setup {α : Type}
    {s sClk sPost : SvmState} {hCpi : VerifyCpiHandler}
    {k8 : UInt8} {k curSlot lpData reqSeq dexKeyPtr pidPtr ixPtr : Ptr} {cont : Ptr → Ptr → Ptr → SolanaM α} {r : α}
    (hClkSp : sClk.stackSp = STACK_MEM_HI - 40) (hClkCpi : sClk.cpiHandler = hCpi)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = s.mem x)
    (hOk : (do
      let mktArr ← stackAlloc 64; let reqBuf ← stackAlloc 416; let ctxBuf ← stackAlloc 56
      storeU8 reqBuf 0 2; storeU8 reqBuf 1 k8
      storeU64 reqBuf 8 (← loadU64 lpData PflOff.capital)
      storeU64 reqBuf 16 curSlot; storeU64 reqBuf 24 reqSeq
      storeU64 ctxBuf 0 dexKeyPtr; storeU64 ctxBuf 8 pidPtr
      storeU64 ctxBuf 16 ixPtr; storeU64 ctxBuf 24 mktArr
      storeU64 ctxBuf 32 reqBuf; storeU64 ctxBuf 40 k; storeU64 ctxBuf 48 curSlot
      cont mktArr reqBuf ctxBuf) sClk = .ok r sPost) :
    let mktArr : Ptr := STACK_MEM_HI - 104
    let reqBuf : Ptr := STACK_MEM_HI - 520
    let ctxBuf : Ptr := STACK_MEM_HI - 576
    ∃ st12 : SvmState,
      st12.stackSp = ctxBuf ∧ st12.cpiHandler = hCpi ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → st12.mem x = s.mem x) ∧
      st12.mem reqBuf = 2 ∧
      st12.readU64 (ctxBuf + 0) = dexKeyPtr ∧ st12.readU64 (ctxBuf + 8) = pidPtr ∧
      st12.readU64 (ctxBuf + 16) = ixPtr ∧ st12.readU64 (ctxBuf + 24) = mktArr ∧
      st12.readU64 (ctxBuf + 32) = reqBuf ∧ st12.readU64 (ctxBuf + 40) = k ∧
      st12.readU64 (ctxBuf + 48) = curSlot ∧ cont mktArr reqBuf ctxBuf st12 = .ok r sPost := by
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨mktArr, sa1, hA1, hOk⟩; rw [stackAlloc_ok_iff] at hA1; rcases hA1 with ⟨hMktArrEq, hsa1⟩
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨reqBuf, sa2, hA2, hOk⟩; rw [stackAlloc_ok_iff] at hA2; rcases hA2 with ⟨hReqBufEq, hsa2⟩
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨ctxBuf, sa3, hA3, hOk⟩; rw [stackAlloc_ok_iff] at hA3; rcases hA3 with ⟨hCtxBufEq, hsa3⟩
  have hMktArrVal : mktArr = STACK_MEM_HI - 104 := by rw [hMktArrEq, hClkSp]; decide
  have hReqBufVal : reqBuf = STACK_MEM_HI - 520 := by rw [hReqBufEq, hsa1]; dsimp only; rw [hMktArrVal]; decide
  have hCtxBufVal : ctxBuf = STACK_MEM_HI - 576 := by rw [hCtxBufEq, hsa2]; dsimp only; rw [hReqBufVal]; decide
  subst hMktArrVal hReqBufVal hCtxBufVal
  have hReqBufNat : (STACK_MEM_HI - 520).toNat = 0x300000000 - 520 := by decide
  have hCtxBufNat : (STACK_MEM_HI - 576).toNat = 0x300000000 - 576 := by decide
  have hAccLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hReqAdd : ∀ c : UInt64, c.toNat ≤ 32 → (STACK_MEM_HI - 520 + c).toNat = (0x300000000 - 520) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hReqBufNat]
  have hCtxAdd : ∀ c : UInt64, c.toNat ≤ 56 → (STACK_MEM_HI - 576 + c).toNat = (0x300000000 - 576) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hCtxBufNat]
  have hW64O : ∀ {st st' : SvmState} (base o v : UInt64), (base + o).toNat + 8 ≤ 2 ^ 64 → st' = st.writeU64 (base + o) v →
      ∀ x : UInt64, (x.toNat < (base + o).toNat ∨ (base + o).toNat + 8 ≤ x.toNat) → st'.mem x = st.mem x := fun base o v hnw h x hx => by
    rw [h]; exact mem_writeU64_outside_span _ _ x _ hnw (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st1, h1, hOk⟩; rw [storeU8_ok_iff] at h1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st2, h2, hOk⟩; rw [storeU8_ok_iff] at h2
  have hOk := bind_loadU64_ok hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st3, h3, hOk⟩; rw [storeU64_ok_iff] at h3
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st4, h4, hOk⟩; rw [storeU64_ok_iff] at h4
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st5, h5, hOk⟩; rw [storeU64_ok_iff] at h5
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st6, h6, hOk⟩; rw [storeU64_ok_iff] at h6
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st7, h7, hOk⟩; rw [storeU64_ok_iff] at h7
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st8, h8, hOk⟩; rw [storeU64_ok_iff] at h8
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st9, h9, hOk⟩; rw [storeU64_ok_iff] at h9
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st10, h10, hOk⟩; rw [storeU64_ok_iff] at h10
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st11, h11, hOk⟩; rw [storeU64_ok_iff] at h11
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st12, h12, hOk⟩; rw [storeU64_ok_iff] at h12
  have h0n : (0 : UInt64).toNat = 0 := rfl; have h1n : (1 : UInt64).toNat = 1 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl; have h40n : (40 : UInt64).toNat = 40 := rfl; have h48n : (48 : UInt64).toNat = 48 := rfl
  have hCtxM : ∀ (stA stB : SvmState) (o v x : UInt64), o.toNat ≤ 48 → stB = stA.writeU64 (STACK_MEM_HI - 576 + o) v →
      (x.toNat < 0x300000000 - 576 + o.toNat ∨ 0x300000000 - 576 + o.toNat + 8 ≤ x.toNat) → stB.mem x = stA.mem x := fun stA stB o v x ho h hx =>
    hW64O _ o v (by rw [hCtxAdd o (by omega)]; omega) h x (by rw [hCtxAdd o (by omega)]; omega)
  have hReqM : ∀ (stA stB : SvmState) (o v x : UInt64), o.toNat ≤ 24 → stB = stA.writeU64 (STACK_MEM_HI - 520 + o) v →
      (x.toNat < 0x300000000 - 520 + o.toNat ∨ 0x300000000 - 520 + o.toNat + 8 ≤ x.toNat) → stB.mem x = stA.mem x := fun stA stB o v x ho h hx =>
    hW64O _ o v (by rw [hReqAdd o (by omega)]; omega) h x (by rw [hReqAdd o (by omega)]; omega)
  have hSt12Ge520 : ∀ x : UInt64, 0x300000000 - 520 ≤ x.toNat → st12.mem x = st5.mem x := fun x hx => by
    rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega),
        hCtxM _ _ 32 _ x (by decide) h10 (by omega), hCtxM _ _ 24 _ x (by decide) h9 (by omega),
        hCtxM _ _ 16 _ x (by decide) h8 (by omega), hCtxM _ _ 8 _ x (by decide) h7 (by omega), hCtxM _ _ 0 _ x (by decide) h6 (by omega)]
  have hCtxRd12 : ∀ o : UInt64, o.toNat ≤ 48 → ∀ stA stB : SvmState,
      (∀ x : UInt64, (STACK_MEM_HI - 576 + o).toNat ≤ x.toNat → x.toNat < (STACK_MEM_HI - 576 + o).toNat + 8 → stA.mem x = stB.mem x) →
      stA.readU64 (STACK_MEM_HI - 576 + o) = stB.readU64 (STACK_MEM_HI - 576 + o) := fun o ho _ _ hEq =>
    readU64_eq_of_mem_agree (by rw [hCtxAdd o (by omega)]; omega) fun x hx =>
      hEq x (by unfold inSpanNat at hx; rw [hCtxAdd o (by omega)] at hx ⊢; omega)
        (by unfold inSpanNat at hx; rw [hCtxAdd o (by omega)] at hx ⊢; omega)
  refine ⟨st12, by rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, hsa3]; rfl,
    by rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, hsa3, hsa2, hsa1]; exact hClkCpi,
    fun x hx => by
      rw [hSt12Ge520 x (by omega), hReqM _ _ 24 _ x (by decide) h5 (by omega), hReqM _ _ 16 _ x (by decide) h4 (by omega),
          hReqM _ _ 8 _ x (by decide) h3 (by omega), h2, mem_writeU8_ne _ _ x _ (fun he => by have := congrArg UInt64.toNat he; rw [hReqAdd 1 (by decide)] at this; omega),
          h1, mem_writeU8_ne _ _ x _ (fun he => by have := congrArg UInt64.toNat he; rw [hReqAdd 0 (by decide)] at this; omega), hsa3, hsa2, hsa1]; exact hClkAcc x hx,
    by rw [hSt12Ge520 _ (by omega), hReqM _ _ 24 _ _ (by decide) h5 (by omega), hReqM _ _ 16 _ _ (by decide) h4 (by omega),
          hReqM _ _ 8 _ _ (by decide) h3 (by omega), h2, mem_writeU8_ne _ _ _ _ (fun he => by have := congrArg UInt64.toNat he; rw [hReqAdd 1 (by decide), hReqBufNat] at this; omega),
          h1, u64_add_0, mem_writeU8_same],
    (hCtxRd12 0 (by decide) _ st6 fun x hx1 hx2 => by rw [hCtxAdd 0 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega), hCtxM _ _ 32 _ x (by decide) h10 (by omega), hCtxM _ _ 24 _ x (by decide) h9 (by omega), hCtxM _ _ 16 _ x (by decide) h8 (by omega), hCtxM _ _ 8 _ x (by decide) h7 (by omega)]).trans (by rw [h6]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd12 8 (by decide) _ st7 fun x hx1 hx2 => by rw [hCtxAdd 8 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega), hCtxM _ _ 32 _ x (by decide) h10 (by omega), hCtxM _ _ 24 _ x (by decide) h9 (by omega), hCtxM _ _ 16 _ x (by decide) h8 (by omega)]).trans (by rw [h7]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd12 16 (by decide) _ st8 fun x hx1 hx2 => by rw [hCtxAdd 16 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega), hCtxM _ _ 32 _ x (by decide) h10 (by omega), hCtxM _ _ 24 _ x (by decide) h9 (by omega)]).trans (by rw [h8]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd12 24 (by decide) _ st9 fun x hx1 hx2 => by rw [hCtxAdd 24 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega), hCtxM _ _ 32 _ x (by decide) h10 (by omega)]).trans (by rw [h9]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd12 32 (by decide) _ st10 fun x hx1 hx2 => by rw [hCtxAdd 32 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega)]).trans (by rw [h10]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd12 40 (by decide) _ st11 fun x hx1 hx2 => by rw [hCtxAdd 40 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega)]).trans (by rw [h11]; exact SvmState.readU64_writeU64_same ..),
    by rw [h12]; exact SvmState.readU64_writeU64_same .., hOk⟩

private theorem op23_post_cpi_setup
    {sCpi sPost : SvmState} {mcData pidPtr mktArr ixPtr ctxBuf k afterMkt trailCnt dData fT fL expSeq : Ptr}
    (hCtxBufVal : ctxBuf = STACK_MEM_HI - 576)
    (hCpiSp : sCpi.stackSp = ctxBuf - 256)
    (hRest : (do
      Program.validateMatcherHeader mcData expSeq
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 pidPtr; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 k
      storeU64 freshCtx 24 afterMkt; storeU64 freshCtx 32 trailCnt
      let argsBuf ← stackAlloc 40; storeU64 argsBuf 32 freshCtx
      storeU64 ctxBuf 0 ixPtr; storeU64 ctxBuf 8 mktArr; storeU64 ctxBuf 16 mcData
      storeU64 ctxBuf 24 k; storeU64 ctxBuf 32 argsBuf
      Program.settleMatcherOffersLoop dData fT fL ctxBuf 0) sCpi = .ok () sPost) :
    ∃ sf13 : SvmState,
      sf13.stackSp = STACK_MEM_HI - 912 ∧
      (∀ x : UInt64, 0x300000000 - 520 ≤ x.toNat → sf13.mem x = sCpi.mem x) ∧
      sf13.readU64 (ctxBuf + 0) = ixPtr ∧ sf13.readU64 (ctxBuf + 8) = mktArr ∧
      sf13.readU64 (ctxBuf + 16) = mcData ∧ sf13.readU64 (ctxBuf + 24) = k ∧
      sf13.readU64 (ctxBuf + 32) = STACK_MEM_HI - 912 ∧
      Program.settleMatcherOffersLoop dData fT fL ctxBuf 0 sf13 = .ok () sPost := by
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, sVal, hValH, hRest⟩
  rcases kernel_validateMatcherHeader_spec _ _ sCpi sVal hValH with ⟨hsVal, _, _, _⟩; subst sVal
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨freshCtx, sf1, hAf1, hRest⟩
  rw [stackAlloc_ok_iff] at hAf1; rcases hAf1 with ⟨hFreshEq, hsf1⟩
  have hFreshVal : freshCtx = STACK_MEM_HI - 872 := by rw [hFreshEq, hCpiSp, hCtxBufVal]; decide
  have hFreshNat : freshCtx.toNat = 0x300000000 - 872 := by rw [hFreshVal]; decide
  have hCtxNat : ctxBuf.toNat = 0x300000000 - 576 := by rw [hCtxBufVal]; decide
  have hFreshAdd : ∀ c : UInt64, c.toNat ≤ 40 → (freshCtx + c).toNat = (0x300000000 - 872) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hFreshNat]
  have hCtxAdd : ∀ c : UInt64, c.toNat ≤ 56 → (ctxBuf + c).toNat = (0x300000000 - 576) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hCtxNat]
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf2, hf2, hRest⟩; rw [storeU64_ok_iff] at hf2
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf3, hf3, hRest⟩; rw [storeU64_ok_iff] at hf3
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf4, hf4, hRest⟩; rw [storeU64_ok_iff] at hf4
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf5, hf5, hRest⟩; rw [storeU64_ok_iff] at hf5
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf6, hf6, hRest⟩; rw [storeU64_ok_iff] at hf6
  have hSf6Sp : sf6.stackSp = freshCtx := by rw [hf6, hf5, hf4, hf3, hf2, hsf1]; rfl
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨argsBuf, sf7, hAf7, hRest⟩
  rw [stackAlloc_ok_iff] at hAf7; rcases hAf7 with ⟨hArgsEq, hsf7⟩
  have hArgsVal : argsBuf = STACK_MEM_HI - 912 := by rw [hArgsEq, hSf6Sp, hFreshVal]; decide
  have hArgsNat : argsBuf.toNat = 0x300000000 - 912 := by rw [hArgsVal]; decide
  have hArgsAdd : ∀ c : UInt64, c.toNat ≤ 40 → (argsBuf + c).toNat = (0x300000000 - 912) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hArgsNat]
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf8, hf8, hRest⟩; rw [storeU64_ok_iff] at hf8
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf9, hf9, hRest⟩; rw [storeU64_ok_iff] at hf9
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf10, hf10, hRest⟩; rw [storeU64_ok_iff] at hf10
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf11, hf11, hRest⟩; rw [storeU64_ok_iff] at hf11
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf12, hf12, hRest⟩; rw [storeU64_ok_iff] at hf12
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf13, hf13, hRest⟩; rw [storeU64_ok_iff] at hf13
  have hW64O : ∀ {st st' : SvmState} (base o v : UInt64), (base + o).toNat + 8 ≤ 2 ^ 64 → st' = st.writeU64 (base + o) v →
      ∀ x : UInt64, (x.toNat < (base + o).toNat ∨ (base + o).toNat + 8 ≤ x.toNat) → st'.mem x = st.mem x := fun base o v hnw h x hx => by
    rw [h]; exact mem_writeU64_outside_span _ _ x _ hnw (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hCtxM : ∀ (stA stB : SvmState) (o v x : UInt64), o.toNat ≤ 48 → stB = stA.writeU64 (ctxBuf + o) v →
      (x.toNat < 0x300000000 - 576 + o.toNat ∨ 0x300000000 - 576 + o.toNat + 8 ≤ x.toNat) → stB.mem x = stA.mem x := fun stA stB o v x ho h hx =>
    hW64O ctxBuf o v (by rw [hCtxAdd o (by omega)]; omega) h x (by rw [hCtxAdd o (by omega)]; omega)
  have hFreshM : ∀ (stA stB : SvmState) (o v x : UInt64), o.toNat ≤ 32 → stB = stA.writeU64 (freshCtx + o) v →
      (0x300000000 - 520 ≤ x.toNat) → stB.mem x = stA.mem x := fun stA stB o v x ho h hx =>
    hW64O freshCtx o v (by rw [hFreshAdd o (by omega)]; omega) h x (by rw [hFreshAdd o (by omega)]; omega)
  have hCtxRd : ∀ (o : UInt64) (_ : o.toNat ≤ 48) (stA stB : SvmState),
      (∀ x : UInt64, (ctxBuf + o).toNat ≤ x.toNat → x.toNat < (ctxBuf + o).toNat + 8 → stA.mem x = stB.mem x) →
      stA.readU64 (ctxBuf + o) = stB.readU64 (ctxBuf + o) := fun o ho _ _ hEq =>
    readU64_eq_of_mem_agree (by rw [hCtxAdd o (by omega)]; omega) fun x hx =>
      hEq x (by unfold inSpanNat at hx; rw [hCtxAdd o (by omega)] at hx ⊢; omega)
        (by unfold inSpanNat at hx; rw [hCtxAdd o (by omega)] at hx ⊢; omega)
  have h0n : (0 : UInt64).toNat = 0 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
  refine ⟨sf13, by rw [hf13, hf12, hf11, hf10, hf9, hf8, hsf7]; exact hArgsVal, fun x hx => by
    have h7m : sf7.mem = sf6.mem := by rw [hsf7]
    have h1m : sf1.mem = sCpi.mem := by rw [hsf1]
    rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega),
        hCtxM _ _ 16 _ x (by decide) hf11 (by omega), hCtxM _ _ 8 _ x (by decide) hf10 (by omega),
        hCtxM _ _ 0 _ x (by decide) hf9 (by omega), hW64O argsBuf 32 _ (by rw [hArgsAdd 32 (by decide)]; omega) hf8 x (by rw [hArgsAdd 32 (by decide)]; omega),
        h7m, hFreshM _ _ 32 _ x (by decide) hf6 hx, hFreshM _ _ 24 _ x (by decide) hf5 hx,
        hFreshM _ _ 16 _ x (by decide) hf4 hx, hFreshM _ _ 8 _ x (by decide) hf3 hx, hFreshM _ _ 0 _ x (by decide) hf2 hx, h1m],
    (hCtxRd 0 (by decide) _ sf9 fun x hx1 hx2 => by rw [hCtxAdd 0 (by decide)] at hx1 hx2; rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega), hCtxM _ _ 16 _ x (by decide) hf11 (by omega), hCtxM _ _ 8 _ x (by decide) hf10 (by omega)]).trans (by rw [hf9]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd 8 (by decide) _ sf10 fun x hx1 hx2 => by rw [hCtxAdd 8 (by decide)] at hx1 hx2; rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega), hCtxM _ _ 16 _ x (by decide) hf11 (by omega)]).trans (by rw [hf10]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd 16 (by decide) _ sf11 fun x hx1 hx2 => by rw [hCtxAdd 16 (by decide)] at hx1 hx2; rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega)]).trans (by rw [hf11]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd 24 (by decide) _ sf12 fun x hx1 hx2 => by rw [hCtxAdd 24 (by decide)] at hx1 hx2; rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega)]).trans (by rw [hf12]; exact SvmState.readU64_writeU64_same ..),
    by rw [hf13, SvmState.readU64_writeU64_same, hArgsVal], hRest⟩

private def op23_rule4_mktFootprint (mktAt : Nat → AccountView) (i k : Nat) (x : UInt64) : Prop :=
  ∃ j, i ≤ j ∧ j < k ∧
    (inSpan (AccountView.dataPtr (mktAt j) + MktOff.insurance) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.insFronted) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.realizedPool) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.totalPosPnl) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.oiLong) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.oiShort) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.rawBasisLong) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.rawBasisShort) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.adlLong) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.adlShort) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.activeLegs) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.rewardAccrued) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.cumFronted) 8 x ∨
     inSpan (AccountView.dataPtr (mktAt j) + MktOff.cumRepaid) 8 x)

private theorem op23_rule4_tradeFootprint_sub {dData mD f1 f2 : Ptr} {x : UInt64}
    (hd : DexPtrValid dData) (hf1 : PflPtrValid f1) (hf2 : PflPtrValid f2)
    (h : TradeCoreFootprint dData mD f1 f2 x) :
    inSpan dData DexOff.size x ∨ inSpan f1 PflOff.size x ∨ inSpan f2 PflOff.size x ∨
      (inSpan (mD + MktOff.insurance) 8 x ∨ inSpan (mD + MktOff.insFronted) 8 x ∨
       inSpan (mD + MktOff.realizedPool) 8 x ∨ inSpan (mD + MktOff.totalPosPnl) 8 x ∨
       inSpan (mD + MktOff.oiLong) 8 x ∨ inSpan (mD + MktOff.oiShort) 8 x ∨
       inSpan (mD + MktOff.rawBasisLong) 8 x ∨ inSpan (mD + MktOff.rawBasisShort) 8 x ∨
       inSpan (mD + MktOff.adlLong) 8 x ∨ inSpan (mD + MktOff.adlShort) 8 x ∨
       inSpan (mD + MktOff.activeLegs) 8 x ∨ inSpan (mD + MktOff.rewardAccrued) 8 x ∨
       inSpan (mD + MktOff.cumFronted) 8 x ∨ inSpan (mD + MktOff.cumRepaid) 8 x) := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))))))
  · exact Or.inr (Or.inl (h.subset_pfl hf1))
  · exact Or.inr (Or.inr (Or.inl (h.subset_pfl hf2)))

private theorem op23_rule4_mktFootprint_sub {mktAt : Nat → AccountView} {i k : Nat} {x : UInt64}
    (hMktV : ∀ j, j < k → MktPtrValid (AccountView.dataPtr (mktAt j)))
    (h : op23_rule4_mktFootprint mktAt i k x) :
    ∃ j, i ≤ j ∧ j < k ∧ inSpan (AccountView.dataPtr (mktAt j)) MktOff.size x := by
  rcases h with ⟨j, hj1, hj2, hm⟩
  have hMV := hMktV j hj2
  refine ⟨j, hj1, hj2, ?_⟩
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact hMV.inSpan_sub (by decide) h

private theorem op23_settleLoop_rule4_spec
    (dData takerData lpData ixPtr mktArr mcData argsBuf ctxBuf k : Ptr)
    (mktAt : Nat → AccountView)
    (hK : k.toNat ≤ 8)
    (hd : DexPtrValid dData) (hfT : PflPtrValid takerData) (hfL : PflPtrValid lpData)
    (hDT : spansDisjoint dData DexOff.size takerData PflOff.size)
    (hDL : spansDisjoint dData DexOff.size lpData PflOff.size)
    (hTL : spansDisjoint takerData PflOff.size lpData PflOff.size)
    (hMktV : ∀ j, j < k.toNat → MktPtrValid (AccountView.dataPtr (mktAt j)))
    (hDM : ∀ j, j < k.toNat → spansDisjoint dData DexOff.size (AccountView.dataPtr (mktAt j)) MktOff.size)
    (hMT : ∀ j, j < k.toNat → spansDisjoint (AccountView.dataPtr (mktAt j)) MktOff.size takerData PflOff.size)
    (hML : ∀ j, j < k.toNat → spansDisjoint (AccountView.dataPtr (mktAt j)) MktOff.size lpData PflOff.size)
    (hMM : ∀ j1 j2, j1 < k.toNat → j2 < k.toNat → j1 ≠ j2 →
      spansDisjoint (AccountView.dataPtr (mktAt j1)) MktOff.size (AccountView.dataPtr (mktAt j2)) MktOff.size)
    (hCtxLo : ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hMktArrLo : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hArgsLo : argsBuf.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hDisjAC : argsBuf.toNat + 40 ≤ ctxBuf.toNat ∨ ctxBuf.toNat + 40 ≤ argsBuf.toNat)
    (hDisjAM : argsBuf.toNat + 40 ≤ mktArr.toNat ∨ mktArr.toNat + 64 ≤ argsBuf.toNat)
    (hIxAcc : ACC_MEM_LO.toNat ≤ ixPtr.toNat ∧ ixPtr.toNat + 2 + k.toNat * 18 < 2 ^ 64)
    (hIxDisjD : spansDisjoint ixPtr (UInt64.ofNat (2 + k.toNat * 18)) dData DexOff.size)
    (hIxDisjT : spansDisjoint ixPtr (UInt64.ofNat (2 + k.toNat * 18)) takerData PflOff.size)
    (hIxDisjL : spansDisjoint ixPtr (UInt64.ofNat (2 + k.toNat * 18)) lpData PflOff.size)
    (hIxDisjM : ∀ j, j < k.toNat → spansDisjoint ixPtr (UInt64.ofNat (2 + k.toNat * 18)) (AccountView.dataPtr (mktAt j)) MktOff.size)
    (hMcAcc : ACC_MEM_LO.toNat ≤ mcData.toNat ∧ mcData.toNat + 16 + k.toNat * 16 < 2 ^ 64)
    (hMcDisjD : spansDisjoint mcData (UInt64.ofNat (16 + k.toNat * 16)) dData DexOff.size)
    (hMcDisjT : spansDisjoint mcData (UInt64.ofNat (16 + k.toNat * 16)) takerData PflOff.size)
    (hMcDisjL : spansDisjoint mcData (UInt64.ofNat (16 + k.toNat * 16)) lpData PflOff.size)
    (hMcDisjM : ∀ j, j < k.toNat → spansDisjoint mcData (UInt64.ofNat (16 + k.toNat * 16)) (AccountView.dataPtr (mktAt j)) MktOff.size)
    (i : UInt64) (hi : i.toNat ≤ k.toNat) (s s' : SvmState)
    (hSp : StackRoom s ((k.toNat - i.toNat) * 2232))
    (hSpBelowC : s.stackSp.toNat ≤ ctxBuf.toNat)
    (hSpBelowM : s.stackSp.toNat ≤ mktArr.toNat)
    (hSpBelowA : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx0 : s.readU64 (ctxBuf + 0) = ixPtr)
    (hCtx8 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx16 : s.readU64 (ctxBuf + 16) = mcData)
    (hCtx24 : s.readU64 (ctxBuf + 24) = k)
    (hCtx32 : s.readU64 (ctxBuf + 32) = argsBuf)
    (hMktArr : ∀ j, i.toNat ≤ j → j < k.toNat → s.readU64 (mktArr + UInt64.ofNat (j * 8)) = mktAt j)
    (hModes : ∀ j, i.toNat ≤ j → j < k.toNat →
      let m := s.readU8 (ixPtr + UInt64.ofNat (2 + j * 18))
      m = 0 ∨ m = 1 ∨ m = 4)
    (hok : Program.settleMatcherOffersLoop dData takerData lpData ctxBuf i s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (fun x =>
      inSpan dData DexOff.size x ∨ inSpan takerData PflOff.size x ∨
      inSpan lpData PflOff.size x ∨ op23_rule4_mktFootprint mktAt i.toNat k.toNat x)) ∧
    StackStep s s' ((k.toNat - i.toNat) * 2232) ∧
    (∀ j, i.toNat ≤ j → j < k.toNat →
      let mode := s.readU8 (ixPtr + UInt64.ofNat (2 + j * 18))
      let tLong := s.readU8 (ixPtr + UInt64.ofNat (2 + j * 18 + 1))
      let maxQty := s.readU64 (ixPtr + UInt64.ofNat (2 + j * 18 + 2))
      let lim := s.readU64 (ixPtr + UInt64.ofNat (2 + j * 18 + 10))
      let ep := s.readU64 (mcData + UInt64.ofNat (16 + j * 16))
      let fq := s.readU64 (mcData + UInt64.ofNat (16 + j * 16 + 8))
      let mD := AccountView.dataPtr (mktAt j)
      let takerBuys := (mode ≠ 1 ∧ tLong ≠ 0) ∨ (mode = 1 ∧ tLong = 0)
      0 < ep.toNat ∧ ep.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧ fq.toNat ≤ maxQty.toNat ∧
      (lim ≠ 0 →
        (takerBuys → ep.toNat ≤ lim.toNat) ∧ (¬ takerBuys → lim.toNat ≤ ep.toNat)) ∧
      ((mode = 0 ∨ lim = 0) →
        natAbsDiff ep.toNat (s.readU64 (mD + MktOff.markPrice)).toNat ≤
          mulDivNat (s.readU64 (mD + MktOff.markPrice)).toNat
            (svmMktOpenSpreadCapBps mD s).toNat BPS_DEN.toNat)) := by
  have hHiLt := STACK_MEM_HI.toNat_lt
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  by_cases hLt8 : i < MAX_LEGS
  · by_cases hLtK : i < k
    · have hiLtK : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hLtK
      have hMI := hMktV i.toNat hiLtK
      have hDMI := hDM i.toNat hiLtK
      have hMTI := hMT i.toNat hiLtK
      have hMLI := hML i.toNat hiLtK
      have hI1 : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      unfold Program.settleMatcherOffersLoop at hok
      simp only [hLt8, ↓reduceDIte] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx24] at hok
      simp only [hLtK, ↓reduceIte] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx0] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx8] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx16] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx32] at hok
      have hi8 : i * 8 = UInt64.ofNat (i.toNat * 8) := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      have hok := bind_loadU64_ok hok; rw [hi8, hMktArr i.toNat (Nat.le_refl _) hiLtK] at hok
      have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      let modeI := s.readU8 (ixPtr + (2 + i * 18))
      let tLongI := s.readU8 (ixPtr + (2 + i * 18 + 1))
      let maxQtyI := s.readU64 (ixPtr + (2 + i * 18 + 2))
      let limI := s.readU64 (ixPtr + (2 + i * 18 + 10))
      let allowWideI : UInt8 := if limI != 0 then 1 else 0
      have hIxOffI : 2 + i * 18 = UInt64.ofNat (2 + i.toNat * 18) := UInt64.toNat_inj.mp (by
        have h18 : (i * 18).toNat = i.toNat * 18 := by
          rw [UInt64.toNat_mul, show (18 : UInt64).toNat = 18 from rfl, Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by rw [h18]; have : (2 : UInt64).toNat = 2 := rfl; omega),
            show (2 : UInt64).toNat = 2 from rfl, h18, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      have hIxAdd : ∀ c : UInt64, c.toNat ≤ 18 → 2 + i * 18 + c = UInt64.ofNat (2 + i.toNat * 18 + c.toNat) := fun c hc =>
        UInt64.toNat_inj.mp (by
          rw [u64_add_toNat_noWrap (by rw [hIxOffI, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega),
              hIxOffI, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      have hIx1 := hIxAdd 1 (by decide)
      have hIx2 := hIxAdd 2 (by decide)
      have hIx10 := hIxAdd 10 (by decide)
      have hMc16 : 16 + i * 16 = UInt64.ofNat (16 + i.toNat * 16) := UInt64.toNat_inj.mp (by
        have h16 : (i * 16).toNat = i.toNat * 16 := by
          rw [UInt64.toNat_mul, show (16 : UInt64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by rw [h16]; have : (16 : UInt64).toNat = 16 := rfl; omega),
            show (16 : UInt64).toNat = 16 from rfl, h16, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      have hModeI : modeI = 0 ∨ modeI = 1 ∨ modeI = 4 := by
        dsimp only [modeI]; rw [hIxOffI]; exact hModes i.toNat (Nat.le_refl _) hiLtK
      rw [bind_ok_iff] at hok; rcases hok with ⟨⟨execPrice, fillQty⟩, sVal, hVal, hok⟩
      have hValS := kernel_validateMatcherLeg_spec _ _ _ execPrice fillQty _ s sVal hVal
      rcases hValS with ⟨hsVal, hEpVal, hFqVal, hEpPos, hEpMax, hFqPos, hFqMax, hLim⟩
      subst sVal
      have hEpEq : execPrice = s.readU64 (mcData + UInt64.ofNat (16 + i.toNat * 16)) := by
        rw [hEpVal, u64_add_0, u64_add_assoc, hMc16]
      have hFqEq : fillQty = s.readU64 (mcData + UInt64.ofNat (16 + i.toNat * 16 + 8)) := by
        have hMc8 : 16 + i * 16 + 8 = UInt64.ofNat (16 + i.toNat * 16 + 8) := UInt64.toNat_inj.mp (by
          have h8n : (8 : UInt64).toNat = 8 := rfl
          have h16n : (16 : UInt64).toNat = 16 := rfl
          rw [u64_add_toNat_noWrap (by rw [hMc16, h8n, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega),
              hMc16, h8n, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
        rw [hFqVal, u64_add_assoc mcData 16 (i * 16), u64_add_assoc mcData (16 + i * 16) 8, hMc8]
      have hAOff : ∀ c : UInt64, c.toNat ≤ 40 → (argsBuf + c).toNat = argsBuf.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
      have hA0 : (argsBuf + 0).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 0 (by decide), show (0 : UInt64).toNat = 0 from rfl]; omega
      have hA8 : (argsBuf + 8).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega
      have hA16 : (argsBuf + 16).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega
      have hA24 : (argsBuf + 24).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega
      rcases (bind_ok_iff ..).mp hok with ⟨_, sa1, hsa1, hok⟩; rw [storeU64_ok_iff] at hsa1
      rcases (bind_ok_iff ..).mp hok with ⟨_, sa2, hsa2, hok⟩; rw [storeU64_ok_iff] at hsa2
      rcases (bind_ok_iff ..).mp hok with ⟨_, sa3, hsa3, hok⟩; rw [storeU8_ok_iff] at hsa3
      rcases (bind_ok_iff ..).mp hok with ⟨_, sa4, hsa4, hok⟩; rw [storeU64_ok_iff] at hsa4
      rcases (bind_ok_iff ..).mp hok with ⟨_, sa5, hsa5, hok⟩; rw [storeU64_ok_iff] at hsa5
      have hSaSp : sa5.stackSp = s.stackSp := by rw [hsa5, hsa4, hsa3, hsa2, hsa1]; rfl
      have hSaOut : ∀ x : UInt64, (x.toNat < argsBuf.toNat ∨ argsBuf.toNat + 40 ≤ x.toNat) → sa5.mem x = s.mem x := fun x hx => by
        have h0n : (0 : UInt64).toNat = 0 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
        have h9n : (9 : UInt64).toNat = 9 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
        rw [hsa5, mem_writeU64_outside_span _ _ x _ hA24 (by unfold inSpan; rw [hAOff 24 (by decide)]; omega),
            hsa4, mem_writeU64_outside_span _ _ x _ hA16 (by unfold inSpan; rw [hAOff 16 (by decide)]; omega),
            hsa3, mem_writeU8_ne _ _ x _ (fun he => by have := congrArg UInt64.toNat he; rw [hAOff 9 (by decide)] at this; omega),
            hsa2, mem_writeU64_outside_span _ _ x _ hA8 (by unfold inSpan; rw [hAOff 8 (by decide)]; omega),
            hsa1, mem_writeU64_outside_span _ _ x _ hA0 (by unfold inSpan; rw [hAOff 0 (by decide)]; omega)]
      have hSaAcc : AccMemUnchanged s sa5 := fun x hx => hSaOut x (Or.inr (by omega))
      have hSa5_aw : sa5.readU8 (argsBuf + 9) = allowWideI := by
        have h9n : (9 : UInt64).toNat = 9 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
        unfold SvmState.readU8
        rw [hsa5, mem_writeU64_outside_span _ _ _ _ hA24 (by unfold inSpan; rw [hAOff 9 (by decide), hAOff 24 (by decide)]; omega),
            hsa4, mem_writeU64_outside_span _ _ _ _ hA16 (by unfold inSpan; rw [hAOff 9 (by decide), hAOff 16 (by decide)]; omega),
            hsa3, mem_writeU8_same]
      have hSa5_ep : sa5.readU64 (argsBuf + 24) = execPrice := by rw [hsa5]; exact SvmState.readU64_writeU64_same _ _ _
      have hSa5_mode : sa5.readU8 (argsBuf + 8) = modeI := by
        have h8n : (8 : UInt64).toNat = 8 := rfl
        have h65n : (65 : UInt64).toNat = 65 := rfl; have h9n : (9 : UInt64).toNat = 9 := rfl
        have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
        have hEq2 : sa5.readU8 (argsBuf + 8) = sa2.readU8 (argsBuf + 8) := by
          unfold SvmState.readU8
          rw [hsa5, mem_writeU64_outside_span _ _ _ _ hA24 (by unfold inSpan; rw [hAOff 8 (by decide), hAOff 24 (by decide)]; omega),
              hsa4, mem_writeU64_outside_span _ _ _ _ hA16 (by unfold inSpan; rw [hAOff 8 (by decide), hAOff 16 (by decide)]; omega),
              hsa3, mem_writeU8_ne _ _ _ _ (fun he => by have := congrArg UInt64.toNat he; rw [hAOff 8 (by decide), hAOff 9 (by decide)] at this; omega)]
        rw [hEq2, hsa2, readU8_writeU64_same_b _ _ _ hA8]
        exact UInt8.toNat_inj.mp (by simp only [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (UInt8.toNat_lt _)]; rfl)
      have hSpA : StackRoom sa5 2232 := by
        have h : StackRoom s 2232 := hSp.mono (Nat.le_mul_of_pos_left 2232 (by omega))
        unfold StackRoom at h ⊢; rw [hSaSp]; exact h
      let mD := AccountView.dataPtr (mktAt i.toNat)
      have hMktEqSa : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sa5.readU64 (mD + o) = s.readU64 (mD + o) := fun o ho =>
        hMI.memEqOutside_readU64 ho (memEqOutside_weaken hSaAcc fun _ h => Or.inl h) (fun _ _ h => h)
      have hCapEqSa : svmMktOpenSpreadCapBps mD sa5 = svmMktOpenSpreadCapBps mD s := by
        unfold svmMktOpenSpreadCapBps
        rw [hMktEqSa MktOff.imBps (by decide), hMktEqSa MktOff.mmBps (by decide)]
      have hCoreStep : ∃ s1,
          memEqOutside s1.mem sa5.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan takerData PflOff.size x ∨ inSpan lpData PflOff.size x ∨ op23_rule4_mktFootprint mktAt i.toNat (i.toNat + 1) x)) ∧
          CallerFramePres 2232 sa5 s1 ∧
          (((modeI = 0 ∨ modeI = 2 ∨ modeI = 3) ∨ ((modeI = 1 ∨ modeI = 4) ∧ allowWideI = 0)) →
            execPrice.toNat ≠ 0 →
            natAbsDiff execPrice.toNat (s.readU64 (mD + MktOff.markPrice)).toNat ≤
              mulDivNat (s.readU64 (mD + MktOff.markPrice)).toNat
                (svmMktOpenSpreadCapBps mD s).toNat BPS_DEN.toNat) ∧
          Program.settleMatcherOffersLoop dData takerData lpData ctxBuf (i + 1) s1 = .ok () s' := by
        have liftMem : ∀ {f1 f2 : Ptr} (_ : f1 = takerData ∧ f2 = lpData ∨ f1 = lpData ∧ f2 = takerData) {s1 : SvmState},
            memEqOutside s1.mem sa5.mem (MemStackOr (TradeCoreFootprint dData mD f1 f2)) →
            memEqOutside s1.mem sa5.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan takerData PflOff.size x ∨ inSpan lpData PflOff.size x ∨ op23_rule4_mktFootprint mktAt i.toNat (i.toNat + 1) x)) := by
          intro f1 f2 hf s1 hOut x hx
          refine hOut x fun h => hx ?_
          rcases h with hSt | hFt
          · exact Or.inl hSt
          · refine Or.inr ?_
            rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases op23_rule4_tradeFootprint_sub hd hfT hfL hFt with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr ⟨i.toNat, Nat.le_refl _, by omega, h⟩))
            · rcases op23_rule4_tradeFootprint_sub hd hfL hfT hFt with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inr ⟨i.toNat, Nat.le_refl _, by omega, h⟩))
        by_cases hM4 : (modeI == 4) = true
        · have hM4Eq : modeI = 4 := beq_iff_eq.mp hM4
          simp only [show (s.readU8 (ixPtr + (2 + i * 18)) == 4) = true from hM4, ↓reduceIte] at hok
          rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hNet, hRest⟩
          by_cases hTLg : (s.readU8 (ixPtr + (2 + i * 18 + 1)) != 0) = true
          · simp only [hTLg, ↓reduceIte] at hNet
            have hE := kernel_tradeNettedCore_spec dData mD takerData lpData argsBuf sa5 s1
              hd hMI hfT hfL hDMI hDT hDL hMTI hMLI hTL hSpA hNet
            have hCl := hE.cap.2.2.1; rw [hSa5_ep, hSa5_aw, hMktEqSa MktOff.markPrice (by decide), hCapEqSa] at hCl
            exact ⟨s1, liftMem (Or.inl ⟨rfl, rfl⟩) hE.core.memOut, hE.cf,
              fun hC => hCl (by
                rcases hC with h | h
                · rw [hM4Eq] at h; exact absurd h (by decide)
                · exact Or.inr (Or.inl ⟨Or.inr rfl, h.2⟩)), hRest⟩
          · simp only [hTLg, Bool.false_eq_true, ↓reduceIte] at hNet
            have hE := kernel_tradeNettedCore_spec dData mD lpData takerData argsBuf sa5 s1
              hd hMI hfL hfT hDMI hDL hDT hMLI hMTI (spansDisjoint_symm hTL) hSpA hNet
            have hCl := hE.cap.2.2.1; rw [hSa5_ep, hSa5_aw, hMktEqSa MktOff.markPrice (by decide), hCapEqSa] at hCl
            exact ⟨s1, liftMem (Or.inr ⟨rfl, rfl⟩) hE.core.memOut, hE.cf,
              fun hC => hCl (by
                rcases hC with h | h
                · rw [hM4Eq] at h; exact absurd h (by decide)
                · exact Or.inr (Or.inl ⟨Or.inr rfl, h.2⟩)), hRest⟩
        · simp only [show (s.readU8 (ixPtr + (2 + i * 18)) == 4) = false from Bool.eq_false_iff.mpr hM4, Bool.false_eq_true, ↓reduceIte] at hok
          rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hCore, hRest⟩
          by_cases hTLg : (s.readU8 (ixPtr + (2 + i * 18 + 1)) != 0) = true
          · simp only [hTLg, ↓reduceIte] at hCore
            have hE := (kernel_tradeCore_spec dData mD takerData lpData argsBuf sa5 s1
              hd hMI hfT hfL hDMI hDT hDL hMTI hMLI hTL (hSpA.mono (by omega)) hCore).mono (n2 := 2232) (by omega)
            have hCl := hE.cap.2.2.1; rw [hSa5_mode, hSa5_ep, hSa5_aw, hMktEqSa MktOff.markPrice (by decide), hCapEqSa] at hCl
            exact ⟨s1, liftMem (Or.inl ⟨rfl, rfl⟩) hE.core.memOut, hE.cf,
              fun h => hCl (h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))), hRest⟩
          · simp only [hTLg, Bool.false_eq_true, ↓reduceIte] at hCore
            have hE := ((kernel_tradeCore_spec dData mD lpData takerData argsBuf sa5 s1
              hd hMI hfL hfT hDMI hDL hDT hMLI hMTI (spansDisjoint_symm hTL) (hSpA.mono (by omega)) hCore).mono (n2 := 2232) (by omega))
            have hCl := hE.cap.2.2.1; rw [hSa5_mode, hSa5_ep, hSa5_aw, hMktEqSa MktOff.markPrice (by decide), hCapEqSa] at hCl
            exact ⟨s1, liftMem (Or.inr ⟨rfl, rfl⟩) hE.core.memOut, hE.cf,
              fun h => hCl (h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))), hRest⟩
      rcases hCoreStep with ⟨s1, hS1Mem, hS1Cf, hClampI, hRest⟩
      have hMktVi1 : ∀ j, j < i.toNat + 1 → MktPtrValid (AccountView.dataPtr (mktAt j)) := fun j hj => hMktV j (by omega)
      have hStep1Mem : memEqOutside s1.mem s.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan takerData PflOff.size x ∨ inSpan lpData PflOff.size x ∨ op23_rule4_mktFootprint mktAt i.toNat (i.toNat + 1) x)) := by
        intro x hx
        have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
        exact (hS1Mem x hx).trans (hSaAcc x (by omega))
      have hStep1Sp : StackStep s s1 2232 := ⟨hSaSp ▸ hS1Cf.1.1, hSaSp ▸ hS1Cf.1.2⟩
      have hSp1 : StackRoom s1 ((k.toNat - (i + 1).toNat) * 2232) :=
        hStep1Sp.room_after (need := (k.toNat - (i + 1).toNat) * 2232) (hSp.mono (by rw [hI1]; omega))
      have hStep1StackOut : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat →
          (x.toNat < argsBuf.toNat ∨ argsBuf.toNat + 40 ≤ x.toNat) → s1.mem x = s.mem x := fun x hx1 hx2 hxA =>
        (hS1Cf.2 x (by rw [hSaSp]; exact hx1) hx2).trans (hSaOut x hxA)
      have hCtxRd64 : ∀ c : UInt64, c.toNat + 8 ≤ 40 → s1.readU64 (ctxBuf + c) = s.readU64 (ctxBuf + c) := fun c hc =>
        readU64_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx => by
          unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by omega)] at hx
          exact hStep1StackOut x (by omega) (by omega) (by rcases hDisjAC with h | h <;> omega)
      have hMktArr1 : ∀ j, (i + 1).toNat ≤ j → j < k.toNat → s1.readU64 (mktArr + UInt64.ofNat (j * 8)) = mktAt j := fun j hj1 hj2 => by
        rw [← hMktArr j (by omega) hj2]
        have hA : (mktArr + UInt64.ofNat (j * 8)).toNat = mktArr.toNat + j * 8 := u64_add_ofNat_toNat_noWrap (by omega)
        exact readU64_eq_of_mem_agree (by rw [hA]; omega) fun x hx => by
          unfold inSpanNat at hx; rw [hA] at hx
          exact hStep1StackOut x (by omega) (by omega) (by rcases hDisjAM with h | h <;> omega)
      have hNotInIx : ∀ o : Nat, o < 2 + k.toNat * 18 →
          s1.mem (ixPtr + UInt64.ofNat o) = s.mem (ixPtr + UInt64.ofNat o) := fun o ho => by
        have hInIx : inSpan ixPtr (UInt64.ofNat (2 + k.toNat * 18)) (ixPtr + UInt64.ofNat o) := by
          unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
        refine hStep1Mem _ ?_; rintro (hSt | hD | hT | hL | hM)
        · rw [u64_add_ofNat_toNat_noWrap (by omega)] at hSt; omega
        · exact not_inSpan_of_spansDisjoint hIxDisjD hD hInIx
        · exact not_inSpan_of_spansDisjoint hIxDisjT hT hInIx
        · exact not_inSpan_of_spansDisjoint hIxDisjL hL hInIx
        · rcases op23_rule4_mktFootprint_sub hMktVi1 hM with ⟨j, _, hj2, hMJ⟩
          exact not_inSpan_of_spansDisjoint (hIxDisjM j (by omega)) hMJ hInIx
      have hNotInMc : ∀ o : Nat, o < 16 + k.toNat * 16 →
          s1.mem (mcData + UInt64.ofNat o) = s.mem (mcData + UInt64.ofNat o) := fun o ho => by
        have hInMc : inSpan mcData (UInt64.ofNat (16 + k.toNat * 16)) (mcData + UInt64.ofNat o) := by
          unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
        refine hStep1Mem _ ?_; rintro (hSt | hD | hT | hL | hM)
        · rw [u64_add_ofNat_toNat_noWrap (by omega)] at hSt; omega
        · exact not_inSpan_of_spansDisjoint hMcDisjD hD hInMc
        · exact not_inSpan_of_spansDisjoint hMcDisjT hT hInMc
        · exact not_inSpan_of_spansDisjoint hMcDisjL hL hInMc
        · rcases op23_rule4_mktFootprint_sub hMktVi1 hM with ⟨j, _, hj2, hMJ⟩
          exact not_inSpan_of_spansDisjoint (hMcDisjM j (by omega)) hMJ hInMc
      have hNotInMktGt : ∀ j, (i + 1).toNat ≤ j → j < k.toNat →
          ∀ x, inSpan (AccountView.dataPtr (mktAt j)) MktOff.size x → s1.mem x = s.mem x := fun j hj1 hj2 x hx => by
        have hjV := hMktV j hj2
        refine hStep1Mem x ?_; rintro (hSt | hD | hT | hL | hM)
        · have := hjV.1; unfold inSpan at hx; omega
        · exact not_inSpan_of_spansDisjoint (hDM j hj2) hx hD
        · exact not_inSpan_of_spansDisjoint (hMT j hj2) hT hx
        · exact not_inSpan_of_spansDisjoint (hML j hj2) hL hx
        · rcases op23_rule4_mktFootprint_sub hMktVi1 hM with ⟨j0, hj0_1, hj0_2, hMJ0⟩
          have hne : j ≠ j0 := by rw [hI1] at hj1; omega
          exact not_inSpan_of_spansDisjoint (hMM j j0 hj2 (by omega) hne) hMJ0 hx
      have hIxRd8_1 : ∀ j (hj1 : (i + 1).toNat ≤ j) (hj2 : j < k.toNat) (o : Nat), o < 18 →
          s1.readU8 (ixPtr + UInt64.ofNat (2 + j * 18 + o)) = s.readU8 (ixPtr + UInt64.ofNat (2 + j * 18 + o)) := fun j _ hj2 o ho =>
        have hJ18 : j * 18 + 18 ≤ k.toNat * 18 := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 18 hj2
        hNotInIx (2 + j * 18 + o) (by omega)
      have hIxRd64_1 : ∀ j (hj1 : (i + 1).toNat ≤ j) (hj2 : j < k.toNat) (o : Nat), o + 8 ≤ 18 →
          s1.readU64 (ixPtr + UInt64.ofNat (2 + j * 18 + o)) = s.readU64 (ixPtr + UInt64.ofNat (2 + j * 18 + o)) := fun j _ hj2 o ho => by
        have hJ18 : j * 18 + 18 ≤ k.toNat * 18 := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 18 hj2
        have hP := u64_add_ofNat_toNat_noWrap (a := ixPtr) (k := 2 + j * 18 + o) (by omega)
        refine readU64_eq_of_mem_agree (by rw [hP]; omega) fun x hx => ?_
        unfold inSpanNat at hx; rw [hP] at hx
        have hEq : x = ixPtr + UInt64.ofNat (x.toNat - ixPtr.toNat) := UInt64.toNat_inj.mp (by
          rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega)
        rw [hEq]; exact hNotInIx _ (by omega)
      have hMcRd64_1 : ∀ j (hj1 : (i + 1).toNat ≤ j) (hj2 : j < k.toNat) (o : Nat), o + 8 ≤ 16 →
          s1.readU64 (mcData + UInt64.ofNat (16 + j * 16 + o)) = s.readU64 (mcData + UInt64.ofNat (16 + j * 16 + o)) := fun j _ hj2 o ho => by
        have hJ16 : j * 16 + 16 ≤ k.toNat * 16 := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 16 hj2
        have hP := u64_add_ofNat_toNat_noWrap (a := mcData) (k := 16 + j * 16 + o) (by omega)
        refine readU64_eq_of_mem_agree (by rw [hP]; omega) fun x hx => ?_
        unfold inSpanNat at hx; rw [hP] at hx
        have hEq : x = mcData + UInt64.ofNat (x.toNat - mcData.toNat) := UInt64.toNat_inj.mp (by
          rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega)
        rw [hEq]; exact hNotInMc _ (by omega)
      have hMktRd64_1 : ∀ j (hj1 : (i + 1).toNat ≤ j) (hj2 : j < k.toNat) (o : UInt64), o.toNat + 8 ≤ MktOff.size.toNat →
          s1.readU64 (AccountView.dataPtr (mktAt j) + o) = s.readU64 (AccountView.dataPtr (mktAt j) + o) := fun j hj1 hj2 o ho =>
        readU64_eq_of_memEqRange ((hMktV j hj2).off_noWrap (off := o) (w := 8) ho (by decide)).2.1
          fun x hx => hNotInMktGt j hj1 hj2 x ((hMktV j hj2).inSpan_sub ho hx)
      have hModes1 : ∀ j, (i + 1).toNat ≤ j → j < k.toNat →
          let m := s1.readU8 (ixPtr + UInt64.ofNat (2 + j * 18)); m = 0 ∨ m = 1 ∨ m = 4 := fun j hj1 hj2 => by
        dsimp only
        have hEqM := hIxRd8_1 j hj1 hj2 0 (by decide)
        rw [Nat.add_zero] at hEqM; rw [hEqM]
        exact hModes j (by omega) hj2
      have hRec := op23_settleLoop_rule4_spec dData takerData lpData ixPtr mktArr mcData argsBuf ctxBuf k mktAt
        hK hd hfT hfL hDT hDL hTL hMktV hDM hMT hML hMM
        hCtxLo hMktArrLo hArgsLo hDisjAC hDisjAM
        hIxAcc hIxDisjD hIxDisjT hIxDisjL hIxDisjM
        hMcAcc hMcDisjD hMcDisjT hMcDisjL hMcDisjM
        (i + 1) (by omega) s1 s' hSp1
        (Nat.le_trans hStep1Sp.2 hSpBelowC) (Nat.le_trans hStep1Sp.2 hSpBelowM) (Nat.le_trans hStep1Sp.2 hSpBelowA)
        ((hCtxRd64 0 (by decide)).trans hCtx0) ((hCtxRd64 8 (by decide)).trans hCtx8)
        ((hCtxRd64 16 (by decide)).trans hCtx16) ((hCtxRd64 24 (by decide)).trans hCtx24)
        ((hCtxRd64 32 (by decide)).trans hCtx32) hMktArr1 hModes1 hRest
      rcases hRec with ⟨hRecMem, hRecSp, hRecPost⟩
      refine ⟨?_, ?_, fun j hj1 hj2 => ?_⟩
      · intro x hOut
        have hNot1 : ¬ MemStackOr (fun y => inSpan dData DexOff.size y ∨ inSpan takerData PflOff.size y ∨ inSpan lpData PflOff.size y ∨ op23_rule4_mktFootprint mktAt i.toNat (i.toNat + 1) y) x := by
          rintro (hSt | hD | hT | hL | ⟨j, hj1', hj2', hm⟩)
          · exact hOut (Or.inl hSt)
          · exact hOut (Or.inr (Or.inl hD))
          · exact hOut (Or.inr (Or.inr (Or.inl hT)))
          · exact hOut (Or.inr (Or.inr (Or.inr (Or.inl hL))))
          · exact hOut (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj1', by omega, hm⟩))))
        have hNotR : ¬ MemStackOr (fun y => inSpan dData DexOff.size y ∨ inSpan takerData PflOff.size y ∨ inSpan lpData PflOff.size y ∨ op23_rule4_mktFootprint mktAt (i + 1).toNat k.toNat y) x := by
          rintro (hSt | hD | hT | hL | ⟨j, hj1', hj2', hm⟩)
          · exact hOut (Or.inl hSt)
          · exact hOut (Or.inr (Or.inl hD))
          · exact hOut (Or.inr (Or.inr (Or.inl hT)))
          · exact hOut (Or.inr (Or.inr (Or.inr (Or.inl hL))))
          · exact hOut (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, hj2', hm⟩))))
        exact (hRecMem x hNotR).trans (hStep1Mem x hNot1)
      · have hSum : 2232 + (k.toNat - (i + 1).toNat) * 2232 = (k.toNat - i.toNat) * 2232 := by rw [hI1]; omega
        exact hSum ▸ hStep1Sp.trans hRecSp
      · by_cases hEqJ : j = i.toNat
        · subst j
          dsimp only
          have hIx1' : (ixPtr + UInt64.ofNat (2 + i.toNat * 18 + 1)) = ixPtr + (2 + i * 18 + 1) := by
            have h := hIxAdd 1 (by decide)
            rw [show (1 : UInt64).toNat = 1 from rfl] at h
            rw [← h]
          have hIx2' : (ixPtr + UInt64.ofNat (2 + i.toNat * 18 + 2)) = ixPtr + (2 + i * 18 + 2) := by
            have h := hIxAdd 2 (by decide)
            rw [show (2 : UInt64).toNat = 2 from rfl] at h
            rw [← h]
          have hIx10' : (ixPtr + UInt64.ofNat (2 + i.toNat * 18 + 10)) = ixPtr + (2 + i * 18 + 10) := by
            have h := hIxAdd 10 (by decide)
            rw [show (10 : UInt64).toNat = 10 from rfl] at h
            rw [← h]
          rw [← hIxOffI, hIx1', hIx2', hIx10', ← hEpEq, ← hFqEq]
          refine ⟨hEpPos, hEpMax, hFqPos, hFqMax, fun hLimNz => ?_, fun hm0 => ?_⟩
          · have ⟨hBuy, hSell⟩ := hLim hLimNz
            have hTbIff : ((if (modeI != 1 && tLongI != 0) || (modeI == 1 && tLongI == 0) then (1 : UInt8) else 0) ≠ 0) ↔
                ((modeI ≠ 1 ∧ tLongI ≠ 0) ∨ (modeI = 1 ∧ tLongI = 0)) := by
              by_cases h1 : modeI = 1 <;> by_cases h2 : tLongI = 0 <;> simp [h1, h2]
            exact ⟨fun hT => hBuy (hTbIff.mpr hT), fun hF => hSell (Classical.not_not.mp (mt hTbIff.mp hF))⟩
          · have hCond : (modeI = 0 ∨ modeI = 2 ∨ modeI = 3) ∨ ((modeI = 1 ∨ modeI = 4) ∧ allowWideI = 0) := by
              rcases hm0 with h0 | hL0
              · exact Or.inl (Or.inl h0)
              · rcases hModeI with h0 | h1 | h4
                · exact Or.inl (Or.inl h0)
                · exact Or.inr ⟨Or.inl h1, by simp only [allowWideI, limI, hL0]; decide⟩
                · exact Or.inr ⟨Or.inr h4, by simp only [allowWideI, limI, hL0]; decide⟩
            exact hClampI hCond (by omega)
        · have hjGt : (i + 1).toNat ≤ j := by omega
          have hP := hRecPost j hjGt hj2
          dsimp only at hP ⊢
          have hIx0 := hIxRd8_1 j hjGt hj2 0 (by decide); rw [Nat.add_zero] at hIx0
          have hMc0 := hMcRd64_1 j hjGt hj2 0 (by decide); rw [Nat.add_zero] at hMc0
          rw [hIx0, hIxRd8_1 j hjGt hj2 1 (by decide),
              hIxRd64_1 j hjGt hj2 2 (by decide), hIxRd64_1 j hjGt hj2 10 (by decide),
              hMc0, hMcRd64_1 j hjGt hj2 8 (by decide),
              hMktRd64_1 j hjGt hj2 MktOff.markPrice (by decide)] at hP
          have hCapEq1 : svmMktOpenSpreadCapBps (AccountView.dataPtr (mktAt j)) s1 =
              svmMktOpenSpreadCapBps (AccountView.dataPtr (mktAt j)) s := by
            unfold svmMktOpenSpreadCapBps
            rw [hMktRd64_1 j hjGt hj2 MktOff.imBps (by decide), hMktRd64_1 j hjGt hj2 MktOff.mmBps (by decide)]
          rwa [hCapEq1] at hP
    · unfold Program.settleMatcherOffersLoop at hok
      simp only [hLt8, ↓reduceDIte] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx24] at hok
      simp only [hLtK, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
      have hNotLt : ¬ i.toNat < k.toNat := fun h => hLtK (UInt64.lt_iff_toNat_lt.mpr h)
      have hEqIK : i.toNat = k.toNat := by omega
      rw [hEqIK]
      exact ⟨memEqOutside_refl _ _, StackStep.refl _ _, fun j hj1 hj2 => by omega⟩
  · unfold Program.settleMatcherOffersLoop at hok
    simp only [hLt8, ↓reduceDIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    have hNotLt : ¬ i.toNat < 8 := fun h => hLt8 (UInt64.lt_iff_toNat_lt.mpr h)
    have hEqIK : i.toNat = k.toNat := by omega
    rw [hEqIK]
    exact ⟨memEqOutside_refl _ _, StackStep.refl _ _, fun j hj1 hj2 => by omega⟩
termination_by (MAX_LEGS.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hLt8
  have h8 : MAX_LEGS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have _hadd : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem op23_parse_prefix_spec
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    let s := serializeTxWithCpi c metas signers ix progId hCpi
    let specs := txAccSpecs c metas signers
    ∃ (k : UInt64),
      k = (s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toUInt64 ∧
      1 ≤ k.toNat ∧ k.toNat ≤ 8 ∧ ∃ (_ : 6 + k.toNat ≤ metas.length), 2 + k.toNat * 18 ≤ ix.size ∧
      (specs[0]'(by rw [txAccSpecs_length]; omega)).isDup = false ∧
      (specs[1]'(by rw [txAccSpecs_length]; omega)).isDup = false ∧
      (specs[2]'(by rw [txAccSpecs_length]; omega)).isDup = false ∧
      (specs[3]'(by rw [txAccSpecs_length]; omega)).isDup = false ∧
      (specs[4]'(by rw [txAccSpecs_length]; omega)).isDup = false ∧
      (specs[5]'(by rw [txAccSpecs_length]; omega)).isDup = false ∧
      s.mem (accPtr ACC_MEM_LO specs 5 + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU64 (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) = PflOff.size ∧
      readPubkey s (AccountView.ownerPtr (accPtr ACC_MEM_LO specs 5)) =
        readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) ∧
      readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) ≠ progId ∧
      16 + k.toNat * 16 ≤ (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat ∧
      ∃ curSlot st12,
        st12.stackSp = STACK_MEM_HI - 576 ∧ st12.cpiHandler = hCpi ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → st12.mem x = s.mem x) ∧
        st12.mem (STACK_MEM_HI - 520) = 2 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 0) = AccountView.keyPtr (accPtr ACC_MEM_LO specs 0) ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 8) = afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 16) = afterAccsPtr ACC_MEM_LO specs + 8 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 24) = STACK_MEM_HI - 104 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 32) = STACK_MEM_HI - 520 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 40) = k ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 48) = curSlot ∧
        (do
          let afterMkts ← Program.prepMatcherOffersLoop (accPtr ACC_MEM_LO specs 6) (STACK_MEM_HI - 576) 0
          let reqLen := 32 + k * 48
          if UInt64.ofNat metas.length >= 7 + k then do
            SolanaM.require ((← rawLoadU8 afterMkts) == ABI.nonDupMarker) PErr.aliasedAccounts
            Program.cpiCallMatcher (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) afterMkts
              (accPtr ACC_MEM_LO specs 3) (STACK_MEM_HI - 520) ((reqLen <<< 8) ||| 3)
          else
            Program.cpiCallMatcher (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) 0 0
              (STACK_MEM_HI - 520) ((reqLen <<< 8) ||| 1)
          Program.validateMatcherHeader (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5))
            (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 8) + 1)
          let trailCnt := if UInt64.ofNat metas.length > 6 + k then UInt64.ofNat metas.length - (6 + k) else 0
          let freshCtx ← stackAlloc 40
          storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size)
          storeU64 freshCtx 8 (STACK_MEM_HI - 104); storeU64 freshCtx 16 k
          storeU64 freshCtx 24 afterMkts; storeU64 freshCtx 32 trailCnt
          let argsBuf ← stackAlloc 40; storeU64 argsBuf 32 freshCtx
          storeU64 (STACK_MEM_HI - 576) 0 (afterAccsPtr ACC_MEM_LO specs + 8)
          storeU64 (STACK_MEM_HI - 576) 8 (STACK_MEM_HI - 104)
          storeU64 (STACK_MEM_HI - 576) 16 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5))
          storeU64 (STACK_MEM_HI - 576) 24 k; storeU64 (STACK_MEM_HI - 576) 32 argsBuf
          Program.settleMatcherOffersLoop (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
            (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3))
            (STACK_MEM_HI - 576) 0) st12 = .ok () sPost := by
  let s := serializeTxWithCpi c metas signers ix progId hCpi
  let specs := txAccSpecs c metas signers
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hSpEq : s.stackSp = STACK_MEM_HI := hRes.1
  have hCpiEq : s.cpiHandler = hCpi := rfl
  have hSz64 : UInt64.size = 2 ^ 64 := rfl
  have hProgIdEq : readPubkey s (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = progId := by
    have hno := hB.2.2
    have hAft : (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs specs.length :=
      hv.accPtr_toNat (Nat.le_refl _)
    have hTot : accOffsetNat specs specs.length ≤ totalAccsBytes specs := accOffsetNat_le_total (Nat.le_refl _)
    dsimp only [specs] at hAft hTot
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have hIxU : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' (by omega)
    have hP1 : (afterAccsPtr ACC_MEM_LO specs + 8).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length + 8 := by
      dsimp only [specs]
      rw [u64_add_toNat_noWrap (by rw [hAft, h8n]; omega), hAft, h8n]
    have hP2 : (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat + 32 ≤ 2 ^ 64 := by
      dsimp only [specs] at hP1 ⊢
      rw [u64_add_toNat_noWrap (by rw [hP1, hIxU]; omega), hP1, hIxU]; omega
    exact (readPubkey_eq_of_mem_agree (s1 := s) (s2 := serializeTx c metas signers ix progId) hP2
      (fun x _ => congrFun (serializeTxWithCpi_mem c metas signers ix progId hCpi) x)).trans
        (serializeTx_progId_eq c metas signers ix progId hB)
  have hLenMetas : specs.length = metas.length := txAccSpecs_length c metas signers
  have hIxU : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' (by have := hB.2.2; omega)
  have hMetasU : (UInt64.ofNat metas.length).toNat = metas.length := by
    rw [← hLenMetas, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
  unfold Program.handleTradeWithMatcher at hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨⟨n, dex, ixSl, progIdPtr⟩, s0, hP, hCall⟩
  rw [hv.parseIxOnly_valid] at hP; cases hP; dsimp only at hCall
  have ⟨hN7Ix20, hCall⟩ := bind_require_ok hCall
  have hCall := bind_loadU8_ok hCall
  let k : UInt64 := (s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toUInt64
  have ⟨hkBnd, hCall⟩ := bind_require_ok hCall
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hkBnd
  have hkPos : 1 ≤ k.toNat := by have : (1 : UInt64).toNat = 1 := rfl; exact UInt64.le_iff_toNat_le.mp hkBnd.1
  have hkLe : k.toNat ≤ 8 := by have : MAX_LEGS.toNat = 8 := rfl; exact UInt64.le_iff_toNat_le.mp hkBnd.2
  have ⟨hNGe, hCall⟩ := bind_require_ok hCall; simp only [decide_eq_true_eq] at hNGe
  have ⟨hIxGe, hCall⟩ := bind_require_ok hCall; simp only [decide_eq_true_eq] at hIxGe
  have hLen6k : 6 + k.toNat ≤ metas.length := by
    have h6k : (6 + k).toNat = 6 + k.toNat := u64_add_toNat_noWrap (by have : (6 : UInt64).toNat = 6 := rfl; omega)
    have hLe := UInt64.le_iff_toNat_le.mp hNGe
    rw [txAccSpecs_length] at hLe
    rw [h6k, hMetasU] at hLe; exact hLe
  have hIx2k : 2 + k.toNat * 18 ≤ ix.size := by
    have h18 : (k * 18).toNat = k.toNat * 18 := by rw [UInt64.toNat_mul, show (18 : UInt64).toNat = 18 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h2 : (2 + k * 18).toNat = 2 + k.toNat * 18 := by rw [u64_add_toNat_noWrap (by rw [h18]; have : (2 : UInt64).toNat = 2 := rfl; omega), h18]; rfl
    have hLe := UInt64.le_iff_toNat_le.mp hIxGe; rw [h2, hIxU] at hLe; exact hLe
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, _, hN0, hCall⟩; rw [hv.nextCursor_at (by rw [hLenMetas]; omega), show (0 + 1 : Nat) = 1 from rfl] at hN0; cases hN0
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, _, hN1, hCall⟩; rw [hv.nextCursor_at (by rw [hLenMetas]; omega), show (1 + 1 : Nat) = 2 from rfl] at hN1; cases hN1
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, _, hN2, hCall⟩; rw [hv.nextCursor_at (by rw [hLenMetas]; omega), show (2 + 1 : Nat) = 3 from rfl] at hN2; cases hN2
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, _, hN3, hCall⟩; rw [hv.nextCursor_at (by rw [hLenMetas]; omega), show (3 + 1 : Nat) = 4 from rfl] at hN3; cases hN3
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, _, hN4, hCall⟩; rw [hv.nextCursor_at (by rw [hLenMetas]; omega), show (4 + 1 : Nat) = 5 from rfl] at hN4; cases hN4
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, _, hN5, hCall⟩; rw [hv.nextCursor_at (by rw [hLenMetas]; omega), show (5 + 1 : Nat) = 6 from rfl] at hN5; cases hN5
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd0Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd1Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd2Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd3Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd4Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd5Ok, hCall⟩
  have hNd0 := nonDup_of_marker_on_validInput hv (by rw [hLenMetas]; omega) ((prog_requireNonDup_ok_iff ..).mp hNd0Ok).1
  have hNd1 := nonDup_of_marker_on_validInput hv (by rw [hLenMetas]; omega) ((prog_requireNonDup_ok_iff ..).mp hNd1Ok).1
  have hNd2 := nonDup_of_marker_on_validInput hv (by rw [hLenMetas]; omega) ((prog_requireNonDup_ok_iff ..).mp hNd2Ok).1
  have hNd3 := nonDup_of_marker_on_validInput hv (by rw [hLenMetas]; omega) ((prog_requireNonDup_ok_iff ..).mp hNd3Ok).1
  have hNd4 := nonDup_of_marker_on_validInput hv (by rw [hLenMetas]; omega) ((prog_requireNonDup_ok_iff ..).mp hNd4Ok).1
  have hNd5 := nonDup_of_marker_on_validInput hv (by rw [hLenMetas]; omega) ((prog_requireNonDup_ok_iff ..).mp hNd5Ok).1
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrt5Ok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hCm0, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hCm1, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hCm3, hCall⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm0 with ⟨_, hLen0, _, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm1 with ⟨_, hLen1, _, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm3 with ⟨_, hLen3, _, _⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hCall with ⟨_, _, hCall⟩
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (PureM.isExecutable _) hCall with ⟨_, _, hCall⟩; have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hCall with ⟨_, hMpNeOk, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, hOwn5Ok, hCall⟩
  rcases bind_pureM_ok (PureM.dataLen _) hCall with ⟨mcDL, hMcDLOk, hCall⟩
  have hMcDLEq : mcDL = s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) := by unfold AccountView.dataLen rawLoadU64 at hMcDLOk; cases hMcDLOk; rfl
  have ⟨hMcLenGe, hCall⟩ := bind_require_ok hCall; simp only [decide_eq_true_eq] at hMcLenGe
  have hMcLenNat : 16 + k.toNat * 16 ≤ (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat := by
    rw [hMcDLEq] at hMcLenGe
    have h16k : (k * 16).toNat = k.toNat * 16 := by rw [UInt64.toNat_mul, show (16 : UInt64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h16 : (16 + k * 16).toNat = 16 + k.toNat * 16 := by rw [u64_add_toNat_noWrap (by rw [h16k]; have : (16 : UInt64).toNat = 16 := rfl; omega), h16k]; rfl
    have hLe := UInt64.le_iff_toNat_le.mp hMcLenGe; rw [h16] at hLe; exact hLe
  have hCall := bind_loadU64_ok hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨curSlot, sClk, hClk, hCall⟩
  have hClkEq : LeanSVM.getClockSlot s = .ok curSlot sClk := by
    unfold Program.getClockSlot at hClk; unfold LeanSVM.getClockSlot LeanSVM.getClock
    simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] at hClk ⊢
    exact hClk
  have h40 : 40 ≤ s.stackSp.toNat := by rw [hSpEq]; decide
  have hNe : s.stackSp - 40 ≠ 0 := by rw [hSpEq]; decide
  have ⟨_, hClkSp, hClkMem⟩ := getClockSlot_ok_spec curSlot s sClk h40 hNe hClkEq
  have hClkCpi : sClk.cpiHandler = s.cpiHandler := by
    unfold LeanSVM.getClockSlot at hClkEq
    simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff] at hClkEq
    rcases hClkEq with ⟨buf, s1, ⟨hbuf, rfl⟩, rc, s2, hclk, _, s3, ⟨_, rfl⟩, _, rfl⟩
    have hAlign : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
    rw [hAlign] at hbuf; subst hbuf; unfold getClock sysGetClock at hclk
    have hne : (s.stackSp - 40 == 0) = false := beq_false_of_ne hNe
    rw [hne] at hclk; simp only [Bool.false_eq_true, ↓reduceIte] at hclk; cases hclk; rfl
  have hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = s.mem x := fun x hx =>
    hClkMem x (fun hin => by
      unfold inSpan at hin; rw [hSpEq] at hin
      have h1 : (STACK_MEM_HI - 40).toNat = 0x300000000 - 40 := by decide
      have h2 : (40 : UInt64).toNat = 40 := rfl; have h3 : ACC_MEM_LO.toNat = 0x400000000 := rfl; omega)
  obtain ⟨st12, hSt12Sp, hSt12Cpi, hSt12Acc, hSt12Req0, hC0, hC8, hC16, hC24, hC32, hC40, hC48, hCall⟩ :=
    op23_req_ctx_setup (s := s) (by rw [hClkSp, hSpEq]) (hClkCpi.trans hCpiEq) hClkAcc hCall
  have hMpNe : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) ≠ progId := by
    have h := ((prog_requireKeyNe_ok_iff ..).mp hMpNeOk).1
    change readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) ≠
      readPubkey s (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) at h
    rwa [hProgIdEq] at h
  refine ⟨k, rfl, hkPos, hkLe, hLen6k, hIx2k, hNd0, hNd1, hNd2, hNd3, hNd4, hNd5,
    ((prog_requireWritable_ok_iff ..).mp hWrt5Ok).1, hLen0, hLen1, hLen3,
    ((prog_requireKeyEq_ok_iff ..).mp hOwn5Ok).1, hMpNe,
    hMcLenNat, curSlot, st12, hSt12Sp, hSt12Cpi, hSt12Acc, hSt12Req0, hC0, hC8, hC16, hC24, hC32, hC40, hC48, ?_⟩
  simpa only [specs, txAccSpecs_length] using hCall

private theorem op23_rule4_leg_post_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix)
    (k : UInt64)
    (hLen6k : 6 + k.toNat ≤ metas.length) (hIx2k : 2 + k.toNat * 18 ≤ ix.size)
    (i : Nat) (hiK : i < k.toNat) (hSlot : 6 + i < metas.length) (hMcSlot : 5 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact hMcSlot)).isDup = false)
    (hWrt5Orig : (serializeTx c metas signers ix df.percProgId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accIsWritableOffset) ≠ 0)
    (hMktNd : ∀ j (hj : j < k.toNat),
      ((txAccSpecs c metas signers)[6 + j]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hMktOr : ∀ j (hj : j < k.toNat),
      (c.acctOrEmpty (metas[6 + j]'(by omega)).key).data.size = MktOff.size.toNat)
    (hMktV : ∀ j (hj : j < k.toNat),
      MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j))))
    (hOr0 : (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = DexOff.size.toNat)
    (hOr1 : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = PflOff.size.toNat)
    (hOr3 : (c.acctOrEmpty (metas[3]'(by omega)).key).data.size = PflOff.size.toNat)
    (hMcSzGe : 16 + k.toNat * 16 ≤ (c.acctOrEmpty (metas[5]'hMcSlot).key).data.size)
    (hIxPtrNat : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
      ACC_MEM_LO.toNat + 16 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length)
    (hIxOk : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat ∧
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + 2 + k.toNat * 18 < 2 ^ 64)
    (hProgIdEq : readPubkey (serializeTx c metas signers ix df.percProgId)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) = df.percProgId)
    (sf13 sPost : SvmState)
    (hSf13CpiAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 40 ≤ x.toNat ∧
         x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 +
           (c.acctOrEmpty (metas[5]'hMcSlot).key).data.size + 10240) →
      sf13.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hSf13IxEq : ∀ x : UInt64, inSpan (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) (UInt64.ofNat (2 + k.toNat * 18)) x →
      sf13.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hSf13SlotEq : ∀ {idx : Nat} (hi : idx < metas.length), idx ≠ 5 →
      ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hi)).isDup = false → ∀ {sz : UInt64},
      sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hi).key).data.size →
      ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) sz x →
      sf13.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hLoopMem : memEqOutside sPost.mem sf13.mem (MemStackOr (fun x =>
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) PflOff.size x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) PflOff.size x ∨
      op23_rule4_mktFootprint (fun j => accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) 0 k.toNat x)))
    (hModeSf13 :
      let m := sf13.readU8 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + UInt64.ofNat (2 + i * 18))
      m = 0 ∨ m = 1 ∨ m = 4)
    (hMktWrtOrig : (serializeTx c metas signers ix df.percProgId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i) + ABI.accIsWritableOffset) ≠ 0)
    (hMktOwnOrig : readPubkey (serializeTx c metas signers ix df.percProgId)
        (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) =
      readPubkey (serializeTx c metas signers ix df.percProgId)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size))
    (hMktMagOrig : (serializeTx c metas signers ix df.percProgId).readU32
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + 0) = MAGIC_MARKET)
    (hP :
      let ixPtr := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8
      let mcData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
      let mode := sf13.readU8 (ixPtr + UInt64.ofNat (2 + i * 18))
      let tLong := sf13.readU8 (ixPtr + UInt64.ofNat (2 + i * 18 + 1))
      let maxQty := sf13.readU64 (ixPtr + UInt64.ofNat (2 + i * 18 + 2))
      let lim := sf13.readU64 (ixPtr + UInt64.ofNat (2 + i * 18 + 10))
      let ep := sf13.readU64 (mcData + UInt64.ofNat (16 + i * 16))
      let fq := sf13.readU64 (mcData + UInt64.ofNat (16 + i * 16 + 8))
      let mD := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))
      let takerBuys := (mode ≠ 1 ∧ tLong ≠ 0) ∨ (mode = 1 ∧ tLong = 0)
      0 < ep.toNat ∧ ep.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧ fq.toNat ≤ maxQty.toNat ∧
      (lim ≠ 0 →
        (takerBuys → ep.toNat ≤ lim.toNat) ∧ (¬ takerBuys → lim.toNat ≤ ep.toNat)) ∧
      ((mode = 0 ∨ lim = 0) →
        natAbsDiff ep.toNat (sf13.readU64 (mD + MktOff.markPrice)).toNat ≤
          mulDivNat (sf13.readU64 (mD + MktOff.markPrice)).toNat
            (svmMktOpenSpreadCapBps mD sf13).toNat BPS_DEN.toNat)) :
    let mode := byteArrayRead ix (2 + i * 18)
    let takerIsLong := byteArrayRead ix (2 + i * 18 + 1)
    let maxQty := byteArrayReadU64 ix (2 + i * 18 + 2)
    let limitPrice := byteArrayReadU64 ix (2 + i * 18 + 10)
    let takerBuys := (mode ≠ 1 ∧ takerIsLong ≠ 0) ∨ (mode = 1 ∧ takerIsLong = 0)
    let mcData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
    let execPrice := sPost.readU64 (mcData + UInt64.ofNat (16 + i * 16))
    let fillQty := sPost.readU64 (mcData + UInt64.ofNat (16 + i * 16 + 8))
    (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ 0 < maxQty.toNat ∧
    0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
    0 < fillQty.toNat ∧ fillQty.toNat ≤ maxQty.toNat ∧
    (0 < limitPrice.toNat →
      (takerBuys → execPrice.toNat ≤ limitPrice.toNat) ∧
      (¬ takerBuys → limitPrice.toNat ≤ execPrice.toNat)) ∧
    ∃ (mcAcct2 mAcct1 mAcct2 : ChainAcct),
      (commitTx c metas signers sPost).accts (metas[5]'hMcSlot).key = some mcAcct2 ∧
      (16 + (i + 1) * 16 ≤ mcAcct2.data.size →
        byteArrayReadU64 mcAcct2.data (16 + i * 16) = execPrice ∧
        byteArrayReadU64 mcAcct2.data (16 + i * 16 + 8) = fillQty) ∧
      c.accts (metas[6 + i]'hSlot).key = some mAcct1 ∧
      (commitTx c metas signers sPost).accts (metas[6 + i]'hSlot).key = some mAcct2 ∧
      isLiveMktAcct df.percProgId mAcct1 ∧ isLiveMktAcct df.percProgId mAcct2 ∧
      acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
      acctMktImBps mAcct2 = acctMktImBps mAcct1 ∧
      acctMktMmBps mAcct2 = acctMktMmBps mAcct1 ∧
      acctMktMaxMoveBps mAcct2 = acctMktMaxMoveBps mAcct1 ∧
      ((acctMktMmBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
        (acctMktOpenSpreadCapBps mAcct1).toNat =
          (acctMktImBps mAcct1).toNat - (acctMktMmBps mAcct1).toNat ∧
        ((acctMktMmBps mAcct1).toNat + (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
          (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktOpenSpreadCapBps mAcct1).toNat ∧
          (acctMktMmBps mAcct1).toNat + (acctMktOpenSpreadCapBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat)) ∧
      ((mode = 0 ∨ limitPrice = 0) →
        natAbsDiff execPrice.toNat (acctMktMarkPrice mAcct1).toNat ≤
          mulDivNat (acctMktMarkPrice mAcct1).toNat
            (acctMktOpenSpreadCapBps mAcct1).toNat BPS_DEN.toNat) := by
  let sOrig := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hMax10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSz64 : UInt64.size = 2 ^ 64 := rfl
  have hLenMetas : specs.length = metas.length := txAccSpecs_length c metas signers
  have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB hMcSlot hnd5
  have hDP5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hI5.2.1; rw [hMax10k] at this; omega)
  have hno := hB.2.2
  have hMcSize : 16 + (i + 1) * 16 ≤ 16 + k.toNat * 16 := by
    have hMul : (i + 1) * 16 ≤ k.toNat * 16 := Nat.mul_le_mul_right 16 hiK
    omega
  have hMcNotInLoop : ∀ o : Nat, o + 8 ≤ 16 →
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat (16 + i * 16 + o)) =
      sf13.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat (16 + i * 16 + o)) := fun o ho => by
    have hP5 := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) (k := 16 + i * 16 + o) (by rw [hDP5]; have := hI5.2.1; rw [hMax10k] at this; omega)
    refine readU64_eq_of_mem_agree (by rw [hP5]; rw [hDP5]; have := hI5.2.1; rw [hMax10k] at this; omega) fun x hx => ?_
    unfold inSpanNat at hx; rw [hP5] at hx
    have hIn5 : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) (UInt64.ofNat (16 + k.toNat * 16)) x := by
      unfold inSpan; rw [hDP5, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    refine hLoopMem x ?_; rintro (hSt | hD | hT | hL | hM)
    · have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have := hI5.1; rw [hDP5] at hx; omega
    · exact not_inSpan_of_spansDisjoint (slot_dataPtr_disjoint (progId := df.percProgId) (li := UInt64.ofNat (16 + k.toNat * 16)) hB (by omega) (by omega) (by decide) hnd5 hnd0 (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hMcSzGe) (by rw [hOr0]; exact Nat.le_refl _)) hD hIn5
    · exact not_inSpan_of_spansDisjoint (slot_dataPtr_disjoint (progId := df.percProgId) (li := UInt64.ofNat (16 + k.toNat * 16)) hB (by omega) (by omega) (by decide) hnd5 hnd1 (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hMcSzGe) (by rw [hOr1]; exact Nat.le_refl _)) hT hIn5
    · exact not_inSpan_of_spansDisjoint (slot_dataPtr_disjoint (progId := df.percProgId) (li := UInt64.ofNat (16 + k.toNat * 16)) hB (by omega) (by omega) (by decide) hnd5 hnd3 (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hMcSzGe) (by rw [hOr3]; exact Nat.le_refl _)) hL hIn5
    · rcases op23_rule4_mktFootprint_sub hMktV hM with ⟨j, _, hj2, hMJ⟩
      exact not_inSpan_of_spansDisjoint (slot_dataPtr_disjoint (progId := df.percProgId) (li := UInt64.ofNat (16 + k.toNat * 16)) hB (by omega) (by omega) (by omega) hnd5 (hMktNd j hj2) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hMcSzGe) (by rw [hMktOr j hj2]; exact Nat.le_refl _)) hMJ hIn5
  have hEpPost : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat (16 + i * 16)) =
      sf13.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat (16 + i * 16)) := hMcNotInLoop 0 (by decide)
  have hFqPost : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat (16 + i * 16 + 8)) =
      sf13.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + UInt64.ofNat (16 + i * 16 + 8)) := hMcNotInLoop 8 (by decide)
  have hIxSize : 2 + (i + 1) * 18 ≤ ix.size := by
    have hMul : (i + 1) * 18 ≤ k.toNat * 18 := Nat.mul_le_mul_right 18 hiK
    omega
  have ⟨hIxLo64, hIxHi64⟩ := hIxOk
  have hIxEq8 : ∀ o : Nat, o < 18 →
      sf13.readU8 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + UInt64.ofNat (2 + i * 18 + o)) = byteArrayRead ix (2 + i * 18 + o) := fun o ho => by
    have hIn : inSpan (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) (UInt64.ofNat (2 + k.toNat * 18))
        ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + UInt64.ofNat (2 + i * 18 + o)) := by
      have hMul : (i + 1) * 18 ≤ k.toNat * 18 := Nat.mul_le_mul_right 18 hiK
      rw [Nat.add_mul, Nat.one_mul] at hMul
      unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    exact (hSf13IxEq _ hIn).trans (serializeTx_ix_readU8 c metas signers ix df.percProgId hB (2 + i * 18 + o) (by omega))
  have hIxEq64 : ∀ o : Nat, o + 8 ≤ 18 →
      sf13.readU64 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + UInt64.ofNat (2 + i * 18 + o)) = byteArrayReadU64 ix (2 + i * 18 + o) := fun o ho => by
    have hMul : (i + 1) * 18 ≤ k.toNat * 18 := Nat.mul_le_mul_right 18 hiK
    rw [Nat.add_mul, Nat.one_mul] at hMul
    have hP0 := u64_add_ofNat_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) (k := 2 + i * 18 + o) (by omega)
    have hEq := readU64_eq_of_mem_agree (s1 := sf13) (s2 := sOrig) (by rw [hP0]; omega) fun x hx => by
      unfold inSpanNat at hx; rw [hP0] at hx
      exact hSf13IxEq x (by unfold inSpan; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
    exact hEq.trans (serializeTx_ix_readU64 c metas signers ix df.percProgId hB (2 + i * 18 + o) (by omega))
  have hModeB : byteArrayRead ix (2 + i * 18) = 0 ∨ byteArrayRead ix (2 + i * 18) = 1 ∨ byteArrayRead ix (2 + i * 18) = 4 := by
    rw [show (2 + i * 18 : Nat) = 2 + i * 18 + 0 from rfl, ← hIxEq8 0 (by decide)]; exact hModeSf13
  have hMaxQtyPos : 0 < (byteArrayReadU64 ix (2 + i * 18 + 2)).toNat := by
    rw [← hIxEq64 2 (by decide)]; exact Nat.lt_of_lt_of_le hP.2.2.1 hP.2.2.2.1
  have hPreMkt : ∃ mAcct1 : ChainAcct, c.accts (metas[6 + i]'hSlot).key = some mAcct1 ∧ isLiveMktAcct df.percProgId mAcct1 := by
    have hSzPos : 0 < (c.acctOrEmpty (metas[6 + i]'hSlot).key).data.size := by rw [hMktOr i hiK]; decide
    obtain ⟨mAcct1, hm1⟩ : ∃ mAcct1 : ChainAcct, c.accts (metas[6 + i]'hSlot).key = some mAcct1 := by
      cases hc : c.accts (metas[6 + i]'hSlot).key with
      | none => exfalso; have : (c.acctOrEmpty (metas[6 + i]'hSlot).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hc]; rfl
                omega
      | some a => exact ⟨a, rfl⟩
    have hOrEq : c.acctOrEmpty (metas[6 + i]'hSlot).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hm1]
    have hmSz : mAcct1.data.size = MktOff.size.toNat := by rw [← hOrEq]; exact hMktOr i hiK
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hSlot (hMktNd i hiK)
    have hOwnEq : mAcct1.owner = df.percProgId := by
      have := hI.2.2.2.2.1; rw [hOrEq] at this
      have hOw := hMktOwnOrig
      change readPubkey sOrig (AccountView.ownerPtr (accPtr ACC_MEM_LO specs (6 + i))) = readPubkey sOrig (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) at hOw
      rw [← this, hOw, hProgIdEq]
    have hMagEq : acctMagic mAcct1 = MAGIC_MARKET := by
      have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hSlot (hMktNd i hiK) (off := 0) (by rw [hOrEq, hmSz]; decide)
      rw [hOrEq] at hR; unfold acctMagic; rw [← hR]
      simpa [u64_add_0] using hMktMagOrig
    exact ⟨mAcct1, hm1, hOwnEq, hmSz, hMagEq⟩
  rcases hPreMkt with ⟨mAcct1, hm1, hLiveM1⟩
  have hWrtM : metaIsWritable metas (metas[6 + i]'hSlot).key = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hSlot (hMktNd i hiK) hMktWrtOrig
  have hWrt5 : metaIsWritable metas (metas[5]'hMcSlot).key = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hMcSlot hnd5 hWrt5Orig
  have hC2M := commitTx_writable_at_slot c metas signers sPost hWrtM hSlot rfl (hMktNd i hiK)
  have hC2Mc := commitTx_writable_at_slot c metas signers sPost hWrt5 hMcSlot rfl hnd5
  let mcAcct2 := readChainAcctFromSlot sPost (metas[5]'hMcSlot).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (c.acctOrEmpty (metas[5]'hMcSlot).key).executable
  let mAcct2 := readChainAcctFromSlot sPost (metas[6 + i]'hSlot).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) (c.acctOrEmpty (metas[6 + i]'hSlot).key).executable
  have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hSlot (hMktNd i hiK)
  have hDPj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) (by have := hIj.2.1; rw [hMax10k] at this; omega)
  have hHdrEq : ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))).toNat → sPost.mem x = sOrig.mem x := fun x hxLo hxHi => by
    have hNot5 : ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 40 ≤ x.toNat ∧
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + (c.acctOrEmpty (metas[5]'hMcSlot).key).data.size + 10240) := by
      have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hSlot hMcSlot (by omega) (hMktNd i hiK) hnd5
      rw [hDPj] at hxHi; rcases hD with h | h <;> omega
    have hSf13H : sf13.mem x = sOrig.mem x := hSf13CpiAcc x (by have := hIj.1; omega) hNot5
    have hDisjH : ∀ {idx : Nat} (hi : idx < metas.length) (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [hLenMetas]; exact hi)).isDup = false) {sz : UInt64},
        sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hi).key).data.size →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) sz x := fun {idx} hi hnd {sz} hsz =>
      slot_hdr_disj_dataPtr (progId := df.percProgId) (lj := sz) hB hSlot hi (hMktNd i hiK) hnd hsz hxLo hxHi
    refine (hLoopMem x ?_).trans hSf13H
    rintro (hSt | hD | hT | hL | hM)
    · have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have := hIj.1; omega
    · exact hDisjH (by omega) hnd0 (by rw [hOr0]; exact Nat.le_refl _) hD
    · exact hDisjH (by omega) hnd1 (by rw [hOr1]; exact Nat.le_refl _) hT
    · exact hDisjH (by omega) hnd3 (by rw [hOr3]; exact Nat.le_refl _) hL
    · rcases op23_rule4_mktFootprint_sub hMktV hM with ⟨j, _, hj2, hMJ⟩
      exact hDisjH (by omega) (hMktNd j hj2) (by rw [hMktOr j hj2]; exact Nat.le_refl _) hMJ
  have hM2Own : mAcct2.owner = df.percProgId := by
    have h40n : ABI.accOwnerOffset.toNat = 40 := rfl
    have hOwnPtr : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)).toNat + 40 :=
      ownerPtr_toNat_of_lt (by have := hIj.2.1; rw [hMax10k] at this; omega)
    have hEqO := readPubkey_eq_of_mem_agree (by rw [hOwnPtr]; omega) fun x hx =>
      hHdrEq x (by unfold inSpanNat at hx; rw [hOwnPtr] at hx; omega) (by unfold inSpanNat at hx; rw [hOwnPtr] at hx; rw [hDPj]; omega)
    change readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) = df.percProgId
    have hOw := hMktOwnOrig
    change readPubkey sOrig (AccountView.ownerPtr (accPtr ACC_MEM_LO specs (6 + i))) =
      readPubkey sOrig (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) at hOw
    dsimp only [specs] at hOw
    rw [hEqO, hOw, hProgIdEq]
  have hM2DL : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i) + ABI.accDataLenOffset)).toNat = MktOff.size.toNat := by
    have h80n : ABI.accDataLenOffset.toNat = 80 := rfl
    have hDL : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i) + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)).toNat + 80 :=
      ptr_add_nat ABI.accDataLenOffset 80 (by have := hIj.2.1; rw [hMax10k] at this; omega) h80n
    have hEqDL := readU64_eq_of_mem_agree (by rw [hDL]; omega) fun x hx =>
      hHdrEq x (by unfold inSpanNat at hx; rw [hDL] at hx; omega) (by unfold inSpanNat at hx; rw [hDL] at hx; rw [hDPj]; omega)
    rw [hEqDL, hIj.2.2.2.2.2.2.1, hMktOr i hiK, UInt64.toNat_ofNat_of_lt' (by decide)]
  have hM2Sz : mAcct2.data.size = MktOff.size.toNat := by
    have hS := readChainAcctFromSlot_size sPost (metas[6 + i]'hSlot).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))
      (c.acctOrEmpty (metas[6 + i]'hSlot).key).executable
    change mAcct2.data.size = (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i) + ABI.accDataLenOffset)).toNat at hS
    rw [hS, hM2DL]
  have hMktLt176Mem : ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 176 x →
      sPost.mem x = sOrig.mem x := fun x hx => by
    have hInM : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) MktOff.size x :=
      (hMktV i hiK).inSpan_sub (off := 0) (w := 176) (by decide) (by simpa [u64_add_0] using hx)
    have hSf := hSf13SlotEq hSlot (by omega) (hMktNd i hiK) (by rw [hMktOr i hiK]; exact Nat.le_refl _) x hInM
    refine (hLoopMem x ?_).trans hSf
    rintro (hSt | hD | hT | hL | ⟨j, _, hj2, hMJ⟩)
    · have := (hMktV i hiK).1; unfold inSpan at hInM; omega
    · exact not_inSpan_of_spansDisjoint (slot_dataPtr_disjoint (progId := df.percProgId) hB hSlot (by omega) (by omega) (hMktNd i hiK) hnd0 (by rw [hMktOr i hiK]; exact Nat.le_refl _) (by rw [hOr0]; exact Nat.le_refl _)) hD hInM
    · exact not_inSpan_of_spansDisjoint (slot_dataPtr_disjoint (progId := df.percProgId) hB hSlot (by omega) (by omega) (hMktNd i hiK) hnd1 (by rw [hMktOr i hiK]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _)) hT hInM
    · exact not_inSpan_of_spansDisjoint (slot_dataPtr_disjoint (progId := df.percProgId) hB hSlot (by omega) (by omega) (hMktNd i hiK) hnd3 (by rw [hMktOr i hiK]; exact Nat.le_refl _) (by rw [hOr3]; exact Nat.le_refl _)) hL hInM
    · by_cases hij : i = j
      · subst j
        have h176 : (176 : UInt64).toNat = 176 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hMV := hMktV i hiK
        have hNWF : ∀ {o : UInt64}, o.toNat + 8 ≤ MktOff.size.toNat → (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + o).toNat =
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))).toNat + o.toNat := fun {o} ho =>
          (hMV.off_noWrap (off := o) (w := 8) ho (by decide)).1
        unfold inSpan at hx
        have hGe176 : ∀ {off : UInt64}, off.toNat + 8 ≤ MktOff.size.toNat → 176 ≤ off.toNat →
            ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + off) 8 x := fun {off} ho hge h => by
          unfold inSpan at h; rw [hNWF ho] at h; omega
        rcases hMJ with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          exact hGe176 (by decide) (by decide) h
      · exact not_inSpan_of_spansDisjoint (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) hSlot (by omega) (hMktNd j hj2) (hMktNd i hiK)
          (by rw [hMktOr j hj2]; exact Nat.le_refl _) (by rw [hMktOr i hiK]; exact Nat.le_refl _)) hInM (by
            rcases hMJ with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> exact (hMktV j hj2).inSpan_sub (by decide) h)
  have hMktLt176Pres : ∀ o : UInt64, o.toNat + 8 ≤ 176 →
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + o) =
      sOrig.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + o) := fun o ho => by
    have h176V : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 176 :=
      ⟨(hMktV i hiK).1, by have := (hMktV i hiK).2; have : MktOff.size.toNat = 464 := rfl; have : (176 : UInt64).toNat = 176 := rfl; omega⟩
    exact readU64_eq_of_memEqRange ((hMktV i hiK).off_noWrap (off := o) (w := 8) (by have : MktOff.size.toNat = 464 := rfl; omega) (by decide)).2.1
      fun x hx => hMktLt176Mem x (h176V.inSpan_sub (off := o) (w := 8) (by have : (176 : UInt64).toNat = 176 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) hx)
  have hM2Mag : acctMagic mAcct2 = MAGIC_MARKET := by
    unfold acctMagic
    have hSzEq := hMktOr i hiK
    have hR := readChainAcctFromSlot_readU32 sPost (metas[6 + i]'hSlot).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))
      (c.acctOrEmpty (metas[6 + i]'hSlot).key).executable 0 (by rw [hM2DL]; decide)
      (by have := hIj.2.1; rw [hMax10k] at this; have : MktOff.size.toNat = 464 := rfl; rw [hDPj]; omega)
    change byteArrayReadU32 mAcct2.data 0 = sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + 0) at hR
    have hNW := ((hMktV i hiK).off_noWrap (off := 0) (w := 4) (by decide) (by decide)).2.1
    have h176V : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))) 176 :=
      ⟨(hMktV i hiK).1, by have := (hMktV i hiK).2; have : MktOff.size.toNat = 464 := rfl; have : (176 : UInt64).toNat = 176 := rfl; omega⟩
    have hEq32 : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + 0) =
        sOrig.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + 0) :=
      readU32_eq_of_memEqRange hNW fun x hx =>
        hMktLt176Mem x (h176V.inSpan_sub (off := 0) (w := 4) (by decide) (by simpa [u64_add_0] using hx))
    rw [hR, hEq32]; exact hMktMagOrig
  have hPreMktRd : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      sOrig.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + o) = byteArrayReadU64 mAcct1.data o.toNat :=
    fun o ho => slot_rdU64 (progId := df.percProgId) hB hSlot (hMktNd i hiK) hm1 o (by rw [hLiveM1.2.1]; exact ho)
  have hPostMktRd : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      byteArrayReadU64 mAcct2.data o.toNat = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + o) := fun o ho => by
    have hSzEq := hMktOr i hiK
    have hR := readChainAcctFromSlot_readU64 sPost (metas[6 + i]'hSlot).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i))
      (c.acctOrEmpty (metas[6 + i]'hSlot).key).executable o.toNat (by rw [hM2DL]; exact ho)
      (by have := hIj.2.1; rw [hMax10k] at this; have : MktOff.size.toNat = 464 := rfl; rw [hDPj]; omega)
    simpa [UInt64.ofNat_toNat] using hR
  have hEqField : ∀ o : UInt64, o.toNat + 8 ≤ 176 → byteArrayReadU64 mAcct2.data o.toNat = byteArrayReadU64 mAcct1.data o.toNat := fun o ho =>
    (hPostMktRd o (by have : MktOff.size.toNat = 464 := rfl; omega)).trans ((hMktLt176Pres o ho).trans (hPreMktRd o (by have : MktOff.size.toNat = 464 := rfl; omega)))
  have hSf13MktRd : ∀ o : UInt64, o.toNat + 8 ≤ 176 →
      sf13.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + o) = byteArrayReadU64 mAcct1.data o.toNat := fun o ho => by
    have h464 : MktOff.size.toNat = 464 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hNW := ((hMktV i hiK).off_noWrap (off := o) (w := 8) (by omega) (by decide)).2.1
    have hEqS : sf13.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + o) =
        sOrig.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + i)) + o) :=
      readU64_eq_of_memEqRange hNW fun x hx =>
        hSf13SlotEq hSlot (by omega) (hMktNd i hiK) (by rw [hMktOr i hiK]; exact Nat.le_refl _) x ((hMktV i hiK).inSpan_sub (by omega) hx)
    exact hEqS.trans (hPreMktRd o (by omega))
  refine ⟨hModeB, hMaxQtyPos, ?_, ?_, ?_, ?_, ?_, mcAcct2, mAcct1, mAcct2, hC2Mc, ?_, hm1, hC2M, hLiveM1,
    ⟨hM2Own, hM2Sz, hM2Mag⟩, hEqField MktOff.markPrice (by decide), hEqField MktOff.imBps (by decide),
    hEqField MktOff.mmBps (by decide), hEqField MktOff.maxMoveBps (by decide), ?_, ?_⟩
  · rw [hEpPost]; exact hP.1
  · rw [hEpPost]; exact hP.2.1
  · rw [hFqPost]; exact hP.2.2.1
  · rw [hFqPost, ← hIxEq64 2 (by decide)]; exact hP.2.2.2.1
  · intro hLimNz
    have hLimNzSf : byteArrayReadU64 ix (2 + i * 18 + 10) ≠ 0 := fun h0 => absurd hLimNz (by rw [h0]; decide)
    rw [← hIxEq64 10 (by decide)] at hLimNzSf
    have hL := hP.2.2.2.2.1 hLimNzSf
    have hIxEq8_0 : sf13.readU8 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + UInt64.ofNat (2 + i * 18)) = byteArrayRead ix (2 + i * 18) :=
      hIxEq8 0 (by decide)
    rw [← hEpPost, hIxEq8_0, hIxEq8 1 (by decide), hIxEq64 10 (by decide)] at hL
    exact hL
  · intro hMcFit
    have hMcDL : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)).toNat = mcAcct2.data.size :=
      (readChainAcctFromSlot_size sPost (metas[5]'hMcSlot).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
        (c.acctOrEmpty (metas[5]'hMcSlot).key).executable).symm
    have hMcFitDL : 16 + (i + 1) * 16 ≤ (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)).toNat := by
      rwa [hMcDL]
    have hNW1 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)).toNat + (16 + i * 16) + 8 ≤ 2 ^ 64 := by
      rw [hDP5]; have := hI5.2.1; rw [hMax10k] at this; omega
    have hNW2 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)).toNat + (16 + i * 16 + 8) + 8 ≤ 2 ^ 64 := by
      rw [hDP5]; have := hI5.2.1; rw [hMax10k] at this; omega
    have hR1 := readChainAcctFromSlot_readU64 sPost (metas[5]'hMcSlot).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
      (c.acctOrEmpty (metas[5]'hMcSlot).key).executable (16 + i * 16) (by omega) hNW1
    have hR2 := readChainAcctFromSlot_readU64 sPost (metas[5]'hMcSlot).key (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
      (c.acctOrEmpty (metas[5]'hMcSlot).key).executable (16 + i * 16 + 8) (by omega) hNW2
    exact ⟨hR1, hR2⟩
  · intro hMmLe
    have hCapNat : (acctMktOpenSpreadCapBps mAcct1).toNat = (acctMktImBps mAcct1).toNat - (acctMktMmBps mAcct1).toNat := by
      unfold acctMktOpenSpreadCapBps openExecSpreadCapBps
      exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hMmLe)
    refine ⟨hCapNat, fun hGap => ?_⟩
    rw [hCapNat]
    exact T7T8.issue20_openSpreadCapBps_bounds _ _ _ hGap
  · intro hm0
    have hIxEq8_0 : sf13.readU8 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + UInt64.ofNat (2 + i * 18)) = byteArrayRead ix (2 + i * 18) :=
      hIxEq8 0 (by decide)
    have hSfCl := hP.2.2.2.2.2 (by
      rcases hm0 with h0 | hL0
      · exact Or.inl (by rw [hIxEq8_0]; exact h0)
      · exact Or.inr (by rw [hIxEq64 10 (by decide)]; exact hL0))
    have hCapEq : (svmMktOpenSpreadCapBps (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + i))) sf13).toNat =
        (acctMktOpenSpreadCapBps mAcct1).toNat := by
      unfold svmMktOpenSpreadCapBps acctMktOpenSpreadCapBps openExecSpreadCapBps
      rw [hSf13MktRd MktOff.imBps (by decide), hSf13MktRd MktOff.mmBps (by decide)]; rfl
    rw [hEpPost]; rw [hSf13MktRd MktOff.markPrice (by decide), hCapEq] at hSfCl
    exact hSfCl

/-- **Proof A, Rule 4 (`Op 23` `handleTradeWithMatcher` User Limit Price + Cut 9a `openCapBps`)**:
    For EVERY succeeding `Program.handleTradeWithMatcher` transaction under ANY Agave-compliant
    matcher CPI policy `CpiPolicyAgave df.percProgId hCpi` on `(c, metas, signers, ix)` directly:
    - pins `k := (byteArrayRead ix 1).toNat` (`1 ≤ k ≤ 8`), `6 + k ≤ metas.length`, `2 + k * 18 ≤ ix.size`,
    - for EVERY leg `i < k`, reading `(mode, takerIsLong, maxQty, limitPrice)` directly from `ix` bytes
      `2 + i * 18` and `(execPrice, fillQty)` directly from `matcherCtx` (`slot 5`) at offset `16 + i * 16`:
      * enforces `mode ∈ {0, 1, 4}`, `0 < maxQty`, `0 < execPrice ≤ MAX_PRICE`, `0 < fillQty ≤ maxQty`,
      * enforces **User Limit Price**: `0 < limitPrice → (takerBuys → execPrice ≤ limitPrice) ∧ (¬ takerBuys → limitPrice ≤ execPrice)`
        where `takerBuys := (mode ≠ 1 ∧ takerIsLong ≠ 0) ∨ (mode = 1 ∧ takerIsLong = 0)`,
      * pins committed `mcAcct2` at `metas[5].key` and live market `mAcct1`/`mAcct2` at `metas[6+i].key`
        (`markPrice, imBps, mmBps, maxMoveBps` preserved, Cut 9a `openCapBps = imBps - mmBps` &
        `issue20_openSpreadCapBps_bounds`), and enforces `|execPrice - markPrice| ≤ ⌊markPrice * openCapBps / 10_000⌋`
        whenever `mode = 0 ∨ limitPrice = 0`. -/
theorem proofA_op23_chain_limit_price_exact
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState)
    (hPol : CpiPolicyAgave df.percProgId hCpi)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    let k := (byteArrayRead ix 1).toNat
    1 ≤ k ∧ k ≤ MAX_LEGS.toNat ∧ 6 + k ≤ metas.length ∧ 2 + k * 18 ≤ ix.size ∧
    ∀ (i : Nat) (_hiK : i < k) (hSlot : 6 + i < metas.length) (hMcSlot : 5 < metas.length),
      let mode := byteArrayRead ix (2 + i * 18)
      let takerIsLong := byteArrayRead ix (2 + i * 18 + 1)
      let maxQty := byteArrayReadU64 ix (2 + i * 18 + 2)
      let limitPrice := byteArrayReadU64 ix (2 + i * 18 + 10)
      let takerBuys := (mode ≠ 1 ∧ takerIsLong ≠ 0) ∨ (mode = 1 ∧ takerIsLong = 0)
      let mcData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
      let execPrice := sPost.readU64 (mcData + UInt64.ofNat (16 + i * 16))
      let fillQty := sPost.readU64 (mcData + UInt64.ofNat (16 + i * 16 + 8))
      (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ 0 < maxQty.toNat ∧
      0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
      0 < fillQty.toNat ∧ fillQty.toNat ≤ maxQty.toNat ∧
      (0 < limitPrice.toNat →
        (takerBuys → execPrice.toNat ≤ limitPrice.toNat) ∧
        (¬ takerBuys → limitPrice.toNat ≤ execPrice.toNat)) ∧
      ∃ (mcAcct2 mAcct1 mAcct2 : ChainAcct),
        (commitTx c metas signers sPost).accts (metas[5]'hMcSlot).key = some mcAcct2 ∧
        (16 + (i + 1) * 16 ≤ mcAcct2.data.size →
          byteArrayReadU64 mcAcct2.data (16 + i * 16) = execPrice ∧
          byteArrayReadU64 mcAcct2.data (16 + i * 16 + 8) = fillQty) ∧
        c.accts (metas[6 + i]'hSlot).key = some mAcct1 ∧
        (commitTx c metas signers sPost).accts (metas[6 + i]'hSlot).key = some mAcct2 ∧
        isLiveMktAcct df.percProgId mAcct1 ∧ isLiveMktAcct df.percProgId mAcct2 ∧
        acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
        acctMktImBps mAcct2 = acctMktImBps mAcct1 ∧
        acctMktMmBps mAcct2 = acctMktMmBps mAcct1 ∧
        acctMktMaxMoveBps mAcct2 = acctMktMaxMoveBps mAcct1 ∧
        ((acctMktMmBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
          (acctMktOpenSpreadCapBps mAcct1).toNat =
            (acctMktImBps mAcct1).toNat - (acctMktMmBps mAcct1).toNat ∧
          ((acctMktMmBps mAcct1).toNat + (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
            (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktOpenSpreadCapBps mAcct1).toNat ∧
            (acctMktMmBps mAcct1).toNat + (acctMktOpenSpreadCapBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat)) ∧
        ((mode = 0 ∨ limitPrice = 0) →
          natAbsDiff execPrice.toNat (acctMktMarkPrice mAcct1).toNat ≤
            mulDivNat (acctMktMarkPrice mAcct1).toNat
              (acctMktOpenSpreadCapBps mAcct1).toNat BPS_DEN.toNat) := by
  let s := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  let sOrig := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  have hMemEqOrig : s.mem = sOrig.mem := serializeTxWithCpi_mem c metas signers ix df.percProgId hCpi
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hAccLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hMax10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hLenMetas : specs.length = metas.length := txAccSpecs_length c metas signers
  obtain ⟨k, hkEq, hkPos, hkLe, hLen6k, hIx2k, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5,
    hWrt5Mem, hLen0, hLen1, hLen3, hOwn5, hMpNeProg, hMcLenNat,
    curSlot, st12, hSt12Sp, hSt12Cpi, hSt12Acc, hSt12Req0,
    hC12_0, hC12_8, hC12_16, hC12_24, hC12_32, hC12_40, hC12_48, hRest⟩ :=
    op23_parse_prefix_spec hB hCall
  have hKByte : k.toNat = (byteArrayRead ix 1).toNat := by
    have h1 : s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) = byteArrayRead ix 1 := by
      unfold SvmState.readU8
      rw [congrFun hMemEqOrig _]
      exact serializeTx_ix_readU8 c metas signers ix df.percProgId hB 1 (by omega)
    rw [hkEq, h1, UInt8.toNat_toUInt64]
  have hProgIdEq : readPubkey sOrig (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = df.percProgId :=
    serializeTx_progId_eq c metas signers ix df.percProgId hB
  have hno := hB.2.2
  have hSz64 : UInt64.size = 2 ^ 64 := rfl
  have hTot : accOffsetNat specs specs.length ≤ totalAccsBytes specs := accOffsetNat_le_total (Nat.le_refl _)
  have hAfterNat : (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs specs.length := by
    unfold afterAccsPtr; exact hv.accPtr_toNat (Nat.le_refl _)
  dsimp only [specs] at hTot hAfterNat
  have hIxPtrNat : (afterAccsPtr ACC_MEM_LO specs + 8).toNat = ACC_MEM_LO.toNat + 16 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := by
    have h8n : (8 : UInt64).toNat = 8 := rfl
    dsimp only [specs]; rw [u64_add_toNat_noWrap (by rw [hAfterNat, h8n]; omega), hAfterNat, h8n]; omega
  have hProgPtrNat : (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat =
      ACC_MEM_LO.toNat + 16 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length + ix.size := by
    have hIxU : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' (by omega)
    dsimp only [specs] at hIxPtrNat ⊢
    rw [u64_add_toNat_noWrap (by rw [hIxPtrNat, hIxU]; omega), hIxPtrNat, hIxU]
  have hIxOk : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO specs + 8).toNat ∧
      (afterAccsPtr ACC_MEM_LO specs + 8).toNat + 2 + k.toNat * 18 < 2 ^ 64 := by
    dsimp only [specs] at hIxPtrNat ⊢; rw [hIxPtrNat]; exact ⟨by omega, by omega⟩
  have hProgOk : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat ∧
      (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat + 32 ≤ 2 ^ 64 := by
    dsimp only [specs] at hProgPtrNat ⊢; rw [hProgPtrNat]; exact ⟨by omega, by omega⟩
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd1
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd3
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd4
  have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd5
  have hOr0 : (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = DexOff.size.toNat := by
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 80 :=
      ptr_add_nat ABI.accDataLenOffset 80 (by have := hI0.2.1; rw [hMax10k] at this; omega) rfl
    have hEq := readU64_eq_of_mem_agree (s1 := s) (s2 := sOrig)
      (p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset)
      (by rw [h80]; have := hI0.2.1; rw [hMax10k] at this; omega)
      (fun x _ => congrFun hMemEqOrig x)
    have h := congrArg UInt64.toNat (hI0.2.2.2.2.2.2.1.symm.trans (hEq.symm.trans hLen0))
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hI0.2.1; omega)] at h
  have hOr1 : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = PflOff.size.toNat := by
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 80 :=
      ptr_add_nat ABI.accDataLenOffset 80 (by have := hI1.2.1; rw [hMax10k] at this; omega) rfl
    have hEq := readU64_eq_of_mem_agree (s1 := s) (s2 := sOrig)
      (p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accDataLenOffset)
      (by rw [h80]; have := hI1.2.1; rw [hMax10k] at this; omega)
      (fun x _ => congrFun hMemEqOrig x)
    have h := congrArg UInt64.toNat (hI1.2.2.2.2.2.2.1.symm.trans (hEq.symm.trans hLen1))
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hI1.2.1; omega)] at h
  have hOr3 : (c.acctOrEmpty (metas[3]'(by omega)).key).data.size = PflOff.size.toNat := by
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat + 80 :=
      ptr_add_nat ABI.accDataLenOffset 80 (by have := hI3.2.1; rw [hMax10k] at this; omega) rfl
    have hEq := readU64_eq_of_mem_agree (s1 := s) (s2 := sOrig)
      (p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset)
      (by rw [h80]; have := hI3.2.1; rw [hMax10k] at this; omega)
      (fun x _ => congrFun hMemEqOrig x)
    have h := congrArg UInt64.toNat (hI3.2.2.2.2.2.2.1.symm.trans (hEq.symm.trans hLen3))
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hI3.2.1; omega)] at h
  have hMcSzGe : 16 + k.toNat * 16 ≤ (c.acctOrEmpty (metas[5]'(by omega)).key).data.size := by
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 80 :=
      ptr_add_nat ABI.accDataLenOffset 80 (by have := hI5.2.1; rw [hMax10k] at this; omega) rfl
    have hEq := readU64_eq_of_mem_agree (s1 := s) (s2 := sOrig)
      (p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)
      (by rw [h80]; have := hI5.2.1; rw [hMax10k] at this; omega)
      (fun x _ => congrFun hMemEqOrig x)
    have h := congrArg UInt64.toNat (hI5.2.2.2.2.2.2.1.symm.trans hEq.symm)
    rw [UInt64.toNat_ofNat_of_lt' (by have := hI5.2.1; omega)] at h
    rw [h]; exact hMcLenNat
  let mktArr : Ptr := STACK_MEM_HI - 104
  let reqBuf : Ptr := STACK_MEM_HI - 520
  let ctxBuf : Ptr := STACK_MEM_HI - 576
  have hMktArrNat : mktArr.toNat = 0x300000000 - 104 := by decide
  have hReqBufNat : reqBuf.toNat = 0x300000000 - 520 := by decide
  have hCtxBufNat : ctxBuf.toNat = 0x300000000 - 576 := by decide
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨afterMkts, sPrep, hPrep, hRest⟩
  have hSt12Orig : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → st12.mem x = sOrig.mem x := fun x hx =>
    (hSt12Acc x hx).trans (congrFun hMemEqOrig x)
  dsimp only [specs] at hIxOk hProgOk
  have hPrepS := op23_prepLoop_rule4_spec (progId := df.percProgId) hB (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) mktArr reqBuf ctxBuf k curSlot
    hkLe hLen6k (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega))
    0 (Nat.zero_le _) afterMkts st12 sPrep hSt12Orig hC12_0 hC12_8 hC12_16 hC12_24 hC12_32 hC12_40 hC12_48
    hIxOk hProgOk ⟨hI0.1, by have := hI0.2.1; omega⟩ (fun _ h => by have : (0 : UInt64).toNat = 0 := rfl; omega) hPrep
  rcases hPrepS with ⟨rfl, hPrepSp, hPrepCpi, hPrepAcc, hPrepReq, hPrepCtx, hPrepMkts⟩
  have hPrepSpEq : sPrep.stackSp = ctxBuf := hPrepSp.trans hSt12Sp
  have hPrepCpiEq : sPrep.cpiHandler = hCpi := hPrepCpi.trans hSt12Cpi
  have hPrepAccOrig : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s.mem x := fun x hx =>
    (hPrepAcc x (by omega)).trans (hSt12Acc x hx)
  have hPrepReq0 : sPrep.mem reqBuf = 2 := by
    rw [hPrepReq reqBuf (Or.inl (by omega)) (Or.inl (by omega))]; exact hSt12Req0
  have hShiftMask : (((32 + k * 48) <<< 8) ||| 1) &&& 3 = 1 ∧ (((32 + k * 48) <<< 8) ||| 3) &&& 3 = 3 := by
    have hk8 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
      have h1 : k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 ∨ k.toNat = 8 := by omega
      rcases h1 with h | h | h | h | h | h | h | h <;> first
        | exact Or.inl (UInt64.toNat_inj.mp h) | exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
        | exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))) | exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h)))))))
    rcases hk8 with h | h | h | h | h | h | h | h <;> (rw [h]; decide)
  have hPrepRdPk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey sPrep p = readPubkey sOrig p :=
    fun p hp1 hp2 => readPubkey_eq_of_mem_agree hp2 fun x hx =>
      (hPrepAccOrig x (by unfold inSpanNat at hx; omega)).trans (by rw [hMemEqOrig])
  have hPrepDL5 : sPrep.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) =
      sOrig.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) := by
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 80 :=
      ptr_add_nat ABI.accDataLenOffset 80 (by have := hI5.2.1; rw [hMax10k] at this; omega) rfl
    exact readU64_eq_of_mem_agree (by rw [h80]; have := hI5.2.1; rw [hMax10k] at this; omega)
      fun x hx => (hPrepAccOrig x (by unfold inSpanNat at hx; rw [h80] at hx; omega)).trans (by rw [hMemEqOrig])
  have hNotSelfPrep : readPubkey sPrep (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) ≠ df.percProgId := by
    have hKp := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (by have := hI4.2.1; rw [hMax10k] at this; omega)
    have hEqS : readPubkey sOrig (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) =
        readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) :=
      readPubkey_eq_of_mem_agree (by rw [hKp]; omega) (fun x _ => (congrFun hMemEqOrig x).symm)
    rw [hPrepRdPk _ (by rw [hKp]; have := hI4.1; omega) (by rw [hKp]; omega), hEqS]; exact hMpNeProg
  have hCpiOut : ∃ sCpi,
      sCpi.stackSp = ctxBuf - 256 ∧
      (∀ a : UInt64, ctxBuf.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → sCpi.mem a = sPrep.mem a) ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ ((accPtr ACC_MEM_LO specs 5).toNat + 40 ≤ a.toNat ∧
           a.toNat < (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty (metas[5]'(by omega)).key).data.size + 10240) →
        sCpi.mem a = sOrig.mem a) ∧
      (do
        Program.validateMatcherHeader (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5))
          (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 8) + 1)
        let trailCnt := if UInt64.ofNat metas.length > 6 + k then UInt64.ofNat metas.length - (6 + k) else 0
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size)
        storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 k
        storeU64 freshCtx 24 (accPtr ACC_MEM_LO specs (6 + k.toNat)); storeU64 freshCtx 32 trailCnt
        let argsBuf ← stackAlloc 40; storeU64 argsBuf 32 freshCtx
        storeU64 ctxBuf 0 (afterAccsPtr ACC_MEM_LO specs + 8); storeU64 ctxBuf 8 mktArr
        storeU64 ctxBuf 16 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5))
        storeU64 ctxBuf 24 k; storeU64 ctxBuf 32 argsBuf
        Program.settleMatcherOffersLoop (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3))
          ctxBuf 0) sCpi = .ok () sPost := by
    have hMcLenOf : (sOrig.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty (metas[5]'(by omega)).key).data.size := by
      have h := congrArg UInt64.toNat hI5.2.2.2.2.2.2.1
      change (sOrig.readU64 _).toNat = _ at h
      rwa [UInt64.toNat_ofNat_of_lt' (by have := hI5.2.1; omega)] at h
    by_cases hN7k : UInt64.ofNat metas.length ≥ 7 + k
    · simp only [hN7k, ↓reduceIte] at hRest
      have hLen7k : 6 + k.toNat < metas.length := by
        have h7k : (7 + k).toNat = 7 + k.toNat := u64_add_toNat_noWrap (by have : (7 : UInt64).toNat = 7 := rfl; omega)
        have hMetasU : (UInt64.ofNat metas.length).toNat = metas.length := by
          rw [← hLenMetas, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
        have hLe := UInt64.le_iff_toNat_le.mp hN7k; rw [h7k, hMetasU] at hLe; omega
      have ⟨hNdExB, hRest⟩ := bind_require_ok (bind_rawLoadU8_ok hRest)
      have hNdEx : (specs[6 + k.toNat]'(by rw [hLenMetas]; exact hLen7k)).isDup = false := by
        have hLoEx : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs (6 + k.toNat)).toNat := by
          rw [hv.accPtr_toNat (by rw [hLenMetas]; exact Nat.le_of_lt hLen7k)]; have := hv.aboveAccLo; omega
        exact nonDup_of_marker_on_validInput hv (by rw [hLenMetas]; exact hLen7k)
          (by rw [← hPrepAccOrig _ hLoEx]; exact beq_iff_eq.mp hNdExB)
      have hIEx := serializeTx_slot_info c metas signers ix df.percProgId hB hLen7k hNdEx
      rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, sCpi, hCpiCall, hRest⟩
      have hKeyNe : ∀ idx (hi : idx < metas.length) (hne : idx ≠ 5)
          (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [hLenMetas]; exact hi)).isDup = false)
          (hI : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat ∧
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat + 88 + (c.acctOrEmpty (metas[idx]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64),
          readPubkey sPrep (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) ≠
          readPubkey sPrep (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) := fun idx hi hne hnd hI => by
        have hK1 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hI.2; rw [hMax10k] at this; omega)
        have hK5 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hI5.2.1; rw [hMax10k] at this; omega)
        rw [hPrepRdPk _ (by rw [hK1]; omega) (by rw [hK1]; omega),
            hPrepRdPk _ (by rw [hK5]; omega) (by rw [hK5]; omega)]
        have hIidx := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
        rw [show readPubkey sOrig (AccountView.keyPtr _) = (metas[idx]'hi).key from hIidx.2.2.2.1,
            show readPubkey sOrig (AccountView.keyPtr _) = (metas[5]'(by omega)).key from hI5.2.2.2.1]
        exact txAccSpecs_nonDup_key_ne c metas signers hi (by omega) hne hnd hnd5
      dsimp only [specs] at hIEx hMcLenOf
      have hF := op23_cpi_frame hPol (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5)
        (accPtr ACC_MEM_LO specs (6 + k.toNat)) (accPtr ACC_MEM_LO specs 3) reqBuf (((32 + k * 48) <<< 8) ||| 3) sPrep sCpi
        hPrepCpiEq (by rw [hPrepSpEq, hCtxBufNat]; omega) (by rw [hPrepSpEq, hCtxBufNat]; omega) (Or.inr hShiftMask.2)
        hPrepReq0 (by rw [hPrepSpEq]; omega) hNotSelfPrep
        ⟨hI4.1, by dsimp only [specs]; have := hI4.2.1; rw [hMax10k] at this; omega⟩
        ⟨hI5.1, by dsimp only [specs] at hPrepDL5 ⊢; rw [hPrepDL5, hMcLenOf]; have := hI5.2.1; rw [hMax10k] at this; omega⟩
        (fun _ => ⟨hIEx.1, by dsimp only [specs]; have := hIEx.2.1; rw [hMax10k] at this; omega,
          hI3.1, by dsimp only [specs]; have := hI3.2.1; rw [hMax10k] at this; omega,
          hKeyNe (6 + k.toNat) hLen7k (by omega) hNdEx ⟨hIEx.1, hIEx.2.1⟩,
          hKeyNe 3 (by omega) (by decide) hnd3 ⟨hI3.1, hI3.2.1⟩⟩) hCpiCall
      dsimp only [specs] at hF hPrepDL5
      rw [hPrepSpEq, hPrepDL5, hMcLenOf] at hF
      exact ⟨sCpi, hF.1, hF.2.1, fun a ha1 ha2 => (hF.2.2 a ha1 ha2).trans ((hPrepAccOrig a ha1).trans (by rw [hMemEqOrig])), hRest⟩
    · simp only [hN7k, ↓reduceIte] at hRest
      rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, sCpi, hCpiCall, hRest⟩
      have hMask1 := hShiftMask.1
      dsimp only [specs] at hMcLenOf
      have hF := op23_cpi_frame hPol (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) 0 0
        reqBuf (((32 + k * 48) <<< 8) ||| 1) sPrep sCpi
        hPrepCpiEq (by rw [hPrepSpEq, hCtxBufNat]; omega) (by rw [hPrepSpEq, hCtxBufNat]; omega) (Or.inl hMask1)
        hPrepReq0 (by rw [hPrepSpEq]; omega) hNotSelfPrep
        ⟨hI4.1, by dsimp only [specs]; have := hI4.2.1; rw [hMax10k] at this; omega⟩
        ⟨hI5.1, by dsimp only [specs] at hPrepDL5 ⊢; rw [hPrepDL5, hMcLenOf]; have := hI5.2.1; rw [hMax10k] at this; omega⟩
        (fun h3 => absurd (hMask1.symm.trans h3) (by decide)) hCpiCall
      dsimp only [specs] at hF hPrepDL5
      rw [hPrepSpEq, hPrepDL5, hMcLenOf] at hF
      exact ⟨sCpi, hF.1, hF.2.1, fun a ha1 ha2 => (hF.2.2 a ha1 ha2).trans ((hPrepAccOrig a ha1).trans (by rw [hMemEqOrig])), hRest⟩
  rcases hCpiOut with ⟨sCpi, hCpiSp, hCpiStk, hCpiAcc, hRest⟩
  obtain ⟨sf13, hSf13Sp, hSf13Out, hSf13Ctx0, hSf13Ctx8, hSf13Ctx16, hSf13Ctx24, hSf13Ctx32, hRest⟩ :=
    op23_post_cpi_setup rfl hCpiSp hRest
  have hSf13MktArr : ∀ j, 0 ≤ j → j < k.toNat → sf13.readU64 (mktArr + UInt64.ofNat (j * 8)) = accPtr ACC_MEM_LO specs (6 + j) := fun j _ hj => by
    have hRd : sf13.readU64 (mktArr + UInt64.ofNat (j * 8)) = sPrep.readU64 (mktArr + UInt64.ofNat (j * 8)) :=
      readU64_eq_of_mem_agree (by rw [u64_add_ofNat_toNat_noWrap (by omega), hMktArrNat]; omega) fun x hx => by
        unfold inSpanNat at hx; rw [u64_add_ofNat_toNat_noWrap (by omega), hMktArrNat] at hx
        exact (hSf13Out x (by omega)).trans (hCpiStk x (by omega) (by omega))
    exact hRd.trans (hPrepMkts j (Nat.zero_le _) hj).2.2.2.2.2.1
  have hSlotDisjCpi5 : ∀ {idx : Nat} (hi : idx < metas.length) (hne5 : idx ≠ 5)
      (hnd : (specs[idx]'(by rw [hLenMetas]; exact hi)).isDup = false) {sz : UInt64},
      sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hi).key).data.size →
      ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) sz x →
        ¬ ((accPtr ACC_MEM_LO specs 5).toNat + 40 ≤ x.toNat ∧
           x.toNat < (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty (metas[5]'(by omega)).key).data.size + 10240) := by
    intro idx hi hne5 hnd sz hsz x hx
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hi (by omega) hne5 hnd hnd5
    have hIi := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
    have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hIi.2.1; rw [hMax10k] at this; omega)
    dsimp only [specs] at hx ⊢
    unfold inSpan at hx; rw [hDP] at hx; rcases hD with h | h <;> omega
  have hIxDisjCpi5 : ∀ x : UInt64, inSpan (afterAccsPtr ACC_MEM_LO specs + 8) (UInt64.ofNat (2 + k.toNat * 18)) x →
      ¬ ((accPtr ACC_MEM_LO specs 5).toNat + 40 ≤ x.toNat ∧
         x.toNat < (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty (metas[5]'(by omega)).key).data.size + 10240) := by
    intro x hx
    have hE5 := serializeTx_nonDup_end_le_afterAccsPtr c metas signers ix df.percProgId hB (by omega) hnd5
    have hTotEq : totalAccsBytes (txAccSpecs c metas signers) = accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := rfl
    have hAft5 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := by
      unfold afterAccsPtr; exact (serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB).accPtr_toNat (Nat.le_refl _)
    dsimp only [specs] at hE5 hIxPtrNat hx ⊢
    unfold inSpan at hx; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hIxPtrNat] at hx
    omega
  have hSf13IxEq : ∀ x : UInt64, inSpan (afterAccsPtr ACC_MEM_LO specs + 8) (UInt64.ofNat (2 + k.toNat * 18)) x →
      sf13.mem x = sOrig.mem x := fun x hx =>
    (hSf13Out x (by dsimp only [specs] at hx; unfold inSpan at hx; rw [hIxPtrNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hx; omega)).trans
      (hCpiAcc x (by dsimp only [specs] at hx; unfold inSpan at hx; rw [hIxPtrNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hx; omega) (hIxDisjCpi5 x hx))
  have hSf13SlotEq : ∀ {idx : Nat} (hi : idx < metas.length) (hne5 : idx ≠ 5)
      (hnd : (specs[idx]'(by rw [hLenMetas]; exact hi)).isDup = false) {sz : UInt64},
      sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hi).key).data.size →
      ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) sz x → sf13.mem x = sOrig.mem x := by
    intro idx hi hne5 hnd sz hsz x hx
    exact (hSf13Out x (by
        have hIi := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
        have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hIi.2.1; rw [hMax10k] at this; omega)
        dsimp only [specs] at hx; unfold inSpan at hx; rw [hDP] at hx; omega)).trans
        (hCpiAcc x (by
          have hIi := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
          have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hIi.2.1; rw [hMax10k] at this; omega)
          dsimp only [specs] at hx; unfold inSpan at hx; rw [hDP] at hx; omega) (hSlotDisjCpi5 hi hne5 hnd hsz x hx))
  have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; rw [hMax10k] at this; omega)
  have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; rw [hMax10k] at this; omega)
  have hDP3 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (by have := hI3.2.1; rw [hMax10k] at this; omega)
  have hDP5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hI5.2.1; rw [hMax10k] at this; omega)
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) :=
    ⟨by dsimp only [specs]; rw [hDP0]; have := hI0.1; omega, by dsimp only [specs]; rw [hDP0]; have h := hI0.2.1; rw [hOr0] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hfTV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) :=
    ⟨by dsimp only [specs]; rw [hDP1]; have := hI1.1; omega, by dsimp only [specs]; rw [hDP1]; have h := hI1.2.1; rw [hOr1] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hfLV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)) :=
    ⟨by dsimp only [specs]; rw [hDP3]; have := hI3.1; omega, by dsimp only [specs]; rw [hDP3]; have h := hI3.2.1; rw [hOr3] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hMktNd : ∀ j (hj : j < k.toNat), (specs[6 + j]'(by rw [hLenMetas]; omega)).isDup = false :=
    fun j hj => (hPrepMkts j (Nat.zero_le _) hj).1
  have hMktOr : ∀ j (hj : j < k.toNat), (c.acctOrEmpty (metas[6 + j]'(by omega)).key).data.size = MktOff.size.toNat := fun j hj => by
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) (hMktNd j hj)
    have h := congrArg UInt64.toNat (hIj.2.2.2.2.2.2.1.symm.trans (show sOrig.readU64 _ = _ from (hPrepMkts j (Nat.zero_le _) hj).2.2.2.1))
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hIj.2.1; omega)] at h
  have hMktV : ∀ j (hj : j < k.toNat), MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j))) := fun j hj => by
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) (hMktNd j hj)
    have hDPj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j)) (by have := hIj.2.1; rw [hMax10k] at this; omega)
    exact ⟨by dsimp only [specs]; rw [hDPj]; have := hIj.1; omega, by dsimp only [specs]; rw [hDPj]; have h := hIj.2.1; rw [hMktOr j hj] at h; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h⟩
  have hIxDisjSlot : ∀ {idx : Nat} (hi : idx < metas.length)
      (hnd : (specs[idx]'(by rw [hLenMetas]; exact hi)).isDup = false) {sz : UInt64},
      sz.toNat ≤ (c.acctOrEmpty (metas[idx]'hi).key).data.size →
      spansDisjoint (afterAccsPtr ACC_MEM_LO specs + 8) (UInt64.ofNat (2 + k.toNat * 18))
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) sz := by
    intro idx hi hnd sz hsz
    have hE := serializeTx_nonDup_end_le_afterAccsPtr c metas signers ix df.percProgId hB hi hnd
    have hIi := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
    have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hIi.2.1; rw [hMax10k] at this; omega)
    have hAftIdx : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length := by
      unfold afterAccsPtr; exact (serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB).accPtr_toNat (Nat.le_refl _)
    dsimp only [specs] at hE hDP hIxPtrNat ⊢
    unfold spansDisjoint; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hDP, hIxPtrNat]; omega
  have hSf13Modes : ∀ j, 0 ≤ j → j < k.toNat →
      let m := sf13.readU8 ((afterAccsPtr ACC_MEM_LO specs + 8) + UInt64.ofNat (2 + j * 18))
      m = 0 ∨ m = 1 ∨ m = 4 := fun j _ hj => by
    have hIn : inSpan (afterAccsPtr ACC_MEM_LO specs + 8) (UInt64.ofNat (2 + k.toNat * 18))
        ((afterAccsPtr ACC_MEM_LO specs + 8) + UInt64.ofNat (2 + j * 18)) := by
      have hMul : (j + 1) * 18 ≤ k.toNat * 18 := Nat.mul_le_mul_right 18 hj
      rw [Nat.add_mul, Nat.one_mul] at hMul
      unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    dsimp only; unfold SvmState.readU8; rw [hSf13IxEq _ hIn]
    exact (hPrepMkts j (Nat.zero_le _) hj).2.2.2.2.2.2.1
  have hSf13SpNat : (STACK_MEM_HI - 912).toNat = 0x300000000 - 912 := by decide
  have hLoop := op23_settleLoop_rule4_spec
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3))
    (afterAccsPtr ACC_MEM_LO specs + 8) mktArr
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)) (STACK_MEM_HI - 912) ctxBuf k
    (fun j => accPtr ACC_MEM_LO specs (6 + j)) hkLe hdV hfTV hfLV
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd0 hnd1 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd0 hnd3 (by rw [hOr0]; exact Nat.le_refl _) (by rw [hOr3]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd1 hnd3 (by rw [hOr1]; exact Nat.le_refl _) (by rw [hOr3]; exact Nat.le_refl _))
    hMktV
    (fun j hj => slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by omega) hnd0 (hMktNd j hj) (by rw [hOr0]; exact Nat.le_refl _) (by rw [hMktOr j hj]; exact Nat.le_refl _))
    (fun j hj => slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by omega) (hMktNd j hj) hnd1 (by rw [hMktOr j hj]; exact Nat.le_refl _) (by rw [hOr1]; exact Nat.le_refl _))
    (fun j hj => slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by omega) (hMktNd j hj) hnd3 (by rw [hMktOr j hj]; exact Nat.le_refl _) (by rw [hOr3]; exact Nat.le_refl _))
    (fun j1 j2 hj1 hj2 hne => slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by omega) (hMktNd j1 hj1) (hMktNd j2 hj2) (by rw [hMktOr j1 hj1]; exact Nat.le_refl _) (by rw [hMktOr j2 hj2]; exact Nat.le_refl _))
    (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
    hIxOk
    (hIxDisjSlot (by omega) hnd0 (by rw [hOr0]; exact Nat.le_refl _))
    (hIxDisjSlot (by omega) hnd1 (by rw [hOr1]; exact Nat.le_refl _))
    (hIxDisjSlot (by omega) hnd3 (by rw [hOr3]; exact Nat.le_refl _))
    (fun j hj => hIxDisjSlot (by omega) (hMktNd j hj) (by rw [hMktOr j hj]; exact Nat.le_refl _))
    ⟨by dsimp only [specs]; rw [hDP5]; have := hI5.1; omega, by dsimp only [specs]; rw [hDP5]; have := hI5.2.1; rw [hMax10k] at this; omega⟩
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd5 hnd0 (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hMcSzGe) (by rw [hOr0]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd5 hnd1 (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hMcSzGe) (by rw [hOr1]; exact Nat.le_refl _))
    (slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by decide) hnd5 hnd3 (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hMcSzGe) (by rw [hOr3]; exact Nat.le_refl _))
    (fun j hj => slot_dataPtr_disjoint (progId := df.percProgId) hB (by omega) (by omega) (by omega) hnd5 (hMktNd j hj) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hMcSzGe) (by rw [hMktOr j hj]; exact Nat.le_refl _))
    0 (Nat.zero_le _) sf13 sPost
    (by unfold StackRoom; rw [hSf13Sp]; omega)
    (by rw [hSf13Sp]; omega) (by rw [hSf13Sp]; omega) (by rw [hSf13Sp]; omega)
    hSf13Ctx0 hSf13Ctx8 hSf13Ctx16 hSf13Ctx24 hSf13Ctx32 hSf13MktArr hSf13Modes hRest
  rcases hLoop with ⟨hLoopMem, _, hLoopPost⟩
  rw [← hKByte]
  refine ⟨hkPos, hkLe, hLen6k, hIx2k, fun i hiK hSlot hMcSlot => ?_⟩
  exact op23_rule4_leg_post_step df c metas signers ix hB k hLen6k hIx2k i hiK hSlot hMcSlot
    hnd0 hnd1 hnd3 hnd5
    (by rw [← hMemEqOrig]; exact hWrt5Mem)
    hMktNd hMktOr hMktV hOr0 hOr1 hOr3 hMcSzGe hIxPtrNat hIxOk hProgIdEq sf13 sPost
    (fun x hx hNot5 => (hSf13Out x (Nat.le_trans (by decide : 12884901888 - 520 ≤ ACC_MEM_LO.toNat) hx)).trans (hCpiAcc x hx hNot5))
    hSf13IxEq hSf13SlotEq hLoopMem
    (hSf13Modes i (Nat.zero_le _) hiK)
    (hPrepMkts i (Nat.zero_le _) hiK).2.1
    (hPrepMkts i (Nat.zero_le _) hiK).2.2.1
    (hPrepMkts i (Nat.zero_le _) hiK).2.2.2.2.1
    (hLoopPost i (Nat.zero_le _) hiK)

/-- **Proof A, Rule 4 Unified (`proofA_op11_op23_user_limit_price_exact`)**:
    Unifies Issue `#20` / Cut 9a (`openCapBps = imBps - mmBps`, `maxMoveBps ≤ openCapBps`,
    `mmBps + openCapBps ≤ imBps`) with BOTH compiled chain-level handlers directly on
    `(c, commitTx c …)` and `ix` bytes:
    1. `Program.handleTrade` (`Op 11`): exact `execPrice` spread clamp on opening/increasing fills,
    2. `Program.handleTradeWithMatcher` (`Op 23`): exact per-leg `limitPrice` enforcement
       (`limitPrice > 0 → (takerBuys → execPrice ≤ limitPrice) ∧ (¬ takerBuys → limitPrice ≤ execPrice)`)
       and opening spread clamp across all `k ∈ [1..8]` fill legs under ANY `CpiPolicyAgave`. -/
theorem proofA_op11_op23_user_limit_price_exact :
    (∀ imBps mmBps maxMoveBps : Nat,
      mmBps + maxMoveBps ≤ imBps →
      let cap := imBps - mmBps
      maxMoveBps ≤ cap ∧ mmBps + cap ≤ imBps) ∧
    (∀ (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (sPost : SvmState),
      AgaveTxBounds c metas signers ix →
      Program.handleTrade ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost →
      6 ≤ metas.length ∧ 10 ≤ ix.size ∧
      let mode := byteArrayRead ix 1
      let qty := byteArrayReadU64 ix 2
      let execPrice := if 18 ≤ ix.size then byteArrayReadU64 ix 10 else 0
      0 < qty.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
      (mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4) ∧
      ∀ (_h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
        (h3 : 3 < metas.length) (h4 : 4 < metas.length) (h5 : 5 < metas.length),
        (metas[2]'h2).key ≠ (metas[4]'h4).key ∧
        (metas[3]'h3).key ∈ signers ∧ (metas[5]'h5).key ∈ signers ∧
        ∃ mAcct1 mAcct2 : ChainAcct,
          c.accts (metas[1]'h1).key = some mAcct1 ∧
          (commitTx c metas signers sPost).accts (metas[1]'h1).key = some mAcct2 ∧
          isLiveMktAcct df.percProgId mAcct1 ∧ isLiveMktAcct df.percProgId mAcct2 ∧
          acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
          acctMktImBps mAcct2 = acctMktImBps mAcct1 ∧
          acctMktMmBps mAcct2 = acctMktMmBps mAcct1 ∧
          acctMktMaxMoveBps mAcct2 = acctMktMaxMoveBps mAcct1 ∧
          ((acctMktMmBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
            (acctMktOpenSpreadCapBps mAcct1).toNat =
              (acctMktImBps mAcct1).toNat - (acctMktMmBps mAcct1).toNat ∧
            ((acctMktMmBps mAcct1).toNat + (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
              (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktOpenSpreadCapBps mAcct1).toNat ∧
              (acctMktMmBps mAcct1).toNat + (acctMktOpenSpreadCapBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat)) ∧
          ((mode = 0 ∨ mode = 2 ∨ mode = 3) → execPrice.toNat ≠ 0 →
            natAbsDiff execPrice.toNat (acctMktMarkPrice mAcct1).toNat ≤
              mulDivNat (acctMktMarkPrice mAcct1).toNat
                (acctMktOpenSpreadCapBps mAcct1).toNat BPS_DEN.toNat)) ∧
    (∀ (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (sPost : SvmState),
      CpiPolicyAgave df.percProgId hCpi →
      AgaveTxBounds c metas signers ix →
      Program.handleTradeWithMatcher ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost →
      let k := (byteArrayRead ix 1).toNat
      1 ≤ k ∧ k ≤ MAX_LEGS.toNat ∧ 6 + k ≤ metas.length ∧ 2 + k * 18 ≤ ix.size ∧
      ∀ (i : Nat) (_hiK : i < k) (hSlot : 6 + i < metas.length) (hMcSlot : 5 < metas.length),
        let mode := byteArrayRead ix (2 + i * 18)
        let takerIsLong := byteArrayRead ix (2 + i * 18 + 1)
        let maxQty := byteArrayReadU64 ix (2 + i * 18 + 2)
        let limitPrice := byteArrayReadU64 ix (2 + i * 18 + 10)
        let takerBuys := (mode ≠ 1 ∧ takerIsLong ≠ 0) ∨ (mode = 1 ∧ takerIsLong = 0)
        let mcData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
        let execPrice := sPost.readU64 (mcData + UInt64.ofNat (16 + i * 16))
        let fillQty := sPost.readU64 (mcData + UInt64.ofNat (16 + i * 16 + 8))
        (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ 0 < maxQty.toNat ∧
        0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
        0 < fillQty.toNat ∧ fillQty.toNat ≤ maxQty.toNat ∧
        (0 < limitPrice.toNat →
          (takerBuys → execPrice.toNat ≤ limitPrice.toNat) ∧
          (¬ takerBuys → limitPrice.toNat ≤ execPrice.toNat)) ∧
        ∃ (mcAcct2 mAcct1 mAcct2 : ChainAcct),
          (commitTx c metas signers sPost).accts (metas[5]'hMcSlot).key = some mcAcct2 ∧
          (16 + (i + 1) * 16 ≤ mcAcct2.data.size →
            byteArrayReadU64 mcAcct2.data (16 + i * 16) = execPrice ∧
            byteArrayReadU64 mcAcct2.data (16 + i * 16 + 8) = fillQty) ∧
          c.accts (metas[6 + i]'hSlot).key = some mAcct1 ∧
          (commitTx c metas signers sPost).accts (metas[6 + i]'hSlot).key = some mAcct2 ∧
          isLiveMktAcct df.percProgId mAcct1 ∧ isLiveMktAcct df.percProgId mAcct2 ∧
          acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
          acctMktImBps mAcct2 = acctMktImBps mAcct1 ∧
          acctMktMmBps mAcct2 = acctMktMmBps mAcct1 ∧
          acctMktMaxMoveBps mAcct2 = acctMktMaxMoveBps mAcct1 ∧
          ((acctMktMmBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
            (acctMktOpenSpreadCapBps mAcct1).toNat =
              (acctMktImBps mAcct1).toNat - (acctMktMmBps mAcct1).toNat ∧
            ((acctMktMmBps mAcct1).toNat + (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
              (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktOpenSpreadCapBps mAcct1).toNat ∧
              (acctMktMmBps mAcct1).toNat + (acctMktOpenSpreadCapBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat)) ∧
          ((mode = 0 ∨ limitPrice = 0) →
            natAbsDiff execPrice.toNat (acctMktMarkPrice mAcct1).toNat ≤
              mulDivNat (acctMktMarkPrice mAcct1).toNat
                (acctMktOpenSpreadCapBps mAcct1).toNat BPS_DEN.toNat)) :=
  ⟨fun imBps mmBps maxMoveBps hGap => T7T8.issue20_openSpreadCapBps_bounds imBps mmBps maxMoveBps hGap,
   fun df c metas signers ix sPost hB hCall =>
     proofA_op11_chain_trade_exec_price_exact df c metas signers ix sPost hB hCall,
   fun df c metas signers ix hCpi sPost hPol hB hCall =>
     proofA_op23_chain_limit_price_exact df c metas signers ix hCpi sPost hPol hB hCall⟩

/-! ## Section 4: Rule 1 — `Op 4` Oracle Direction + External Funding Cap (`T5OracleAuth`) -/



private theorem mkt_field_in_data4 {mData off x : UInt64} (hm : MktPtrValid mData)
    (h4 : 4 ≤ off.toNat) (ho : off.toNat + 8 ≤ MktOff.size.toNat) (hx : inSpan (mData + off) 8 x) :
    inSpanNat (mData + 4) (MktOff.size.toNat - 4) x := by
  have hO := (hm.off_noWrap (off := off) (w := 8) ho (by decide)).1
  have h4n : (4 : UInt64).toNat = 4 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl; have hSz : MktOff.size.toNat = 464 := rfl
  have hM4 : (mData + 4).toNat = mData.toNat + 4 := u64_add_toNat_noWrap (by have := hm.2; omega)
  unfold inSpan at hx; unfold inSpanNat; rw [hM4]; omega

private theorem writeMkt4_preserves {s : SvmState} {mData off v x : UInt64} (hm : MktPtrValid mData)
    (h4 : 4 ≤ off.toNat) (ho : off.toNat + 8 ≤ MktOff.size.toNat)
    (hN4 : ¬ inSpanNat (mData + 4) (MktOff.size.toNat - 4) x) : (s.writeU64 (mData + off) v).mem x = s.mem x :=
  mem_writeU64_outside_span _ _ _ _ (hm.off_noWrap (off := off) (w := 8) ho (by decide)).2.1 (fun h => hN4 (mkt_field_in_data4 hm h4 ho h))

private theorem handleUpdateOracle_preserves_outside_data4 {input : Ptr} {s s' : SvmState}
    {mkt oracleAuth : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hSp : StackRoom s 400) (hParse : parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s)
    (hm : MktPtrValid (AccountView.dataPtr mkt)) (hCall : Program.handleUpdateOracle input s = .ok () s') :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr mkt + 4) (MktOff.size.toNat - 4) x → s'.mem x = s.mem x := by
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hmHi : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat := by have := hm.1; omega
  have hApply4 : ∀ (sA sB : SvmState) (wl : Bool) (d : UInt64), StackRoom sA 16 →
      Program.applySidePay (AccountView.dataPtr mkt) wl d sA = .ok () sB →
      StackStep sA sB 16 ∧
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr mkt + 4) (MktOff.size.toNat - 4) x →
        sB.mem x = sA.mem x := fun sA sB wl d hSpA hA => by
    have hSpec := T5.applySidePay_ok_spec (AccountView.dataPtr mkt) wl d sA sB hmHi hm.2 hSpA hA
    exact ⟨hSpec.1, fun x hx hN4 => hSpec.2.1 x fun h => by
      rcases h with hS | hKL | hKS
      · omega
      · exact hN4 (mkt_field_in_data4 hm (by decide) (by decide) hKL)
      · exact hN4 (mkt_field_in_data4 hm (by decide) (by decide) hKS)⟩
  unfold Program.handleUpdateOracle at hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, s0, hP0, hCall⟩; rw [hParse] at hP0; cases hP0
  stepReq hCall; stepPure hCall (pureM_prog_requireSigner _); stepPure hCall (pureM_prog_requireWritable _); stepPure hCall (pureM_prog_checkOwnedMagic _ _ _ _)
  have hCall := bind_loadU8_ok hCall; stepReq hCall; stepPure hCall (pureM_prog_requireKeyEq _ _ _)
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨curSlot, sCk, hCk, hCall⟩
  have ⟨_, hAccCk, hStCk⟩ := getClockSlot_step curSlot s sCk (hSp.mono (by omega)) hCk
  have hSpCk : StackRoom sCk 360 := hStCk.room_after (need := 360) (hSp.mono (by omega))
  stepLoad64 hCall; stepReq hCall; stepLoad64 hCall; have hCall := bind_loadU8_ok hCall; stepLoad64 hCall; stepReq hCall
  stepLoad64 hCall; stepLoad64 hCall; stepLoad64 hCall; stepLoad64 hCall; stepLoad64 hCall
  let np := sCk.readU64 (ix.ptr + 1); let fs := sCk.readU8 (ix.ptr + 9); let fe := sCk.readU64 (ix.ptr + 10)
  let op := sCk.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)
  let dP := if np ≥ op then np - op else op - np
  let maxOi := if sCk.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) > sCk.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)
      then sCk.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) else sCk.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)
  have hEmpStep : ∃ sE : SvmState, StackRoom sE 160 ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sE.mem x = s.mem x) ∧
      (do
        if maxOi > 0 then do
          let curNot ← Math.mulDiv64Ceil maxOi np POS_SCALE
          SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
        if np > op then Program.applySidePay (AccountView.dataPtr mkt) true dP
        else if op > np then Program.applySidePay (AccountView.dataPtr mkt) false dP
        if fe > 0 then Program.applySidePay (AccountView.dataPtr mkt) (fs != 0) fe
        storeU64 (AccountView.dataPtr mkt) MktOff.markPrice np
        storeU64 (AccountView.dataPtr mkt) MktOff.lastOracleSlot curSlot) sE = .ok () s' := by
    by_cases hIsEmp : (sCk.readU64 (mkt.dataPtr + MktOff.oiLong) == 0 && sCk.readU64 (mkt.dataPtr + MktOff.oiShort) == 0 &&
        sCk.readU64 (mkt.dataPtr + MktOff.rawBasisLong) == 0 && sCk.readU64 (mkt.dataPtr + MktOff.rawBasisShort) == 0) = true
    · simp only [hIsEmp, ↓reduceIte] at hCall
      stepReq hCall; exact ⟨sCk, hSpCk.mono (by omega), fun x hx => hAccCk x (by omega), hCall⟩
    · simp only [hIsEmp, Bool.false_eq_true, ↓reduceIte] at hCall
      stepLoad64 hCall
      rw [bind_ok_iff] at hCall; rcases hCall with ⟨maxAll, sM1, hMul1, hCall⟩
      have ⟨_, _, _, _, hSt1, hFr1, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ (hSpCk.mono (by omega)) hMul1
      have hSp1 := hSt1.room_after (need := 320) (hSpCk.mono (by omega))
      stepReq hCall; stepLoad64 hCall
      by_cases hCfg0 : (sM1.readU64 (mkt.dataPtr + MktOff.fundingCfg) == 0) = true
      · simp only [hCfg0, ↓reduceIte] at hCall; stepReq hCall
        exact ⟨sM1, hSp1.mono (by omega), fun x hx => (hFr1 x (by omega)).trans (hAccCk x (by omega)), hCall⟩
      · simp only [hCfg0, Bool.false_eq_true, ↓reduceIte] at hCall
        rcases do_if_val_jp_ok hCall with ⟨maxFd, sM2, hFd, hCall⟩
        have ⟨hFr2, hSt2⟩ : (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sM2.mem x = sM1.mem x) ∧ StackStep sM1 sM2 32 := by
          rcases ite_sol_cases hFd with hZ | hM
          · rw [pure_ok_iff] at hZ; rw [hZ.2]; exact ⟨fun _ _ => rfl, StackStep.refl _ 32⟩
          · have ⟨_, _, _, _, hS, hF, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ (hSp1.mono (by omega)) hM
            have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
            exact ⟨fun x hx => hF x (by omega), ⟨by have := hS.1; omega, hS.2⟩⟩
        have hSp2 := hSt2.room_after (need := 160) (hSp1.mono (by omega))
        stepReq hCall
        exact ⟨sM2, hSp2, fun x hx => (hFr2 x hx).trans ((hFr1 x (by omega)).trans (hAccCk x (by omega))), hCall⟩
  rcases hEmpStep with ⟨sE, hSpE, hAccE, hTail⟩
  have ⟨s1, hAcc1, hSt1, hTail⟩ : ∃ s1 : SvmState, AccMemUnchanged sE s1 ∧ StackStep sE s1 32 ∧
      (do
        if np > op then Program.applySidePay (AccountView.dataPtr mkt) true dP
        else if op > np then Program.applySidePay (AccountView.dataPtr mkt) false dP
        if fe > 0 then Program.applySidePay (AccountView.dataPtr mkt) (fs != 0) fe
        storeU64 (AccountView.dataPtr mkt) MktOff.markPrice np
        storeU64 (AccountView.dataPtr mkt) MktOff.lastOracleSlot curSlot) s1 = .ok () s' := by
    by_cases hgt : maxOi > 0
    · simp only [hgt, ↓reduceIte] at hTail
      rw [bind_ok_iff] at hTail; rcases hTail with ⟨cn, sb, hC, hTail⟩
      stepReq hTail
      have ⟨_, _, _, _, _, hS, hF, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ _ _ _ _ _ (hSpE.mono (by omega)) hC
      exact ⟨sb, hF, ⟨by have := hS.1; omega, hS.2⟩, hTail⟩
    · simp only [hgt, ↓reduceIte] at hTail
      exact ⟨sE, AccMemUnchanged.refl _, StackStep.refl _ 32, hTail⟩
  have hSp1 := hSt1.room_after (need := 120) (hSpE.mono (by omega))
  have ⟨s2, hSt2, hOut2, hTail⟩ : ∃ s2 : SvmState, StackStep s1 s2 16 ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr mkt + 4) (MktOff.size.toNat - 4) x → s2.mem x = s1.mem x) ∧
      (do
        if fe > 0 then Program.applySidePay (AccountView.dataPtr mkt) (fs != 0) fe
        storeU64 (AccountView.dataPtr mkt) MktOff.markPrice np
        storeU64 (AccountView.dataPtr mkt) MktOff.lastOracleSlot curSlot) s2 = .ok () s' := by
    by_cases hup : np > op
    · simp only [hup, ↓reduceIte] at hTail; rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s2, hP, hTail⟩
      have hA := hApply4 s1 s2 true dP (hSp1.mono (by omega)) hP
      exact ⟨s2, hA.1, hA.2, hTail⟩
    · simp only [hup, ↓reduceIte] at hTail
      by_cases hdn : op > np
      · simp only [hdn, ↓reduceIte] at hTail; rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s2, hP, hTail⟩
        have hA := hApply4 s1 s2 false dP (hSp1.mono (by omega)) hP
        exact ⟨s2, hA.1, hA.2, hTail⟩
      · simp only [hdn, ↓reduceIte] at hTail
        exact ⟨s1, StackStep.refl _ 16, fun _ _ _ => rfl, hTail⟩
  have hSp2 := hSt2.room_after (need := 100) (hSp1.mono (by omega))
  have ⟨s3, hOut3, hTail⟩ : ∃ s3 : SvmState,
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr mkt + 4) (MktOff.size.toNat - 4) x → s3.mem x = s2.mem x) ∧
      (do
        storeU64 (AccountView.dataPtr mkt) MktOff.markPrice np
        storeU64 (AccountView.dataPtr mkt) MktOff.lastOracleSlot curSlot) s3 = .ok () s' := by
    by_cases hfe : fe > 0
    · simp only [hfe, ↓reduceIte] at hTail; rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s3, hF, hTail⟩
      have hA := hApply4 s2 s3 (fs != 0) fe (hSp2.mono (by omega)) hF
      exact ⟨s3, hA.2, hTail⟩
    · simp only [hfe, ↓reduceIte] at hTail
      exact ⟨s2, fun _ _ _ => rfl, hTail⟩
  stepStore64 hTail; rw [storeU64_ok_iff] at hTail; subst s'
  intro x hx hN4
  have hAccLo2 : STACK_MEM_HI.toNat ≤ x.toNat := by omega
  rw [writeMkt4_preserves hm (by decide) (by decide) hN4, writeMkt4_preserves hm (by decide) (by decide) hN4,
      hOut3 x hx hN4, hOut2 x hx hN4, hAcc1 x (fun _ => by omega), hAccE x hx]

/-- **Proof A, Rule 1 (`proofA_op4_oracle_direction_chain_exact`)**:
    Directly on compiled Phase 1 `Program.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost`
    with `cPost := commitTx c metas signers sPost` and `newPrice / fundSign / fundE6` pinned directly to `ix` bytes:
    1. Pins `m1 = c.accts metas[0].key`, `m2 = cPost.accts metas[0].key` (live Markets), and `(metas[1].key ∈ signers ∧ metas[1].key = acctMktOracleAuth m1)`,
    2. Empty-market snap (`oiL = 0 ∧ oiS = 0 ∧ rL = 0 ∧ rS = 0`): requires `fundSign = 0 ∧ fundE6 = 0`,
    3. Non-empty market:
       - `acctMktFundingCfg m1 = 0` → `fundSign = 0 ∧ fundE6 = 0 ∧ diff ≤ maxAllowed`,
       - `acctMktFundingCfg m1 ≠ 0` → `fundSign ≤ 1 ∧ diff + fundE6 ≤ maxAllowed ∧ fundE6 ≤ floor(oldPrice * maxFundBps * dtCap / (10000 * SLOTS_PER_8H))`,
       - Exact `kLong'` & `kShort'` equations, pure-price sign (`fundE6 = 0`), and pure-funding sign (`0 < fundE6 ∧ newPrice = oldPrice`) on `(m1, m2)`. -/
theorem proofA_op4_oracle_direction_chain_exact
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    let cPost := commitTx c metas signers sPost
    let newPrice := byteArrayReadU64 ix 1
    let fundSign := byteArrayRead ix 9
    let fundE6   := byteArrayReadU64 ix 10
    2 ≤ metas.length ∧ 18 ≤ ix.size ∧
    ∀ (h0 : 0 < metas.length) (h1 : 1 < metas.length),
      ∃ (m1 m2 : ChainAcct),
        c.accts (metas[0]'h0).key = some m1 ∧ cPost.accts (metas[0]'h0).key = some m2 ∧
      isLiveMktAcct df.percProgId m1 ∧ isLiveMktAcct df.percProgId m2 ∧
      (metas[1]'h1).key ∈ signers ∧ (metas[1]'h1).key = acctMktOracleAuth m1 ∧
      0 < newPrice.toNat ∧ newPrice.toNat ≤ MAX_PRICE.toNat ∧
      acctMktStatus m1 = STATUS_ACTIVE ∧ (acctMktLastOracleSlot m1).toNat < c.slot.toNat ∧
      acctMktMarkPrice m2 = newPrice ∧ acctMktLastOracleSlot m2 = c.slot ∧
      ((acctMktOiLong m1 = 0 ∧ acctMktOiShort m1 = 0 ∧
        acctMktRawBasisLong m1 = 0 ∧ acctMktRawBasisShort m1 = 0) →
        fundSign = 0 ∧ fundE6 = 0) ∧
      ((0 < (acctMktOiLong m1).toNat ∨ 0 < (acctMktOiShort m1).toNat ∨
        0 < (acctMktRawBasisLong m1).toNat ∨ 0 < (acctMktRawBasisShort m1).toNat) →
        let oldPrice := acctMktMarkPrice m1; let lastSlot := acctMktLastOracleSlot m1
        let rawMaxMove := acctMktMaxMoveBps m1
        let effMaxMove := if c.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
        let maxAllowed := mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat
        let diff := natAbsDiff newPrice.toNat oldPrice.toNat
        let oiL := (acctMktOiLong m1).toNat; let oiS := (acctMktOiShort m1).toNat
        let rL := (acctMktRawBasisLong m1).toNat; let rS := (acctMktRawBasisShort m1).toNat
        let adlL := (acctMktAdlLong m1).toNat; let adlS := (acctMktAdlShort m1).toNat
        let kL := (acctMktKLong m1).toNat; let kS := (acctMktKShort m1).toNat
        let kL' := (acctMktKLong m2).toNat; let kS' := (acctMktKShort m2).toNat
        let pGainL := if oldPrice.toNat < newPrice.toNat then T5.oracleWinDelta adlL diff else 0
        let pLossL := if newPrice.toNat < oldPrice.toNat then T5.oracleLoseDelta oiL rL diff else 0
        let pGainS := if newPrice.toNat < oldPrice.toNat then T5.oracleWinDelta adlS diff else 0
        let pLossS := if oldPrice.toNat < newPrice.toNat then T5.oracleLoseDelta oiS rS diff else 0
        let fGainL := if 0 < fundE6.toNat ∧ fundSign ≠ 0 then T5.oracleWinDelta adlL fundE6.toNat else 0
        let fLossL := if 0 < fundE6.toNat ∧ fundSign = 0 then T5.oracleLoseDelta oiL rL fundE6.toNat else 0
        let fGainS := if 0 < fundE6.toNat ∧ fundSign = 0 then T5.oracleWinDelta adlS fundE6.toNat else 0
        let fLossS := if 0 < fundE6.toNat ∧ fundSign ≠ 0 then T5.oracleLoseDelta oiS rS fundE6.toNat else 0
        diff + fundE6.toNat ≤ maxAllowed ∧
        kL' + pLossL + fLossL = kL + pGainL + fGainL ∧ kS' + pLossS + fLossS = kS + pGainS + fGainS ∧
        (fundE6 = 0 → oldPrice.toNat ≤ newPrice.toNat →
          kL ≤ kL' ∧ kL' = kL + T5.oracleWinDelta adlL (newPrice.toNat - oldPrice.toNat) ∧
          kS' ≤ kS ∧ kS' + T5.oracleLoseDelta oiS rS (newPrice.toNat - oldPrice.toNat) = kS) ∧
        (fundE6 = 0 → newPrice.toNat ≤ oldPrice.toNat →
          kL' ≤ kL ∧ kL' + T5.oracleLoseDelta oiL rL (oldPrice.toNat - newPrice.toNat) = kL ∧
          kS ≤ kS' ∧ kS' = kS + T5.oracleWinDelta adlS (oldPrice.toNat - newPrice.toNat)) ∧
        (0 < fundE6.toNat → newPrice = oldPrice →
          (fundSign = 0 → kL' ≤ kL ∧ kL' + T5.oracleLoseDelta oiL rL fundE6.toNat = kL ∧ kS ≤ kS' ∧ kS' = kS + T5.oracleWinDelta adlS fundE6.toNat) ∧
          (fundSign ≠ 0 → kS' ≤ kS ∧ kS' + T5.oracleLoseDelta oiS rS fundE6.toNat = kS ∧ kL ≤ kL' ∧ kL' = kL + T5.oracleWinDelta adlL fundE6.toNat)) ∧
        (acctMktFundingCfg m1 = 0 → fundSign = 0 ∧ fundE6 = 0 ∧ diff ≤ maxAllowed) ∧
        (acctMktFundingCfg m1 ≠ 0 →
          let maxFundBps := ((acctMktFundingCfg m1 >>> 32) &&& 0xFFFF).toNat
          let dtCap := min (c.slot.toNat - lastSlot.toNat) (SLOTS_PER_8H.toNat * 10)
          fundSign.toNat ≤ 1 ∧ fundE6.toNat ≤ maxAllowed - diff ∧
          fundE6.toNat ≤ (oldPrice.toNat * maxFundBps * dtCap) / (BPS_DEN.toNat * SLOTS_PER_8H.toNat))) := by
  intro cPost newPriceIx fundSignIx fundE6Ix
  let sPre := serializeTx c metas signers ix df.percProgId; let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId; have hSz64 : UInt64.size = 2 ^ 64 := rfl
  obtain ⟨mkt, oracleAuth, ixS, progId, newPrice, effFundSign, effFundE6, hP2, hSigByte, hAuthRaw, hMain⟩ :=
    T5.op4_updateOracle_exact_k_direction_and_funding (by change 104 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) hCall
  rcases hv.parseStrict2_ok hP2 with ⟨_, hLenSpecs, rfl, rfl, rfl, rfl, hnd0, hnd1⟩
  have hLen2 : 2 ≤ metas.length := by rw [txAccSpecs_length] at hLenSpecs; exact hLenSpecs
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have hPeel := hCall; unfold Program.handleUpdateOracle at hPeel
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, s0, hP0, hPeel⟩; rw [hP2] at hP0; cases hP0
  have ⟨hIx18B, hPeel⟩ := bind_require_ok hPeel
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hPeel with ⟨_, _, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk0, hPeel⟩
  have hPeel := bind_loadU8_ok hPeel
  have ⟨hStB, hPeel⟩ := bind_require_ok hPeel
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, _, hPeel⟩
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨curSlot, sCk, hCk, hPeel⟩
  have hSpPre : StackRoom sPre 400 := ⟨by change 400 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  have ⟨hSlotCk, hAccCk, _⟩ := getClockSlot_step curSlot sPre sCk (hSpPre.mono (by omega)) hCk
  have hPeel := bind_loadU64_ok hPeel; have ⟨hSlotGtB, hPeel⟩ := bind_require_ok hPeel
  have hPeel := bind_loadU64_ok hPeel; have hPeel := bind_loadU8_ok hPeel; have hPeel := bind_loadU64_ok hPeel
  have ⟨hPriceB, _⟩ := bind_require_ok hPeel
  have hIx18 : 18 ≤ ix.size := by
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIx18B); rw [UInt64.toNat_ofNat_of_lt' (by have := hB.2.2; omega)] at hGe; exact hGe
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hWr0).1
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  obtain ⟨m1, hM1, hmOwn, hmSz, hmMag, hmSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := ⟨hmSpan.1, hmSpan.2⟩
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = m1 := by unfold Chain.acctOrEmpty; rw [hM1]
  have hAuthEq : (metas[1]'h1).key = acctMktOracleAuth m1 := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h0 hnd0 MktOff.oracleAuth.toNat (by rw [hOr0, hmSz]; decide)
    rw [hOr0, UInt64.ofNat_toNat] at hR; unfold acctMktOracleAuth; rw [← hR, ← hAuthRaw]; exact hI1.2.2.2.1.symm
  have hC2M := commitTx_writable_at_slot c metas signers sPost hWrt0 h0 rfl hnd0
  let m2 := readChainAcctFromSlot sPost (metas[0]'h0).key (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty (metas[0]'h0).key).executable
  have hOut4 := handleUpdateOracle_preserves_outside_data4 hSpPre hP2 hmV hCall
  have hP88 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 :=
    ptr_add_nat ABI.accDataOffset 88 (by dsimp only [specs]; have := hI0.2.1; omega) rfl
  have hEq92 : ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO specs 0) 92 x → sPost.mem x = sPre.mem x := fun x hx => by
    have hDp4 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 4).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 92 := by
      rw [u64_add_toNat_noWrap (by rw [hP88]; have : (4 : UInt64).toNat = 4 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; dsimp only [specs]; have := hI0.2.1; omega), hP88]; rfl
    exact hOut4 x (by unfold inSpanNat at hx; dsimp only [specs] at hx; have := hI0.1; omega) (by unfold inSpanNat at hx ⊢; rw [hDp4]; omega)
  have hLiveM2 : isLiveMktAcct df.percProgId m2 := by
    have hHdr := readChainAcct_live_pres_of_hdr_agree hB h0 hnd0 hM1 hmSz fun x hLo hHi =>
      hEq92 x ⟨hLo, by rw [hP88] at hHi; omega⟩
    have hM464 : MktOff.size.toNat = 464 := rfl
    have hMag2 : acctMagic m2 = MAGIC_MARKET := by
      unfold acctMagic
      rw [readChainAcctFromSlot_readU32 _ _ _ _ 0 (by rw [hHdr.2.2.1]; decide) (by rw [hHdr.2.2.1]; exact hHdr.2.2.2)]
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
      have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h0 hnd0 (off := 0) (by rw [hOr0, hmSz]; decide)
      rw [hOr0] at hR; change _ = acctMagic m1 at hR
      have hZ : UInt64.ofNat 0 = 0 := rfl
      rw [hZ, u64_add_0] at hR
      dsimp only [sPre, specs] at hR hmV ⊢
      have hMagEq := readU32_eq_of_mem_agree (p := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (s1 := sPost) (s2 := serializeTx c metas signers ix df.percProgId)
        (by have := hmV.2; have : MktOff.size.toNat = 464 := rfl; omega) fun x hx =>
        hEq92 x (by unfold inSpanNat at hx ⊢; dsimp only [specs] at hP88 ⊢; rw [hP88] at hx; omega)
      rw [hMagEq, hR, hmMag]
    exact ⟨hmOwn.symm ▸ hHdr.1, hHdr.2.1, hMag2⟩
  have hIx18 : 18 ≤ ix.size := by
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIx18B)
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hB.2.2; omega)] at hGe
  have hIxB := ixPtr_bounds (progId := df.percProgId) hB
  have hIxHi : STACK_MEM_HI.toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat :=
    Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hIxB.1
  have hIxNW : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + 18 < 2 ^ 64 := by have := hIxB.2; omega
  have hRdPre : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + off) = byteArrayReadU64 m1.data off.toNat := fun off ho =>
    slot_rdU64 hB h0 hnd0 hM1 off (by rw [hmSz]; exact ho)
  have hRdPost : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + off) = byteArrayReadU64 m2.data off.toNat := fun off ho => by
    have hSzPost : (sPost.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset)).toNat = MktOff.size.toNat := by
      have hR := readChainAcct_live_pres_of_hdr_agree hB h0 hnd0 hM1 hmSz fun x hLo hHi => hEq92 x ⟨hLo, by rw [hP88] at hHi; omega⟩
      exact hR.2.2.1
    have hM464 : MktOff.size.toNat = 464 := rfl
    have hR := readChainAcctFromSlot_readU64 sPost (metas[0]'h0).key (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty (metas[0]'h0).key).executable
      off.toNat (by rw [hSzPost]; exact ho) (by have := (hmV.off_noWrap (off := off) (w := 8) ho (by decide)).2.1; rw [u64_add_toNat_noWrap (by have := hmV.2; omega)] at this; exact this)
    dsimp only [m2]; rw [UInt64.ofNat_toNat] at hR; exact hR.symm
  have hIx1Eq : (serializeTx c metas signers ix df.percProgId).readU64 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 1) = newPriceIx := by
    simpa [newPriceIx] using serializeTx_ix_readU64 c metas signers ix df.percProgId hB 1 (by omega)
  have hIx9Eq : (serializeTx c metas signers ix df.percProgId).readU8 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 9) = fundSignIx := by
    simpa [fundSignIx] using serializeTx_ix_readU8 c metas signers ix df.percProgId hB 9 (by omega)
  have hIx10Eq : (serializeTx c metas signers ix df.percProgId).readU64 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 10) = fundE6Ix := by
    simpa [fundE6Ix] using serializeTx_ix_readU64 c metas signers ix df.percProgId hB 10 (by omega)
  have hStPre : acctMktStatus m1 = STATUS_ACTIVE := by
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h0 hnd0 (off := MktOff.status.toNat) (by rw [hOr0, hmSz]; decide)
    rw [hOr0] at hR; unfold acctMktStatus; rw [← hR]; exact beq_iff_eq.mp hStB
  have hSlotPre : (acctMktLastOracleSlot m1).toNat < c.slot.toNat := by
    have hR := hRdPre MktOff.lastOracleSlot (by decide)
    have hCkR : sCk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.lastOracleSlot) =
        sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.lastOracleSlot) :=
      hmV.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccCk fun _ h => Or.inl h) fun _ _ h => h
    have hLt := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotGtB)
    rw [hSlotCk, hCkR, hR] at hLt; exact hLt
  have hNpBounds : 0 < newPriceIx.toNat ∧ newPriceIx.toNat ≤ MAX_PRICE.toNat := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPriceB
    have h1u : (1 : UInt64).toNat = 1 := rfl
    have hCk1 : sCk.readU64 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 1) = newPriceIx := by
      rw [← hIx1Eq]
      exact readU64_eq_of_mem_agree (by have := hIxB.2; rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx =>
        hAccCk x (by unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by have := hIxB.2; omega)] at hx; have := hIxB.1; omega)
    rw [hCk1] at hPriceB
    exact ⟨UInt64.lt_iff_toNat_lt.mp hPriceB.1, UInt64.le_iff_toNat_le.mp hPriceB.2⟩
  -- Empty-market fast snap
  have hEmptyRes : (acctMktOiLong m1 = 0 ∧ acctMktOiShort m1 = 0 ∧
      acctMktRawBasisLong m1 = 0 ∧ acctMktRawBasisShort m1 = 0) → fundSignIx = 0 ∧ fundE6Ix = 0 := by
    intro hEmp
    obtain ⟨mE, oE, ixE, pE, hPE, hEmptyFn⟩ := T5.op4_updateOracle_empty_zero_funding (by change 64 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) hCall
    rw [hP2] at hPE; cases hPE
    have hFn := hEmptyFn hmSpan.1 hmSpan.2 hIxHi hIxNW ⟨by rw [hRdPre MktOff.oiLong (by decide)]; exact congrArg UInt64.toNat hEmp.1,
      by rw [hRdPre MktOff.oiShort (by decide)]; exact congrArg UInt64.toNat hEmp.2.1,
      by rw [hRdPre MktOff.rawBasisLong (by decide)]; exact congrArg UInt64.toNat hEmp.2.2.1,
      by rw [hRdPre MktOff.rawBasisShort (by decide)]; exact congrArg UInt64.toNat hEmp.2.2.2⟩
    rw [hIx9Eq, hIx10Eq] at hFn; exact hFn
  -- Non-empty market facts from `op4_updateOracle_exact_k_direction_and_funding` + cfg0/nz lemmas
  have hMainNE := fun hNE => hMain hmSpan.1 hmSpan.2 hIxHi hIxNW hNE
  have ⟨hMp2', hSlot2⟩ : acctMktMarkPrice m2 = newPriceIx ∧ acctMktLastOracleSlot m2 = c.slot := by
    by_cases hNE : (0 < (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.oiLong)).toNat ∨
        0 < (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.oiShort)).toNat ∨
        0 < (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.rawBasisLong)).toNat ∨
        0 < (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.rawBasisShort)).toNat)
    · have ⟨hNpEq, hMpPost, hSlPost, _⟩ := hMainNE hNE
      dsimp only [specs] at hRdPost
      rw [hIx1Eq] at hNpEq; rw [← hNpEq, ← hMpPost]
      exact ⟨(hRdPost MktOff.markPrice (by decide)).symm,
        by unfold acctMktLastOracleSlot; rw [← hRdPost MktOff.lastOracleSlot (by decide), hSlPost]; rfl⟩
    · -- Even on empty market, `storeU64 mData MktOff.markPrice np; storeU64 mData MktOff.lastOracleSlot csE` sets both
      dsimp only [specs] at hNE
      have hCallE := hCall; unfold Program.handleUpdateOracle at hCallE
      rw [bind_ok_iff] at hCallE; rcases hCallE with ⟨_, _, hP0E, hCallE⟩; rw [hP2] at hP0E; cases hP0E
      stepReq hCallE; stepPure hCallE (pureM_prog_requireSigner _); stepPure hCallE (pureM_prog_requireWritable _); stepPure hCallE (pureM_prog_checkOwnedMagic _ _ _ _)
      have hCallE := bind_loadU8_ok hCallE; stepReq hCallE; stepPure hCallE (pureM_prog_requireKeyEq _ _ _)
      rw [bind_ok_iff] at hCallE; rcases hCallE with ⟨csE, sCkE, hCkE, hCallE⟩
      have ⟨hSlE, hAccE, hStE⟩ := getClockSlot_step csE sPre sCkE (hSpPre.mono (by omega)) hCkE
      have hSpCkE := hStE.room_after (need := 320) (hSpPre.mono (by omega))
      stepLoad64 hCallE; stepReq hCallE; stepLoad64 hCallE; have hCallE := bind_loadU8_ok hCallE; stepLoad64 hCallE; stepReq hCallE
      stepLoad64 hCallE; stepLoad64 hCallE; stepLoad64 hCallE; stepLoad64 hCallE; stepLoad64 hCallE
      have hZ0 : (0 : UInt64).toNat = 0 := rfl
      have hRdCk : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
          sCkE.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + o) =
          sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + o) := fun o ho =>
        hmV.memEqOutside_readU64 (R := fun _ => False) ho (memEqOutside_weaken hAccE fun _ h => Or.inl h) fun _ _ h => h
      have hEmpB : (sCkE.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.oiLong) == 0 &&
          sCkE.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.oiShort) == 0 &&
          sCkE.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.rawBasisLong) == 0 &&
          sCkE.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.rawBasisShort) == 0) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq]
        refine ⟨⟨⟨UInt64.toNat_inj.mp (by rw [hRdCk MktOff.oiLong (by decide), hZ0]; omega),
          UInt64.toNat_inj.mp (by rw [hRdCk MktOff.oiShort (by decide), hZ0]; omega)⟩,
          UInt64.toNat_inj.mp (by rw [hRdCk MktOff.rawBasisLong (by decide), hZ0]; omega)⟩,
          UInt64.toNat_inj.mp (by rw [hRdCk MktOff.rawBasisShort (by decide), hZ0]; omega)⟩
      rw [hEmpB] at hCallE; simp only [↓reduceIte] at hCallE; stepReq hCallE
      let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
      have hCkNp : sCkE.readU64 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 1) = newPriceIx := by
        rw [← hIx1Eq]
        have hPtr18 : ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 1).toNat + 8 ≤ 2 ^ 64 := by
          have h1u : (1 : UInt64).toNat = 1 := rfl
          rw [u64_add_toNat_noWrap (by have := hIxB.2; omega)]; have := hIxB.2; omega
        exact readU64_eq_of_mem_agree hPtr18 fun x hx => by
          unfold inSpanNat at hx
          have h1u : (1 : UInt64).toNat = 1 := rfl
          have hAdd1 : ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 1).toNat =
              (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + 1 :=
            u64_add_toNat_noWrap (by have := hIxB.2; omega)
          exact hAccE x (by rw [hAdd1] at hx; have := hIxB.1; omega)
      have hCkFs : sCkE.readU8 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 9) = fundSignIx := by
        rw [← hIx9Eq]
        have hAdd9 : ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 9).toNat =
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + 9 := by
          have h9u : (9 : UInt64).toNat = 9 := rfl
          exact u64_add_toNat_noWrap (by have := hIxB.2; omega)
        exact hAccE _ (fun hLt => by dsimp only at hLt; rw [hAdd9] at hLt; have := hIxB.1; omega)
      have hCkFe : sCkE.readU64 ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 10) = fundE6Ix := by
        rw [← hIx10Eq]
        have hPtr10 : ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 10).toNat + 8 ≤ 2 ^ 64 := by
          have h10u : (10 : UInt64).toNat = 10 := rfl
          rw [u64_add_toNat_noWrap (by have := hIxB.2; omega)]; have := hIxB.2; omega
        exact readU64_eq_of_mem_agree hPtr10 fun x hx => by
          unfold inSpanNat at hx
          have h10u : (10 : UInt64).toNat = 10 := rfl
          have hAdd10 : ((afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) + 10).toNat =
              (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + 10 :=
            u64_add_toNat_noWrap (by have := hIxB.2; omega)
          exact hAccE x (fun hLt => by rw [hAdd10] at hx; have := hIxB.1; omega)
      rw [hCkNp, hCkFs, hCkFe] at hCallE
      have hMpS1 : sPost.readU64 (mData + MktOff.markPrice) = newPriceIx ∧ sPost.readU64 (mData + MktOff.lastOracleSlot) = csE := by
        have hFinish3 : ∀ (s3E : SvmState),
            (do storeU64 mData MktOff.markPrice newPriceIx; storeU64 mData MktOff.lastOracleSlot csE) s3E = .ok () sPost →
            sPost.readU64 (mData + MktOff.markPrice) = newPriceIx ∧ sPost.readU64 (mData + MktOff.lastOracleSlot) = csE := fun s3E h3 => by
          stepStore64 h3; rw [storeU64_ok_iff] at h3; subst sPost
          have hNW_MP := (hmV.off_noWrap (off := MktOff.markPrice) (w := 8) (by decide) (by decide)).2.1
          have hDisjMS : ∀ x, inSpan (mData + MktOff.markPrice) 8 x → ¬ inSpan (mData + MktOff.lastOracleSlot) 8 x :=
            fun x hx => spanValid_field_disj hmV (by decide) (by decide) (by decide) hx
          exact ⟨by rw [readU64_eq_of_mem_agree hNW_MP (fun x hx => mem_writeU64_outside_span _ _ x _
                (hmV.off_noWrap (off := MktOff.lastOracleSlot) (w := 8) (by decide) (by decide)).2.1 (hDisjMS x hx)),
              SvmState.readU64_writeU64_same], SvmState.readU64_writeU64_same _ _ _⟩
        have hFinish2 : ∀ (s2E : SvmState),
            (do if fundE6Ix > 0 then Program.applySidePay mData (fundSignIx != 0) fundE6Ix
                storeU64 mData MktOff.markPrice newPriceIx
                storeU64 mData MktOff.lastOracleSlot csE) s2E = .ok () sPost →
            sPost.readU64 (mData + MktOff.markPrice) = newPriceIx ∧ sPost.readU64 (mData + MktOff.lastOracleSlot) = csE := fun s2E h2 => by
          by_cases hfe : fundE6Ix > 0
          · simp only [hfe, ↓reduceIte] at h2; rw [bind_ok_iff] at h2; rcases h2 with ⟨_, s3E, _, h3⟩
            exact hFinish3 s3E h3
          · simp only [hfe, ↓reduceIte] at h2; exact hFinish3 s2E h2
        have hFinish1 : ∀ (s1E : SvmState), StackRoom s1E 120 →
            (do if newPriceIx > sCkE.readU64 (mData + MktOff.markPrice) then
                  Program.applySidePay mData true (if newPriceIx ≥ sCkE.readU64 (mData + MktOff.markPrice) then newPriceIx - sCkE.readU64 (mData + MktOff.markPrice) else sCkE.readU64 (mData + MktOff.markPrice) - newPriceIx)
                else if sCkE.readU64 (mData + MktOff.markPrice) > newPriceIx then
                  Program.applySidePay mData false (if newPriceIx ≥ sCkE.readU64 (mData + MktOff.markPrice) then newPriceIx - sCkE.readU64 (mData + MktOff.markPrice) else sCkE.readU64 (mData + MktOff.markPrice) - newPriceIx)
                if fundE6Ix > 0 then Program.applySidePay mData (fundSignIx != 0) fundE6Ix
                storeU64 mData MktOff.markPrice newPriceIx
                storeU64 mData MktOff.lastOracleSlot csE) s1E = .ok () sPost →
            sPost.readU64 (mData + MktOff.markPrice) = newPriceIx ∧ sPost.readU64 (mData + MktOff.lastOracleSlot) = csE := fun s1E hSp1E h1 => by
          by_cases hup : newPriceIx > sCkE.readU64 (mData + MktOff.markPrice)
          · simp only [hup, ↓reduceIte] at h1; rw [bind_ok_iff] at h1; rcases h1 with ⟨_, s2E, hP, h2⟩
            exact hFinish2 s2E h2
          · simp only [hup, ↓reduceIte] at h1
            by_cases hdn : sCkE.readU64 (mData + MktOff.markPrice) > newPriceIx
            · simp only [hdn, ↓reduceIte] at h1; rw [bind_ok_iff] at h1; rcases h1 with ⟨_, s2E, hP, h2⟩
              exact hFinish2 s2E h2
            · simp only [hdn, ↓reduceIte] at h1; exact hFinish2 s1E h1
        by_cases hgt : (if sCkE.readU64 (mData + MktOff.oiLong) > sCkE.readU64 (mData + MktOff.oiShort)
            then sCkE.readU64 (mData + MktOff.oiLong) else sCkE.readU64 (mData + MktOff.oiShort)) > 0
        · have hgtB : ((if sCkE.readU64 (mData + MktOff.oiLong) > sCkE.readU64 (mData + MktOff.oiShort)
              then sCkE.readU64 (mData + MktOff.oiLong) else sCkE.readU64 (mData + MktOff.oiShort)) > 0) := hgt
          rw [ite_eq_left_of_eq_true _ _ (eq_true hgtB)] at hCallE
          rw [bind_ok_iff] at hCallE; rcases hCallE with ⟨_, s1E, hC, hCallE⟩
          stepReq hCallE
          have ⟨_, _, _, _, _, hS, _, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ _ _ _ _ _ (hSpCkE.mono (by omega)) hC
          exact hFinish1 s1E (hS.room_after (need := 120) (hSpCkE.mono (by omega))) hCallE
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)] at hCallE
          exact hFinish1 sCkE (hSpCkE.mono (by omega)) hCallE
      dsimp only [specs] at hRdPost
      unfold acctMktMarkPrice acctMktLastOracleSlot
      rw [← hRdPost MktOff.markPrice (by decide), ← hRdPost MktOff.lastOracleSlot (by decide)]
      exact ⟨hMpS1.1, by rw [hMpS1.2, hSlE]; rfl⟩
  refine ⟨hLen2, hIx18, fun _ _ => ⟨m1, m2, hM1, hC2M, ⟨hmOwn, hmSz, hmMag⟩, hLiveM2,
    (hI1.2.2.2.2.2.2.2.1.mp hSigByte), hAuthEq, hNpBounds.1, hNpBounds.2, hStPre, hSlotPre, hMp2', hSlot2, hEmptyRes, fun hNE => ?_⟩⟩
  have hNE' : 0 < (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.oiLong)).toNat ∨
      0 < (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.oiShort)).toNat ∨
      0 < (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.rawBasisLong)).toNat ∨
      0 < (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.rawBasisShort)).toNat := by
    rw [hRdPre MktOff.oiLong (by decide), hRdPre MktOff.oiShort (by decide), hRdPre MktOff.rawBasisLong (by decide), hRdPre MktOff.rawBasisShort (by decide)]
    exact hNE
  have hM := hMainNE hNE'
  dsimp only at hM
  rcases hM with ⟨hNpEq, _, _, hComb, hEqL, hEqS, hEqLInt, hEqSInt, hUp, hDn, hFun, hCfgNz, hCfg0⟩
  have hCfg0Res : acctMktFundingCfg m1 = 0 → fundSignIx = 0 ∧ fundE6Ix = 0 ∧
      natAbsDiff newPriceIx.toNat (acctMktMarkPrice m1).toNat ≤
        mulDivNat (acctMktMarkPrice m1).toNat
          (if c.slot == acctMktLastOracleSlot m1 + 1 && acctMktMaxMoveBps m1 > 1
           then acctMktMaxMoveBps m1 >>> 1 else acctMktMaxMoveBps m1).toNat BPS_DEN.toNat := by
    intro hC0
    obtain ⟨mC0, oC0, ixC0, pC0, hPC0, hFn0⟩ :=
      T5.op4_updateOracle_nonempty_cfg0_zero_funding (by change 64 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) hCall
    have hC0S : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.fundingCfg) = 0 := by
      rw [hRdPre MktOff.fundingCfg (by decide)]; exact hC0
    have hZ0 := hCfg0 hC0S
    dsimp only [sPre, specs] at hZ0 hComb hNpEq hC0S
    try rw [hIx1Eq] at hNpEq
    try rw [hIx10Eq] at hZ0
    rw [hRdPre MktOff.markPrice (by decide), hRdPre MktOff.lastOracleSlot (by decide), hRdPre MktOff.maxMoveBps (by decide)] at hZ0
    try rw [hRdPre MktOff.markPrice (by decide)] at hComb
    try rw [hRdPre MktOff.lastOracleSlot (by decide)] at hComb
    try rw [hRdPre MktOff.maxMoveBps (by decide)] at hComb
    try rw [hRdPre MktOff.markPrice (by decide)] at hNpEq
    rw [hP2] at hPC0; cases hPC0
    have hF0 := hFn0 hmSpan.1 hmSpan.2 hIxHi hIxNW hNE' hC0S
    rw [hIx9Eq, hIx10Eq] at hF0
    exact ⟨hF0.1, hF0.2.1, by change _ ≤ _; unfold mulDivNat; rw [← hNpEq]; exact hZ0.2.2.2.1⟩
  have hEffEq : effFundSign = fundSignIx ∧ effFundE6 = fundE6Ix := by
    by_cases hC0 : acctMktFundingCfg m1 = 0
    · have hS0 : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.fundingCfg) = 0 := by
        rw [hRdPre MktOff.fundingCfg (by decide)]; exact hC0
      have ⟨_, hEfs0, hEfe0, _⟩ := hCfg0 hS0
      have hF0 := hCfg0Res hC0
      rw [hEfs0, hEfe0, hF0.1, hF0.2.1]; exact ⟨rfl, rfl⟩
    · have hSNz : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.fundingCfg) ≠ 0 := by
        rw [hRdPre MktOff.fundingCfg (by decide)]; exact hC0
      have ⟨hFs, hFe, _⟩ := hCfgNz hSNz
      rw [hFs, hFe, hIx9Eq, hIx10Eq]; exact ⟨rfl, rfl⟩
  dsimp only [sPre, specs] at hNpEq hComb hEqL hEqS hUp hDn hFun hRdPre hRdPost
  rw [hIx1Eq] at hNpEq; rw [hNpEq] at hComb hEqL hEqS hUp hDn hFun
  rw [hEffEq.1] at hEqL hEqS hFun
  rw [hEffEq.2] at hComb hEqL hEqS hUp hDn hFun
  try rw [hRdPre MktOff.lastOracleSlot (by decide)] at hComb
  try rw [hRdPre MktOff.maxMoveBps (by decide)] at hComb
  try rw [hRdPre MktOff.markPrice (by decide)] at hComb hEqL hEqS hUp hDn hFun
  try rw [hRdPre MktOff.oiLong (by decide)] at hEqL hDn hFun
  try rw [hRdPre MktOff.oiShort (by decide)] at hEqS hUp hFun
  try rw [hRdPre MktOff.rawBasisLong (by decide)] at hEqL hDn hFun
  try rw [hRdPre MktOff.rawBasisShort (by decide)] at hEqS hUp hFun
  try rw [hRdPre MktOff.adlLong (by decide)] at hEqL hUp hFun
  try rw [hRdPre MktOff.adlShort (by decide)] at hEqS hDn hFun
  try rw [hRdPre MktOff.kLong (by decide)] at hEqL hUp hDn hFun
  try rw [hRdPre MktOff.kShort (by decide)] at hEqS hUp hDn hFun
  try rw [hRdPost MktOff.kLong (by decide)] at hEqL hUp hDn hFun
  try rw [hRdPost MktOff.kShort (by decide)] at hEqS hUp hDn hFun
  refine ⟨hComb, hEqL, hEqS, hUp, hDn, hFun, hCfg0Res, fun hCNz => ?_⟩
  obtain ⟨mNz, oNz, ixNz, pNz, hPNz, hNzFn⟩ :=
    T5.op4_updateOracle_nonempty_cfg_nz_budget (by change 64 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) hCall
  rw [hP2] at hPNz; cases hPNz
  have hSNz : (serializeTx c metas signers ix df.percProgId).readU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.fundingCfg) ≠ 0 := by
    rw [hRdPre MktOff.fundingCfg (by decide)]; exact hCNz
  have hNz := hNzFn hmSpan.1 hmSpan.2 hIxHi hIxNW hNE' hSNz
  have hMpPost : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.markPrice) = newPriceIx := by
    rw [hRdPost MktOff.markPrice (by decide)]; exact hMp2'
  rw [hRdPre MktOff.markPrice (by decide), hRdPre MktOff.lastOracleSlot (by decide),
      hRdPre MktOff.maxMoveBps (by decide), hRdPre MktOff.fundingCfg (by decide)] at hNz
  refine ⟨by rw [← hIx9Eq]; exact hNz.1, ?_, ?_⟩
  · have := hNz.2.1; dsimp only at this
    rw [hMpPost, hIx10Eq] at this
    have hSlotEq : (serializeTx c metas signers ix df.percProgId).slot = c.slot := rfl
    rw [hSlotEq] at this
    unfold acctMktMarkPrice acctMktLastOracleSlot acctMktMaxMoveBps
    unfold mulDivNat at ⊢
    simp only [T5.natAbsDiff, natAbsDiff] at this ⊢
    omega
  · have := hNz.2.2.2; dsimp only at this
    rw [hIx10Eq] at this
    exact this

/-! ## Section 5: Rule 6 — Full 1:1 Payout + `ChainPnlSolvent` Automatic Discharge -/

/-- **Proof A, Rule 6 Part A (`proofA_healthy_market_full_pot_pays_exact_claim`)**:
    Directly on compiled 4-arg `Program.realizeWinnerPnl` (no `forceHaircut`!) & `Program.creditMarketFromLoser`:
    whenever active and `totalPosPnl ≤ realizedPool`, 100% of `claim` is realized 1:1 into `pfl.capital`
    with `remPnl = 0` and zero insurance fronting. -/
theorem proofA_healthy_market_full_pot_pays_exact_claim :
    (∀ (dData mData fData claim remPnl : UInt64) (s s' : SvmState),
      StackRoom s 16 →
      STACK_MEM_HI.toNat ≤ dData.toNat → STACK_MEM_HI.toNat ≤ mData.toNat → STACK_MEM_HI.toNat ≤ fData.toNat →
      dData.toNat + DexOff.size.toNat ≤ 2 ^ 64 → mData.toNat + MktOff.size.toNat ≤ 2 ^ 64 →
      fData.toNat + PflOff.size.toNat ≤ 2 ^ 64 →
      (dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨ mData.toNat + MktOff.size.toNat ≤ dData.toNat) →
      (dData.toNat + DexOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ dData.toNat) →
      (mData.toNat + MktOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ mData.toNat) →
      Program.realizeWinnerPnl dData mData fData claim s = .ok remPnl s' →
      s.readU8 (mData + MktOff.status) = STATUS_ACTIVE →
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat ≤ (s.readU64 (mData + MktOff.realizedPool)).toNat →
      0 < (s.readU64 (mData + MktOff.totalPosPnl)).toNat → 0 < claim.toNat →
      remPnl = 0 ∧
      (s'.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + claim.toNat ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat = (s.readU64 (mData + MktOff.insurance)).toNat ∧
      (s'.readU64 (mData + MktOff.insFronted)).toNat = (s.readU64 (mData + MktOff.insFronted)).toNat ∧
      (claim.toNat ≤ (s.readU64 (mData + MktOff.totalPosPnl)).toNat →
        (s.readU64 (mData + MktOff.realizedPool)).toNat - claim.toNat ≥ (s.readU64 (mData + MktOff.totalPosPnl)).toNat - claim.toNat)) ∧
    (∀ (dData mData cashIn : UInt64) (s s' : SvmState),
      dData.toNat + DexOff.size.toNat ≤ 2 ^ 64 → mData.toNat + MktOff.size.toNat ≤ 2 ^ 64 →
      (dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨ mData.toNat + MktOff.size.toNat ≤ dData.toNat) →
      Program.creditMarketFromLoser dData mData cashIn s = .ok () s' →
      let ins := (s.readU64 (mData + MktOff.insurance)).toNat; let fronted := (s.readU64 (mData + MktOff.insFronted)).toNat
      let rPool := (s.readU64 (mData + MktOff.realizedPool)).toNat; let repay := min cashIn.toNat fronted; let poolAdd := cashIn.toNat - repay
      (s'.readU64 (mData + MktOff.insurance)).toNat = ins + repay ∧ (s'.readU64 (mData + MktOff.insFronted)).toNat = fronted - repay ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat = rPool + poolAdd ∧ (0 < poolAdd → (s'.readU64 (mData + MktOff.insFronted)).toNat = 0)) := by
  refine ⟨?_, ?_⟩
  · intro dData mData fData claim remPnl s s' hSp hDA hMA hPA hDO hMO hPO hDM hDF hMF hOk hAct hCov hTot hCl
    have hR := (T10.compiled_realizeWinnerPnl_exact_payout_and_fronting_guards dData mData fData claim remPnl s s'
      (by have := hSp.1; omega) (by have := hSp.2; omega) (by have := hSp.2; omega) (by have := hSp.2; omega)
      hDO hMO hPO hDM hDF hMF hOk).1 ⟨hAct, hCov, hTot, hCl⟩
    exact ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, fun _ => by omega⟩
  · intro dData mData cashIn s s' hDO hMO hDM hOk
    have hC := T10.compiled_creditMarketFromLoser_senior_repayment dData mData cashIn s s' hDO hMO hDM hOk
    exact ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.2.2.2.1⟩

private theorem settleAndRefreshLeg_flat_realize_exact
    (dData mData fData slotIdx curSlot sf : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hFlat : s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) = SIDE_FLAT ∨
             s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) = 0)
    (hAct : s.readU8 (mData + MktOff.status) = STATUS_ACTIVE)
    (hCov : (s.readU64 (mData + MktOff.totalPosPnl)).toNat ≤ (s.readU64 (mData + MktOff.realizedPool)).toNat)
    (hTotPos : 0 < (s.readU64 (fData + PflOff.capital + (0 : UInt64))).toNat ∨ True)
    (hTotNZ : 0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)).toNat →
              0 < (s.readU64 (mData + MktOff.totalPosPnl)).toNat)
    (hSet : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot false s = .ok sf s') :
    let lp := Program.legPtrAt fData slotIdx
    let claim := (s.readU64 (lp + LegOff.posPnl)).toNat
    sf = 0 ∧
    s'.readU64 (lp + LegOff.posPnl) = 0 ∧
    (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat + claim ∧
    (s'.readU64 (mData + MktOff.realizedPool)).toNat + claim = (s.readU64 (mData + MktOff.realizedPool)).toNat ∧
    (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + claim = (s.readU64 (mData + MktOff.totalPosPnl)).toNat ∧
    s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
    s'.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hFlatB : (s.readU8 (lp + LegOff.side) != SIDE_FLAT && decide (s.readU64 (lp + LegOff.rawBasis) > 0)) = false := by
    rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    rcases hFlat with hs | hr
    · exact h.1 hs
    · rw [hr] at h; exact absurd h.2 (by decide)
  unfold Program.settleAndRefreshLeg at hSet
  have hSet := bind_loadU8_ok hSet
  have hSet := bind_loadU64_ok hSet
  have hSet := bind_loadU64_ok hSet
  have hNotAct : ¬ ((s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
      decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0)) = true) := by
    dsimp only [lp] at hFlatB; rw [hFlatB]; decide
  have hTail := if_sol_false hNotAct hSet
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨pp2, sR, hReal, hTail⟩
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sW, hW, hTail⟩
  rw [storeU64_ok_iff] at hW
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sSy, hSync, hRet⟩
  rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, rfl⟩
  have hRSpec := kernel_realizeWinnerPnl_spec dData mData fData (s.readU64 (lp + LegOff.posPnl)) pp2 s sR
    hd hm hf hDM hDF hMF (hSp.mono (by omega)) hReal
  have hSpR : StackRoom sR 40 := hRSpec.2.1.room_after (need := 40) (hSp.mono (by omega))
  have ⟨hMSy, _, hCapSy⟩ := kernel_syncLegMargins_spec mData fData slotIdx curSlot sW s' hf hIdx
    (by unfold StackRoom at hSpR ⊢; rw [hW, writeU64_stackSp]; exact StackRoom.mono hSpR (by omega)) hSync
  have hPosPnlSy := (syncLegMargins_exact_mm_and_cap_lock mData fData slotIdx curSlot sW s' hm hf hIdx hMF
    (by unfold StackRoom at hSpR ⊢; rw [hW, writeU64_stackSp]; exact StackRoom.mono hSpR (by omega)) hSync).2.2.2
  have ⟨hPp0, hCapGain, hPayM⟩ : pp2 = 0 ∧
      (sR.readU64 (fData + PflOff.capital)).toNat =
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.posPnl)).toNat ∧
      ((sR.readU64 (mData + MktOff.realizedPool)).toNat + (s.readU64 (lp + LegOff.posPnl)).toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat ∧
       (sR.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (lp + LegOff.posPnl)).toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat ∧
       sR.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
       sR.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted)) := by
    by_cases hC0 : s.readU64 (lp + LegOff.posPnl) = 0
    · rw [hC0] at hReal; unfold Program.realizeWinnerPnl at hReal; simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hReal
      rcases hReal with ⟨rfl, rfl⟩; rw [hC0]; exact ⟨rfl, by simp, rfl, rfl, rfl, rfl⟩
    · have hClPos : 0 < (s.readU64 (lp + LegOff.posPnl)).toNat := UInt64.lt_iff_toNat_lt.mp (UInt64.pos_iff_ne_zero.mpr hC0)
      have hRT10 := T10.compiled_realizeWinnerPnl_exact_payout_and_fronting_guards dData mData fData (s.readU64 (lp + LegOff.posPnl)) pp2 s sR
        (by have := hSp.1; omega) (by have := hd.1; have := hSp.2; omega)
        (by have := hm.1; have := hSp.2; omega) (by have := hf.1; have := hSp.2; omega)
        (by have := hd.2; omega) (by have := hm.2; omega) (by have := hf.2; omega)
        hDM hDF hMF hReal
      have hREx := realizeWinnerPnl_exact_eq dData mData fData (s.readU64 (lp + LegOff.posPnl)) pp2 s sR
        hd hm hf hDM hDF hMF (hSp.mono (by omega)) hReal
      have hA := hRT10.1 ⟨hAct, hCov, hTotNZ hClPos, hClPos⟩
      have hHaircut := hRSpec.2.2.2.2.2.2.2.2.2.1
      have hPoolEq : (sR.readU64 (mData + MktOff.realizedPool)).toNat + (s.readU64 (lp + LegOff.posPnl)).toNat =
          (s.readU64 (mData + MktOff.realizedPool)).toNat := by
        have := hREx.2.2.1; have := hREx.2.2.2; have := hA.1; have := hA.2.1; have := hA.2.2.2.1; omega
      have hTotEq : (sR.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (lp + LegOff.posPnl)).toNat =
          (s.readU64 (mData + MktOff.totalPosPnl)).toNat := by
        have := hREx.2.2.1; have := hREx.2.2.2; have := hA.1; have := hA.2.1; omega
      exact ⟨hA.1, hA.2.1, hPoolEq, hTotEq, UInt64.toNat_inj.mp hA.2.2.1, UInt64.toNat_inj.mp hA.2.2.2.1⟩
  have hRLock : sR.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
    hf.memEqOutside_readU64 (by decide) hRSpec.1 fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
  have hWCap : sW.readU64 (fData + PflOff.capital) = sR.readU64 (fData + PflOff.capital) := by
    rw [hW]
    exact readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
      mem_writeU64_outside_span sR _ x _ (hNW_L LegOff.posPnl (by decide)) fun hin =>
        not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx)
  have hWLock : sW.readU64 (fData + PflOff.totalLockedMm) = sR.readU64 (fData + PflOff.totalLockedMm) := by
    rw [hW]
    exact readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
      mem_writeU64_outside_span sR _ x _ (hNW_L LegOff.posPnl (by decide)) fun hin =>
        not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub (by decide) hx)
  have hMEq_s' : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = sR.readU64 (mData + o) := fun o ho => by
    rw [hm.memEqOutside_readU64 ho hMSy fun x hx hr => by
          rcases hr with h | h | h | h | h
          · exact spanValid_disj_other_acct hm hf ho (by decide) hMF hx h
          · exact spanValid_disj_other_acct hm hf ho (by decide) hMF hx h
          · exact spanValid_disj_other_acct hm hf ho (by decide) hMF hx h
          · exact spanValid_disj_other_acct hm hf ho (by decide) hMF hx h
          · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub ho hx),
        hW, readU64_eq_of_memEqRange (hNW_M o ho) fun x hx =>
          mem_writeU64_outside_span sR _ x _ (hNW_L LegOff.posPnl (by decide)) fun hxL =>
            not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hxL)) (hm.inSpan_sub ho hx)]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPosPnlSy, hW, readU64_eq_of_memEqRange (hNW_L LegOff.posPnl (by decide)) (fun _ _ => rfl), SvmState.readU64_writeU64_same, hPp0]
  · change (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat + (s.readU64 (lp + LegOff.posPnl)).toNat
    have hCapSum : (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (sR.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat := by
      rw [hCapSy, hWCap, hWLock, hRLock]
    rw [hCapSum, hCapGain]; omega
  · rw [hMEq_s' MktOff.realizedPool (by decide)]; exact hPayM.1
  · rw [hMEq_s' MktOff.totalPosPnl (by decide)]; exact hPayM.2.1
  · rw [hMEq_s' MktOff.insurance (by decide)]; exact hPayM.2.2.1
  · rw [hMEq_s' MktOff.insFronted (by decide)]; exact hPayM.2.2.2

/-- **Proof A, Rule 6 Part B (`proofA_active_flat_market_full_payout_from_pnlSolvent`)**:
    End-to-end Gap-4 payout theorem on compiled `Program.handleRefreshLeg` (`Op 10`) & `cPost := commitTx c metas signers sPost`:
    under `ChainMktPnlSolventInv` + `ChainMktPotMutex`, on ANY active flat market (`rawBasisLong = 0 ∧ rawBasisShort = 0`),
    **WITHOUT assuming `totalPosPnl ≤ realizedPool`**:
    1. Automatically discharges `acctMktInsFronted m1 = 0` and `(acctMktTotalPosPnl m1).toNat ≤ (acctMktRealizedPool m1).toNat`
       via `ChainPnlSolvent.active_flat_market_pool_ge_totPnl_plus_fronted`,
    2. Proves 100% 1:1 payout of `acctLegPosPnl p1 slotIdx` directly into `p2` (`acctPflTotalCap p2 = acctPflTotalCap p1 + posPnl0`,
       `acctLegPosPnl p2 slotIdx = 0`, `realizedPool2 + posPnl0 = realizedPool1`, `totalPosPnl2 + posPnl0 = totalPosPnl1`,
       and `acctMktInsurance m2 = acctMktInsurance m1 ∧ acctMktInsFronted m2 = 0`). -/
theorem proofA_active_flat_market_full_payout_from_pnlSolvent
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (pflKeys : List Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    (hOpt0 : (if 2 ≤ ix.size then byteArrayRead ix 1 else 0) = 0)
    (hCall : Program.handleRefreshLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    let cPost := commitTx c metas signers sPost
    3 ≤ metas.length ∧
    ∀ (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length),
      ∃ (dAcct1 mAcct1 pAcct1 mAcct2 pAcct2 : ChainAcct) (slotIdx : Nat),
        c.accts (metas[0]'h0).key = some dAcct1 ∧ c.accts (metas[1]'h1).key = some mAcct1 ∧ c.accts (metas[2]'h2).key = some pAcct1 ∧
      cPost.accts (metas[1]'h1).key = some mAcct2 ∧ cPost.accts (metas[2]'h2).key = some pAcct2 ∧
      isLiveDexAcct df.percProgId dAcct1 ∧ isLiveMktAcct df.percProgId mAcct1 ∧ isLivePflAcct df.percProgId pAcct1 ∧
      acctMktDex mAcct1 = (metas[0]'h0).key ∧ acctPflDex pAcct1 = (metas[0]'h0).key ∧
      slotIdx < MAX_LEGS.toNat ∧ acctLegActive pAcct1 slotIdx ≠ 0 ∧ acctLegMarket pAcct1 slotIdx = (metas[1]'h1).key ∧
      ((metas[0]'h0).key = df.dexKey →
       ChainPnlSolvent.ChainMktPnlSolventInv df c (metas[1]'h1).key pflKeys →
       ChainMktPotMutex df.percProgId mAcct1 →
       acctMktStatus mAcct1 = STATUS_ACTIVE →
       acctMktRawBasisLong mAcct1 = 0 → acctMktRawBasisShort mAcct1 = 0 →
       (acctLegSide pAcct1 slotIdx = SIDE_FLAT ∨ acctLegSide pAcct1 slotIdx = SIDE_LONG ∨ acctLegSide pAcct1 slotIdx = SIDE_SHORT) →
       (0 < (acctLegPosPnl pAcct1 slotIdx).toNat → 0 < (acctMktTotalPosPnl mAcct1).toNat) →
       acctMktInsFronted mAcct1 = 0 ∧
       (acctMktTotalPosPnl mAcct1).toNat ≤ (acctMktRealizedPool mAcct1).toNat ∧
       (acctLegSide pAcct1 slotIdx = SIDE_FLAT ∨ (acctLegRawBasis pAcct1 slotIdx).toNat = 0) ∧
       let claim := (acctLegPosPnl pAcct1 slotIdx).toNat
       acctLegPosPnl pAcct2 slotIdx = 0 ∧
       acctPflTotalCap pAcct2 = acctPflTotalCap pAcct1 + claim ∧
       (acctMktRealizedPool mAcct2).toNat + claim = (acctMktRealizedPool mAcct1).toNat ∧
       (acctMktTotalPosPnl mAcct2).toNat + claim = (acctMktTotalPosPnl mAcct1).toNat ∧
       acctMktInsurance mAcct2 = acctMktInsurance mAcct1 ∧
       acctMktInsFronted mAcct2 = 0) := by
  intro cPost
  let optFlag : UInt8 := if 2 ≤ ix.size then byteArrayRead ix 1 else 0
  let sPre := serializeTx c metas signers ix df.percProgId; let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId
  have hPeel := hCall; unfold Program.handleRefreshLeg at hPeel
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨⟨n, dex, ixS, progId⟩, sP, hP0, hPeel⟩
  have hP0' := hP0; rw [hv.parseIxOnly_valid] at hP0'
  rcases Prod.mk.inj (SvmStep.ok.inj hP0').1 with ⟨rfl, rfl, rfl, rfl⟩
  cases (SvmStep.ok.inj hP0').2
  have ⟨hN3B, hPeel⟩ := bind_require_ok hPeel
  have hLen3 : 3 ≤ metas.length := by
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN3B)
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    rw [UInt64.toNat_ofNat_of_lt' (by rw [txAccSpecs_length]; have := hB.1; omega), txAccSpecs_length] at hGe
    exact hGe
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨mkt, hN1, hPeel⟩
  have hMktEq : mkt = accPtr ACC_MEM_LO specs 1 := by
    have h := hv.nextCursor_at (k := 0) (by rw [txAccSpecs_length]; omega); rw [h] at hN1; cases hN1; rfl
  subst hMktEq
  rcases bind_pureM_ok (PureM.nextCursor _) hPeel with ⟨pfl, hN2, hPeel⟩
  have hPflEq : pfl = accPtr ACC_MEM_LO specs 2 := by
    have h := hv.nextCursor_at (k := 1) (by rw [txAccSpecs_length]; omega); rw [h] at hN2; cases hN2; rfl
  subst hPflEq
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hPeel with ⟨_, hNd2, hPeel⟩
  have hnd0 := nonDup_of_requireNonDup hB h0 hNd0
  have hnd1 := nonDup_of_requireNonDup hB h1 hNd1
  have hnd2 := nonDup_of_requireNonDup hB h2 hNd2
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, _, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, hWr2, hPeel⟩
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hWr1).1
  have hWrt2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 ((prog_requireWritable_ok_iff ..).mp hWr2).1
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk0, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk2, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hDexM, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hDexP, hPeel⟩
  obtain ⟨dAcct1, hd1, hdOwn, hdSz, hdMag, hdSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  obtain ⟨mAcct1, hm1, hmLive, hmDexRaw, hmSpan, _, _, _⟩ := Spec.requireMktAcct_ok rfl hB h0 h1 hnd0 hnd1 hChk1 hDexM
  obtain ⟨pAcct1, hp1, hpLive, hpDexRaw, hpSpan, _, _, _⟩ := Spec.requirePflAcct_ok rfl hB h0 h2 hnd0 hnd2 hChk2 hDexP
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := ⟨hdSpan.1, hdSpan.2⟩
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) := ⟨hmSpan.1, hmSpan.2⟩
  have hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) := ⟨hpSpan.1, hpSpan.2⟩
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dAcct1 := by unfold Chain.acctOrEmpty; rw [hd1]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hm1]
  have hOr2 : c.acctOrEmpty (metas[2]'h2).key = pAcct1 := by unfold Chain.acctOrEmpty; rw [hp1]
  have hDM' : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr0, hdSz]; exact Nat.le_refl _) (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _)
  have hDF' : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h2 (by omega) hnd0 hnd2 (by rw [hOr0, hdSz]; exact Nat.le_refl _) (by rw [hOr2, hpLive.2.1]; exact Nat.le_refl _)
  have hMF' : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size :=
    slot_dataPtr_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _) (by rw [hOr2, hpLive.2.1]; exact Nat.le_refl _)
  have hPeel := bind_loadU8_ok hPeel; have ⟨_, hPeel⟩ := bind_require_ok hPeel
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨curSlot, sClk, hCk, hPeel⟩
  have hSpPre : StackRoom sPre 4096 := ⟨by change 4096 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  have ⟨_, hAccCk, hStCk⟩ := getClockSlot_step curSlot sPre sClk (hSpPre.mono (by omega)) hCk
  have hSpCk : StackRoom sClk 128 := hStCk.room_after (need := 128) (hSpPre.mono (by omega))
  have hPeel := bind_loadU64_ok hPeel
  rcases bind_pureM_ok (findLegLoop_pure _ _ _) hPeel with ⟨slotIdxU, hFind, hPeel⟩
  have ⟨hSlotLtB, hPeel⟩ := bind_require_ok hPeel
  have hSlotLt : slotIdxU.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotLtB)
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, hLegMkt, hPeel⟩
  have ⟨_, hActCk, _⟩ := findLegLoop_found_active _ _ 0 hFind hSlotLt
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hActPre : sPre.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.active) ≠ 0 := by
    change sClk.mem _ ≠ 0 at hActCk
    have hNW0 := (hLpV.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).1
    rw [hAccCk _ (by have := hLpV.1; omega)] at hActCk
    exact hActCk
  have hMktPre : readPubkey sPre (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.market) =
      (metas[1]'h1).key := by
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ sClk sClk).mp hLegMkt).1
    have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hK8 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 8 :=
      ptr_add_nat ABI.accKeyOffset 8 (by dsimp only [specs]; have := hI1.2.1; omega) h8
    have hMaxI : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hK32 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)).toNat + 32 ≤ 2 ^ 64 := by
      rw [hK8]; dsimp only [specs] at hI1 ⊢; have := hI1.2.1; omega
    have hM32 := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
    have hL32 := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).1
    rw [readPubkey_eq_of_mem_agree (s2 := sClk) hM32 (fun x hx => (hAccCk x (by unfold inSpanNat at hx; rw [hL32] at hx; have := hLpV.1; omega)).symm)]
    rw [← hEq, readPubkey_eq_of_mem_agree (s2 := sPre) hK32 (fun x hx => by
      have hStLe : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      exact hAccCk x (by dsimp only [specs] at hI1 hK8 ⊢; unfold inSpanNat at hx; rw [hK8] at hx; have := hI1.1; omega))]
    exact hI1.2.2.2.1
  have ⟨hLegAct1, hLegMkt1⟩ := slot_leg_active_and_market (progId := df.percProgId) hB h2 hnd2 hp1 hpLive.2.1 hfV hSlotLt hActPre hMktPre
  have hIxB := ixPtr_bounds (progId := df.percProgId) hB
  have hOf2 : ∃ ofv sOpt, (if UInt64.ofNat ix.size ≥ 2 then loadU8 (afterAccsPtr ACC_MEM_LO specs + 8) 1 else pure 0) sClk = .ok ofv sOpt ∧
      (if (ofv == 2) = true then do
          let lp := Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU
          let side ← loadU8 lp LegOff.side
          let rawB ← loadU64 lp LegOff.rawBasis
          SolanaM.require (side != SIDE_FLAT && decide (rawB > 0)) PErr.positionHealthy
          let kSide ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
          let entryK ← loadU64 lp LegOff.entryK
          SolanaM.require (decide (entryK > kSide)) PErr.positionHealthy
          let loss ← Program.mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
          let avail1 ← checkedAdd64 (← loadU64 lp LegOff.posPnl) (← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.capital)
          let availTot ← checkedAdd64 avail1 (← loadU64 lp LegOff.lockedMm)
          SolanaM.require (decide (loss > availTot)) PErr.positionHealthy
          storeU8 lp LegOff.bankruptMark 1
          storeU64 lp LegOff.lastRefreshSlot curSlot
        else do
          SolanaM.require (ofv == 0) PErr.invalidParams
          let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
              (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2))
              slotIdxU curSlot false
          Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU) sOpt = .ok () sPost := by
    by_cases hGe : UInt64.ofNat ix.size ≥ 2
    · simp only [hGe, ↓reduceIte, bind_ok_iff] at hPeel ⊢
      rcases hPeel with ⟨ofv, sOpt, hOf, hRest⟩
      exact ⟨ofv, sOpt, hOf, hRest⟩
    · simp only [hGe, ↓reduceIte, bind_ok_iff, pure_ok_iff] at hPeel ⊢
      rcases hPeel with ⟨ofv, sOpt, ⟨rfl, rfl⟩, hRest⟩
      exact ⟨0, sOpt, ⟨rfl, rfl⟩, hRest⟩
  rcases hOf2 with ⟨ofv, sOpt, hOf, hPeelOpt⟩
  have hOfEq : ofv = 0 := by
    rw [← hOpt0]
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    have h8u : (8 : UInt64).toNat = 8 := rfl
    have h1u : (1 : UInt64).toNat = 1 := rfl
    have hIxNat : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat_of_lt' (by have := hB.2.2; omega)
    by_cases h2le : 2 ≤ ix.size
    · have h2leU : UInt64.ofNat ix.size ≥ 2 := UInt64.le_iff_toNat_le.mpr (by rw [hIxNat]; exact h2le)
      simp only [h2leU, ↓reduceIte, loadU8_ok_iff] at hOf; rcases hOf with ⟨rfl, _⟩
      simp only [h2le, ↓reduceIte]
      have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hCk1 : sClk.mem ((afterAccsPtr ACC_MEM_LO specs + 8) + 1) = sPre.mem ((afterAccsPtr ACC_MEM_LO specs + 8) + 1) :=
        hAccCk _ (by dsimp only [specs] at hIxB ⊢; have h1u : (1 : UInt64).toNat = 1 := rfl; have := hIxB.1; have := hIxB.2; rw [u64_add_toNat_noWrap (by omega)]; omega)
      change sClk.mem ((afterAccsPtr ACC_MEM_LO specs + 8) + 1) = byteArrayRead ix 1
      rw [hCk1]; exact serializeTx_ix_readU8 c metas signers ix df.percProgId hB 1 (by omega)
    · have hLtU' : ¬ UInt64.ofNat ix.size ≥ 2 := fun h => h2le (by have := UInt64.le_iff_toNat_le.mp h; rwa [hIxNat] at this)
      simp only [hLtU', ↓reduceIte, pure_ok_iff] at hOf
      simp only [h2le, ↓reduceIte]; exact hOf.1
  have hOptS : sOpt = sClk := by
    by_cases h2le : UInt64.ofNat ix.size ≥ 2
    · simp only [h2le, ↓reduceIte, loadU8_ok_iff] at hOf; exact hOf.2
    · simp only [h2le, ↓reduceIte, pure_ok_iff] at hOf; exact hOf.2
  rw [hOfEq, hOptS] at hPeelOpt
  have hOpt0F : ((0 : UInt8) == 2) = false := rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hOpt0F]; decide))] at hPeelOpt
  have ⟨_, hPeel⟩ := bind_require_ok hPeelOpt
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨sf, sSet, hSet, hFree⟩
  have hC2M := commitTx_writable_at_slot c metas signers sPost hWrt1 h1 rfl hnd1
  have hC2P := commitTx_writable_at_slot c metas signers sPost hWrt2 h2 rfl hnd2
  refine ⟨hLen3, fun _ _ _ => ⟨dAcct1, mAcct1, pAcct1,
    readChainAcctFromSlot sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty (metas[1]'h1).key).executable,
    readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2) (c.acctOrEmpty (metas[2]'h2).key).executable,
    slotIdxU.toNat, hd1, hm1, hp1, hC2M, hC2P, ⟨hdOwn, hdSz, hdMag⟩, hmLive, hpLive, hmDexRaw, hpDexRaw,
    hSlotLt, hLegAct1, hLegMkt1, fun hDexIsKey hPnlSolv hPotMut hAct hFlatL hFlatS hSideClean hTotNZ => ?_⟩⟩
  have hmDex : acctMktDex mAcct1 = df.dexKey := hmDexRaw.trans hDexIsKey
  have hpDex : acctPflDex pAcct1 = df.dexKey := hpDexRaw.trans hDexIsKey
  have ⟨hCovPF, hCovOnly⟩ := ChainPnlSolvent.active_flat_market_pool_ge_totPnl_plus_fronted hPnlSolv hm1 hmLive hmDex hAct hFlatL hFlatS
  have hFront0 : acctMktInsFronted mAcct1 = 0 := by
    have hMut := hPotMut hmLive
    rcases hMut with hR0 | hF0
    · have : (acctMktRealizedPool mAcct1).toNat = 0 := by rw [hR0]; rfl
      have hZ : (0 : UInt64).toNat = 0 := rfl
      exact UInt64.toNat_inj.mp (by rw [hZ]; omega)
    · exact hF0
  have hLegFlat : acctLegSide pAcct1 slotIdxU.toNat = SIDE_FLAT ∨ (acctLegRawBasis pAcct1 slotIdxU.toNat).toNat = 0 := by
    rcases hSideClean with hs | hs | hs
    · exact Or.inl hs
    · right
      have hSumL := (hPnlSolv.2.2 mAcct1 hm1 hmLive hmDex hAct).2.1
      rw [hFlatL] at hSumL
      have hMem := hPnlSolv.2.1 (metas[2]'h2).key pAcct1 hp1 hpLive hpDex
      have hZ := (LeanSVM.Verify.ChainLegSum.sumChainLegs_eq_zero_iff _ _ _).mp hSumL.symm (metas[2]'h2).key hMem slotIdxU.toNat hSlotLt
      rwa [ChainPnlSolvent.legSideRawBasis_of_live hp1 hpLive hpDex hLegAct1 hLegMkt1 hs] at hZ
    · right
      have hSumS := (hPnlSolv.2.2 mAcct1 hm1 hmLive hmDex hAct).2.2.1
      rw [hFlatS] at hSumS
      have hMem := hPnlSolv.2.1 (metas[2]'h2).key pAcct1 hp1 hpLive hpDex
      have hZ := (LeanSVM.Verify.ChainLegSum.sumChainLegs_eq_zero_iff _ _ _).mp hSumS.symm (metas[2]'h2).key hMem slotIdxU.toNat hSlotLt
      rwa [ChainPnlSolvent.legSideRawBasis_of_live hp1 hpLive hpDex hLegAct1 hLegMkt1 hs] at hZ
  -- Readback pre-state values at `sClk`
  have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPreEq : ∀ (a : ChainAcct) (j : Nat) (hj : j < metas.length)
      (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      c.accts (metas[j]'hj).key = some a → ∀ (off : UInt64), off.toNat + 8 ≤ a.data.size →
      sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs j) + off) = byteArrayReadU64 a.data off.toNat := fun a j hj hnd ha off ho => by
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [ha]
    have hMaxI : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    dsimp only [specs] at hI ⊢
    have hDP : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 :=
      ptr_add_nat ABI.accDataOffset 88 (by have := hI.2.1; rw [hOr] at this; omega) rfl
    have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by rw [hDP]; have := hI.2.1; rw [hOr] at this; omega), hDP]; have := hI.2.1; rw [hOr] at this; omega
    rw [readU64_eq_of_mem_agree (s2 := sPre) hNW fun x hx =>
      hAccCk x (by unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by rw [hDP]; have := hI.2.1; rw [hOr] at this; omega), hDP] at hx; have := hI.1; omega)]
    exact slot_rdU64 hB hj hnd ha off ho
  have hPreM := hPreEq mAcct1 1 h1 hnd1 hm1; have hPreP := hPreEq pAcct1 2 h2 hnd2 hp1
  have hLpPtrAdd : ∀ (off : UInt64), off.toNat ≤ PflOff.legStride.toNat →
      Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + off =
      AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + UInt64.ofNat (legOffNat slotIdxU.toNat + off.toNat) := fun off ho => by
    apply UInt64.toNat_inj.mp
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    have h976 : PflOff.size.toNat = 976 := rfl; have hMax : MAX_LEGS.toNat = 8 := rfl
    have hf976 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)).toNat + 976 < 2 ^ 64 := by have := hfV.2; rw [h976] at this; exact this
    have hMul : (slotIdxU * PflOff.legStride).toNat = slotIdxU.toNat * 104 := by rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
    have hA1 : (PflOff.headerSize + slotIdxU * PflOff.legStride).toNat = 144 + slotIdxU.toNat * 104 := by
      rw [u64_add_toNat_noWrap (by rw [h144, hMul]; omega), h144, hMul]
    have hBase : (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU).toNat =
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)).toNat + (144 + slotIdxU.toNat * 104) := by
      unfold Program.legPtrAt; rw [u64_add_assoc, u64_add_toNat_noWrap (by rw [hA1]; omega), hA1]
    have hL : (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + off).toNat =
        (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU).toNat + off.toNat :=
      u64_add_toNat_noWrap (by rw [hBase]; omega)
    unfold legOffNat; rw [hL, hBase, u64_add_ofNat_toNat_noWrap (by rw [h144, h104]; omega), h144, h104]; omega
  have hPreSide : sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.side) =
      acctLegSide pAcct1 slotIdxU.toNat := by
    have hSlotLt8 : slotIdxU.toNat < 8 := hSlotLt
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    have h976 : PflOff.size.toNat = 976 := rfl; have hS1 : LegOff.side.toNat = 1 := rfl
    have hOffOk : legOffNat slotIdxU.toNat + LegOff.side.toNat + 1 ≤ (c.acctOrEmpty (metas[2]'h2).key).data.size := by
      rw [hOr2, hpLive.2.1]; unfold legOffNat; rw [h144, h104, h976, hS1]; omega
    dsimp only [specs] at *
    rw [hLpPtrAdd LegOff.side (by decide)]; change sClk.mem _ = _
    have := hAccCk (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + UInt64.ofNat (legOffNat slotIdxU.toNat + LegOff.side.toNat))
      (by have := (hLpV.off_noWrap (off := LegOff.side) (w := 1) (by decide) (by decide)).1; rw [← hLpPtrAdd LegOff.side (by decide)]; have := hLpV.1; omega)
    rw [this]; have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h2 hnd2
      (off := legOffNat slotIdxU.toNat + LegOff.side.toNat) hOffOk
    rw [hOr2] at hR; exact hR
  have hPreL64 : ∀ (off : UInt64), off.toNat + 8 ≤ PflOff.legStride.toNat →
      sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + off) =
        byteArrayReadU64 pAcct1.data (legOffNat slotIdxU.toNat + off.toNat) := fun off ho => by
    have hSlotLt8 : slotIdxU.toNat < 8 := hSlotLt
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    have h976 : PflOff.size.toNat = 976 := rfl
    have hHo : off.toNat + 8 ≤ 104 := by rw [← h104]; exact ho
    have hSz : legOffNat slotIdxU.toNat + off.toNat + 8 ≤ 976 := by
      unfold legOffNat; rw [h144, h104]; omega
    have hBnd : legOffNat slotIdxU.toNat + off.toNat < 2 ^ 64 := by omega
    rw [hLpPtrAdd off (by omega)]
    exact (hPreP (UInt64.ofNat (legOffNat slotIdxU.toNat + off.toNat))
      (by rw [UInt64.toNat_ofNat_of_lt' hBnd, hpLive.2.1, h976]; exact hSz)).trans
      (by rw [UInt64.toNat_ofNat_of_lt' hBnd])
  have hPreRaw : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.rawBasis) = acctLegRawBasis pAcct1 slotIdxU.toNat :=
    by simpa [acctLegRawBasis] using hPreL64 LegOff.rawBasis (by decide)
  have hPrePP : sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.posPnl) = acctLegPosPnl pAcct1 slotIdxU.toNat :=
    by simpa [acctLegPosPnl] using hPreL64 LegOff.posPnl (by decide)
  have hPreCap : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + PflOff.capital) = acctPflCapital pAcct1 :=
    by simpa [acctPflCapital] using hPreP PflOff.capital (by rw [hpLive.2.1]; decide)
  have hPreLock : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + PflOff.totalLockedMm) = acctPflTotalLockedMm pAcct1 :=
    by simpa [acctPflTotalLockedMm] using hPreP PflOff.totalLockedMm (by rw [hpLive.2.1]; decide)
  have hPrePool : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.realizedPool) = acctMktRealizedPool mAcct1 :=
    by simpa [acctMktRealizedPool] using hPreM MktOff.realizedPool (by rw [hmLive.2.1]; decide)
  have hPreTot : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.totalPosPnl) = acctMktTotalPosPnl mAcct1 :=
    by simpa [acctMktTotalPosPnl] using hPreM MktOff.totalPosPnl (by rw [hmLive.2.1]; decide)
  have hPreIns : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance) = acctMktInsurance mAcct1 :=
    by simpa [acctMktInsurance] using hPreM MktOff.insurance (by rw [hmLive.2.1]; decide)
  have hPreFr : sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insFronted) = acctMktInsFronted mAcct1 :=
    by simpa [acctMktInsFronted] using hPreM MktOff.insFronted (by rw [hmLive.2.1]; decide)
  have hPreSt : sClk.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.status) = acctMktStatus mAcct1 := by
    dsimp only [specs] at hmV ⊢
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.status.toNat) (by rw [hOr1, hmLive.2.1]; decide)
    rw [hOr1] at hR; change _ = acctMktStatus mAcct1 at hR
    have hStEq : MktOff.status = UInt64.ofNat MktOff.status.toNat := rfl
    have hInGe : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + UInt64.ofNat MktOff.status.toNat).toNat := by
      rw [← hStEq]; have := (hmV.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)).1; have := hmV.1; omega
    change sClk.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status) = _
    rw [hStEq]; change sClk.mem _ = _; rw [hAccCk _ (by have := hInGe; omega)]; exact hR
  have hFlatClk : sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.side) = SIDE_FLAT ∨
      sClk.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.rawBasis) = 0 := by
    rw [hPreSide, hPreRaw]; rcases hLegFlat with h | h; exact Or.inl h; exact Or.inr (UInt64.toNat_inj.mp h)
  have ⟨_, hSetPP, hSetCap, hSetPool, hSetTot, hSetIns, hSetFr⟩ := settleAndRefreshLeg_flat_realize_exact _ _ _ slotIdxU curSlot sf sClk sSet
    hdV hmV hfV hSlotLt hDM' hDF' hMF' (hSpCk.mono (by omega)) hFlatClk (by rw [hPreSt]; exact hAct) (by rw [hPreTot, hPrePool]; exact hCovOnly)
    (Or.inr trivial) (fun hPos => by rw [hPrePP] at hPos; rw [hPreTot]; exact hTotNZ hPos) hSet
  have ⟨hFrMem, _, hFrCap, hFrLock⟩ := kernel_freeLegIfEmpty_spec _ slotIdxU sSet sPost hfV hSlotLt hFree
  have hFrSt := kernel_freeLegIfEmpty_state _ slotIdxU sSet sPost hfV hSlotLt hFree
  have ⟨hOutSet, _, _, _, _, _⟩ := settleRefresh_preserves_outside_data4 hdV hmV hfV hSlotLt hDM' hDF' hMF' (hSpCk.mono (by omega)) hSet
  have hOutAllPost : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size x →
      sPost.mem x = sPre.mem x := fun x hx hd' hm' hf' => by
    rw [hFrMem x (fun h => hf' (legPtrAt_inSpan_pfl hfV hSlotLt h)), hOutSet x hx hd' hm' hf', hAccCk x (by omega)]
  have hHdrM := readChainAcct_live_pres_of_hdr_agree hB h1 hnd1 hm1 hmLive.2.1 fun x hLo hHi =>
    hOutAllPost x (by have := (serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1).1; omega)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h0 hnd1 hnd0 (by rw [hOr0, hdSz]; exact Nat.le_refl _) hLo hHi)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h1 hnd1 hnd1 (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _) hLo hHi)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h2 hnd1 hnd2 (by rw [hOr2, hpLive.2.1]; exact Nat.le_refl _) hLo hHi)
  have hHdrP := readChainAcct_live_pres_of_hdr_agree hB h2 hnd2 hp1 hpLive.2.1 fun x hLo hHi =>
    hOutAllPost x (by have := (serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2).1; omega)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h2 h0 hnd2 hnd0 (by rw [hOr0, hdSz]; exact Nat.le_refl _) hLo hHi)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h2 h1 hnd2 hnd1 (by rw [hOr1, hmLive.2.1]; exact Nat.le_refl _) hLo hHi)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h2 h2 hnd2 hnd2 (by rw [hOr2, hpLive.2.1]; exact Nat.le_refl _) hLo hHi)
  have hPostP64 : ∀ (off : UInt64), off.toNat + 8 ≤ PflOff.size.toNat →
      byteArrayReadU64 (readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
        (c.acctOrEmpty (metas[2]'h2).key).executable).data off.toNat =
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + off) := fun off ho => by
    have := readChainAcctFromSlot_readU64 sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable off.toNat (by rw [hHdrP.2.2.1]; exact ho)
      (by have := (hfV.off_noWrap (off := off) (w := 8) ho (by decide)).2.1; rw [u64_add_toNat_noWrap (by have := hfV.2; omega)] at this; exact this)
    simpa [UInt64.ofNat_toNat] using this
  have hPostM64 : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
      byteArrayReadU64 (readChainAcctFromSlot sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1)
        (c.acctOrEmpty (metas[1]'h1).key).executable).data off.toNat =
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + off) := fun off ho => by
    have := readChainAcctFromSlot_readU64 sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1)
      (c.acctOrEmpty (metas[1]'h1).key).executable off.toNat (by rw [hHdrM.2.2.1]; exact ho)
      (by have := (hmV.off_noWrap (off := off) (w := 8) ho (by decide)).2.1; rw [u64_add_toNat_noWrap (by have := hmV.2; omega)] at this; exact this)
    simpa [UInt64.ofNat_toNat] using this
  have hMPost : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + off) =
      sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + off) := fun off ho =>
    readU64_eq_of_mem_agree (hmV.off_noWrap (off := off) (w := 8) ho (by decide)).2.1 fun x hx =>
      hFrMem x fun hL => not_inSpan_of_spansDisjoint hMF' (legPtrAt_inSpan_pfl hfV hSlotLt hL) (hmV.inSpan_sub ho (w := 8) ⟨hx.1, hx.2⟩)
  have hPPPost0 : byteArrayReadU64 (readChainAcctFromSlot sPost (metas[2]'h2).key (accPtr ACC_MEM_LO specs 2)
      (c.acctOrEmpty (metas[2]'h2).key).executable).data (legOffNat slotIdxU.toNat + LegOff.posPnl.toNat) = 0 := by
    have hSlotLt8 : slotIdxU.toNat < 8 := hSlotLt
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
    have h976 : PflOff.size.toNat = 976 := rfl; have hPpLe : LegOff.posPnl.toNat + 8 ≤ 104 := by decide
    have hBnd : legOffNat slotIdxU.toNat + LegOff.posPnl.toNat < 2 ^ 64 := by
      unfold legOffNat; rw [h144, h104]; omega
    have hSz : legOffNat slotIdxU.toNat + LegOff.posPnl.toNat + 8 ≤ PflOff.size.toNat := by
      unfold legOffNat; rw [h144, h104, h976]; omega
    have hEqP := hPostP64 (UInt64.ofNat (legOffNat slotIdxU.toNat + LegOff.posPnl.toNat))
      (by rw [UInt64.toNat_ofNat_of_lt' hBnd]; exact hSz)
    rw [UInt64.toNat_ofNat_of_lt' hBnd, ← hLpPtrAdd LegOff.posPnl (by decide)] at hEqP
    rw [hEqP]
    rcases hFrSt with rfl | _
    · exact hSetPP
    · -- When `freeLegIfEmpty` zeroes `lp`, `posPnl` in `sSet` was already `0`, or `zeroWordsLoop` wrote 0!
      have := hSetPP
      have hFrZero : Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU sSet = .ok () sPost := hFree
      unfold Program.freeLegIfEmpty at hFrZero
      have hFrZero := bind_loadU8_ok hFrZero
      by_cases hA : (sSet.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.active) != 0) = true
      · simp only [hA, ↓reduceIte] at hFrZero
        have hFrZero := bind_loadU8_ok hFrZero; have hFrZero := bind_loadU64_ok hFrZero
        have hFrZero := bind_loadU64_ok hFrZero; have hFrZero := bind_loadU64_ok hFrZero
        rcases ite_sol_cases hFrZero with hFrZero | hFrZero
        · have hLP0 : (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + 0).toNat +
              (PflOff.legStride >>> 3).toNat * 8 ≤ 2 ^ 64 := by
            rw [u64_add_0]; have : (PflOff.legStride >>> 3).toNat = 13 := by decide
            have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega
          have hZ5 := zeroWordsLoop_zero_u64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU)
            13 0 (PflOff.legStride >>> 3) 8 sSet sPost (by decide) (by decide) hLP0 (by decide) hFrZero
          have h5Eq : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + 0 + (8 : UInt64) * 8 =
              Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdxU + LegOff.posPnl := by
            rw [u64_add_0]; congr 1
          rwa [h5Eq] at hZ5
        · rw [pure_ok_iff] at hFrZero; rw [hFrZero.2]; exact hSetPP
      · simp only [hA, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hFrZero; rw [hFrZero.2]; exact hSetPP
  refine ⟨hFront0, hCovOnly, hLegFlat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [acctLegPosPnl] using hPPPost0
  · unfold acctPflTotalCap acctPflCapital acctPflTotalLockedMm
    rw [hPostP64 PflOff.capital (by decide), hPostP64 PflOff.totalLockedMm (by decide), hFrCap, hFrLock]
    rw [hPrePP, hPreCap, hPreLock] at hSetCap; exact hSetCap
  · rw [acctMktRealizedPool, hPostM64 MktOff.realizedPool (by decide), hMPost MktOff.realizedPool (by decide)]
    rw [hPrePP, hPrePool] at hSetPool; exact hSetPool
  · rw [acctMktTotalPosPnl, hPostM64 MktOff.totalPosPnl (by decide), hMPost MktOff.totalPosPnl (by decide)]
    rw [hPrePP, hPreTot] at hSetTot; exact hSetTot
  · unfold acctMktInsurance at hPreIns ⊢
    rw [hPostM64 MktOff.insurance (by decide), hMPost MktOff.insurance (by decide), hSetIns, hPreIns]
  · unfold acctMktInsFronted at hPreFr ⊢
    rw [hPostM64 MktOff.insFronted (by decide), hMPost MktOff.insFronted (by decide), hSetFr, hPreFr]
    exact hFront0

/-! ## Section 6: Rule 7 — `Op 2 CreateMarket` Margin Rules + 5-Move Keeper Window -/

private theorem writesWithin_mkt_sub (mData : Ptr) (hm : MktPtrValid mData)
    {off w : UInt64} {lo : Nat} (hLo : lo ≤ off.toNat) (hHi : off.toNat + w.toNat ≤ MktOff.size.toNat)
    {x : UInt64} (hx : inSpan (mData + off) w x) : inSpanNat (mData + UInt64.ofNat lo) (MktOff.size.toNat - lo) x := by
  have hSz : MktOff.size.toNat = 464 := rfl
  have hL : (mData + UInt64.ofNat lo).toNat = mData.toNat + lo := u64_add_ofNat_toNat_noWrap (by have := hm.2; omega)
  have hO : (mData + off).toNat = mData.toNat + off.toNat := u64_add_toNat_noWrap (by have := hm.2; omega)
  unfold inSpan at hx; unfold inSpanNat; rw [hL]; rw [hO] at hx; omega

/-- **Proof A, Rule 7 Part 1 (`proofA_op2_createMarket_exports_margin_rules`)**:
    Directly on compiled Phase 1 `Program.handleCreateMarket` (`parseStrict4`, Cut 8 no creator signer,
    1-arg `checkFundingCfg`, no `log64`) + `cPost := commitTx c metas signers sPost`:
    enforces all margin/fee inequalities on `ix` bytes AND exports `KeeperTraceAlgebra.ChainMktCreationRules`
    directly on `cPost.accts (metas[1]).key` (`k5MoveBps + liqAtP5 ≤ mmBps`, `5 * maxMoveBps + liqFeeBps ≤ mmBps`,
    `mmBps + maxMoveBps ≤ imBps`, `maxMoveBps ≤ 1500`, `tradeFeeBps ≤ 1000`, and `T7T8.issue20_openSpreadCapBps_bounds`). -/
theorem proofA_op2_createMarket_exports_margin_rules
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    let cPost := commitTx c metas signers sPost
    let imBps := (byteArrayReadU64 ix 9).toNat
    let mmBps := (byteArrayReadU64 ix 17).toNat
    let liqFeeBps := (byteArrayReadU64 ix 25).toNat
    let tradeFeeBps := (byteArrayReadU64 ix 33).toNat
    let maxMoveBps := (byteArrayReadU64 ix 41).toNat
    let k5MoveBps := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
    let liqAtP5 := liqFeeBps + (liqFeeBps * k5MoveBps + 9999) / 10000
    4 ≤ metas.length ∧ 81 ≤ ix.size ∧
    0 < mmBps ∧ mmBps < imBps ∧ imBps ≤ BPS_DEN.toNat ∧
    liqFeeBps ≤ mmBps ∧ maxMoveBps ≤ 1500 ∧ tradeFeeBps ≤ 1000 ∧
    k5MoveBps + liqAtP5 ≤ mmBps ∧ 5 * maxMoveBps + liqFeeBps ≤ mmBps ∧ mmBps + maxMoveBps ≤ imBps ∧
    (let cap := imBps - mmBps; maxMoveBps ≤ cap ∧ mmBps + cap ≤ imBps) ∧
    ∀ (h1 : 1 < metas.length),
      ∃ (m2 : ChainAcct),
        cPost.accts (metas[1]'h1).key = some m2 ∧
      KeeperTraceAlgebra.ChainMktCreationRules df cPost (metas[1]'h1).key ∧
      (acctMktImBps m2).toNat = imBps ∧ (acctMktMmBps m2).toNat = mmBps ∧
      (acctMktLiqFeeBps m2).toNat = liqFeeBps ∧ (acctMktTradeFeeBps m2).toNat = tradeFeeBps ∧
      (acctMktMaxMoveBps m2).toNat = maxMoveBps := by
  intro cPost imBpsN mmBpsN liqFeeBpsN tradeFeeBpsN maxMoveBpsN k5MoveBpsN liqAtP5N
  let sPre := serializeTx c metas signers ix df.percProgId; let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId
  have hPeel := hCall; unfold Program.handleCreateMarket at hPeel
  rcases bind_pureM_ok (PureM.parseStrict4 _ _) hPeel with ⟨⟨dex, mkt, mint, oracleAuth, ixS, progId⟩, hP4, hPeel⟩
  rcases hv.parseStrict4_ok hP4 with ⟨_, hLen4, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3⟩
  rw [txAccSpecs_length] at hLen4
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  have ⟨hIx81B, hPeel⟩ := bind_require_ok hPeel
  have hIx81 : 81 ≤ ix.size := by
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIx81B)
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    rwa [UInt64.toNat_ofNat_of_lt' (by have := hB.2.2; omega)] at hGe
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hPeel with ⟨_, _, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hPeel with ⟨_, hChk0, hPeel⟩
  have hFreshPure : PureM (Program.checkFreshAccount (accPtr ACC_MEM_LO specs 1)
      (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) MktOff.size) := by
    unfold Program.checkFreshAccount
    exact PureM.bind (pureM_prog_requireWritable _) fun _ => PureM.bind (pureM_prog_requireKeyEq _ _ _) fun _ =>
      PureM.bind (PureM.dataLen _) fun _ => PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.loadU32 _ _) fun _ => PureM.require _ _
  rcases bind_pureM_ok hFreshPure hPeel with ⟨_, hFr1, hPeel⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hPeel with ⟨_, _, hPeel⟩
  obtain ⟨dAcct1, hd1, _, hdSz, _, hdSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChk0
  -- Unpack `checkFreshAccount` on slot 1 (`mkt`)
  have hFrUnpack := hFr1
  unfold Program.checkFreshAccount at hFrUnpack
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hFrUnpack with ⟨_, hWr1, hFrUnpack⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hFrUnpack with ⟨_, hOwn1, hFrUnpack⟩
  rcases bind_pureM_ok (PureM.dataLen _) hFrUnpack with ⟨dl1, hDl1, hFrUnpack⟩
  have ⟨hDlEqB, hFrUnpack⟩ := bind_require_ok hFrUnpack
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hWr1).1
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hOwn1Eq : (c.acctOrEmpty (metas[1]'h1).key).owner = df.percProgId := by
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ sPre sPre).mp hOwn1).1
    have hPid := serializeTx_progId_eq c metas signers ix df.percProgId hB
    rw [← hI1.2.2.2.2.1, hEq, hPid]
  have hSz1Eq : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by
    have hDlPre : dl1 = sPre.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset) := by
      unfold AccountView.dataLen at hDl1; exact (do_readU64_ok hDl1).1
    have hDlSz := hI1.2.2.2.2.2.2.1
    rw [beq_iff_eq.mp hDlEqB] at hDlPre; rw [← hDlPre] at hDlSz
    have hB1 := hB.2.1 (metas[1]'h1) (List.getElem_mem h1)
    have h10343 : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    have := congrArg UInt64.toNat hDlSz
    rw [UInt64.toNat_ofNat_of_lt' (by omega)] at this; exact this.symm
  have hM1Span : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat ∧
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat + MktOff.size.toNat < 2 ^ 64 := by
    have hLoStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have hM464 : MktOff.size.toNat = 464 := rfl
    have hI1B := hI1.2.1; have hI1Lo := hI1.1
    have hDP : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 88 :=
      ptr_add_nat ABI.accDataOffset 88 (by rw [hSz1Eq] at hI1B; omega) h88
    dsimp only [specs]; rw [hDP]; rw [hSz1Eq] at hI1B; exact ⟨by omega, by omega⟩
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) := hM1Span
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := ⟨hdSpan.1, hdSpan.2⟩
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dAcct1 := by unfold Chain.acctOrEmpty; rw [hd1]
  have hDM := slot_dataPtr_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr0, hdSz]; exact Nat.le_refl _) (by rw [hSz1Eq]; exact Nat.le_refl _)
  -- Peel `loadU64` ix bytes
  stepLoad64 hPeel; stepLoad64 hPeel; stepLoad64 hPeel; stepLoad64 hPeel; stepLoad64 hPeel
  stepLoad64 hPeel; stepLoad64 hPeel; stepLoad64 hPeel; stepLoad64 hPeel
  have hFcPure : PureM (if UInt64.ofNat ix.size ≥ 121 then loadU64 (afterAccsPtr ACC_MEM_LO specs + 8) 113 else pure (0 : UInt64)) := by
    split; exact PureM.loadU64 _ _; exact PureM.pure _
  have hMfPure : PureM (if UInt64.ofNat ix.size ≥ 123 then loadU16 (afterAccsPtr ACC_MEM_LO specs + 8) 121 else pure (0 : UInt16)) := by
    split; exact PureM.loadU16 _ _; exact PureM.pure _
  rcases do_if_val_jp_ok hPeel with ⟨fCfgVal, sFc, hFc, hPeel⟩; have := hFcPure _ _ _ hFc; subst sFc
  have hFcEq : fCfgVal = if UInt64.ofNat ix.size ≥ 121 then sPre.readU64 ((afterAccsPtr ACC_MEM_LO specs + 8) + 113) else 0 := by
    by_cases h121 : UInt64.ofNat ix.size ≥ 121
    · simp only [h121, ↓reduceIte, loadU64_ok_iff] at hFc ⊢; exact hFc.1
    · simp only [h121, ↓reduceIte, pure_ok_iff] at hFc ⊢; exact hFc.1
  subst fCfgVal
  rcases do_if_val_jp_ok hPeel with ⟨_, sMf, hMf, hPeel⟩; have := hMfPure _ _ _ hMf; subst sMf
  stepReq hPeel; stepReq hPeel
  have hPzPure : PureM (Program.pubkeyIsZero ((afterAccsPtr ACC_MEM_LO specs + 8) + 81)) := by
    unfold Program.pubkeyIsZero
    exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
      PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ => PureM.pure _
  have hPeel := do_if_req_pure_req_jp_ok (PureM.require _ _) hPzPure (fun _ => PureM.require _ _) hPeel
  stepReq hPeel; stepReq hPeel
  have ⟨hMmImB, hPeel⟩ := bind_require_ok hPeel
  have ⟨hLiqMmB, hPeel⟩ := bind_require_ok hPeel
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hPeel with ⟨sumK5, hSumK5, hPeel⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hPeel with ⟨sumMm, hSumMm, hPeel⟩
  have ⟨hRuleB, hPeel⟩ := bind_require_ok hPeel
  have ⟨hTfMaxB, hPeel⟩ := bind_require_ok hPeel
  -- Check rules arithmetic on `sPre.readU64 (ixPtr + ...)` = `byteArrayReadU64 ix ...`
  have hImEq : sPre.readU64 ((afterAccsPtr ACC_MEM_LO specs + 8) + 9) = byteArrayReadU64 ix 9 :=
    serializeTx_ix_readU64 c metas signers ix df.percProgId hB 9 (by omega)
  have hMmEq : sPre.readU64 ((afterAccsPtr ACC_MEM_LO specs + 8) + 17) = byteArrayReadU64 ix 17 :=
    serializeTx_ix_readU64 c metas signers ix df.percProgId hB 17 (by omega)
  have hLiqEq : sPre.readU64 ((afterAccsPtr ACC_MEM_LO specs + 8) + 25) = byteArrayReadU64 ix 25 :=
    serializeTx_ix_readU64 c metas signers ix df.percProgId hB 25 (by omega)
  have hTfEq : sPre.readU64 ((afterAccsPtr ACC_MEM_LO specs + 8) + 33) = byteArrayReadU64 ix 33 :=
    serializeTx_ix_readU64 c metas signers ix df.percProgId hB 33 (by omega)
  have hMvEq : sPre.readU64 ((afterAccsPtr ACC_MEM_LO specs + 8) + 41) = byteArrayReadU64 ix 41 :=
    serializeTx_ix_readU64 c metas signers ix df.percProgId hB 41 (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hMmImB hLiqMmB hRuleB hTfMaxB
  rw [hImEq, hMmEq] at hMmImB
  rw [hLiqEq, hMmEq, hMvEq] at hLiqMmB
  rw [hTfEq] at hTfMaxB
  have hMmPos : 0 < mmBpsN := UInt64.lt_iff_toNat_lt.mp hMmImB.1.1
  have hMmLtIm : mmBpsN < imBpsN := UInt64.lt_iff_toNat_lt.mp hMmImB.1.2
  have hImLe : imBpsN ≤ BPS_DEN.toNat := UInt64.le_iff_toNat_le.mp hMmImB.2
  have hLiqLe : liqFeeBpsN ≤ mmBpsN := UInt64.le_iff_toNat_le.mp hLiqMmB.1
  have hMaxM : maxMoveBpsN ≤ 1500 := UInt64.le_iff_toNat_le.mp hLiqMmB.2
  have hTfLe : tradeFeeBpsN ≤ 1000 := UInt64.le_iff_toNat_le.mp hTfMaxB.1.1
  let mU := byteArrayReadU64 ix 41; let fU := byteArrayReadU64 ix 25
  have hMaxM' : mU.toNat ≤ 1500 := hMaxM; have hLiqLe' : fU.toNat ≤ mmBpsN := hLiqLe
  have hK5Eq : (5 * mU + (mU * mU * 12 + 9999) / 10000).toNat = k5MoveBpsN := by
    have hM2 := Nat.mul_le_mul hMaxM' hMaxM'
    have h5n : (5 : UInt64).toNat = 5 := rfl; have h12n : (12 : UInt64).toNat = 12 := rfl
    have h9n : (9999 : UInt64).toNat = 9999 := rfl; have h10kn : (10000 : UInt64).toNat = 10000 := rfl
    have h5m : (5 * mU).toNat = 5 * mU.toNat := by rw [UInt64.toNat_mul, h5n, Nat.mod_eq_of_lt (by omega)]
    have hmm : (mU * mU).toNat = mU.toNat * mU.toNat := by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    have hmm12 : (mU * mU * 12).toNat = mU.toNat * mU.toNat * 12 := by rw [UInt64.toNat_mul, hmm, h12n, Nat.mod_eq_of_lt (by omega)]
    have hNum : (mU * mU * 12 + 9999).toNat = mU.toNat * mU.toNat * 12 + 9999 := by rw [u64_add_toNat_noWrap (by rw [hmm12, h9n]; omega), hmm12, h9n]
    have hDiv : ((mU * mU * 12 + 9999) / 10000).toNat = (mU.toNat * mU.toNat * 12 + 9999) / 10000 := by rw [UInt64.toNat_div, hNum, h10kn]
    rw [u64_add_toNat_noWrap (by rw [h5m, hDiv]; omega), h5m, hDiv]
  have hK5Le : (5 * mU + (mU * mU * 12 + 9999) / 10000).toNat ≤ 10200 := by
    rw [hK5Eq]; change 5 * mU.toNat + (mU.toNat * mU.toNat * 12 + 9999) / 10000 ≤ 10200
    have hM2_12 : mU.toNat * mU.toNat * 12 ≤ 27000000 :=
      Nat.le_trans (Nat.mul_le_mul_right 12 (Nat.mul_le_mul hMaxM' hMaxM')) (by decide)
    have hDivLe : (mU.toNat * mU.toNat * 12 + 9999) / 10000 ≤ 2700 := by
      apply Nat.le_of_lt_succ
      apply Nat.div_lt_of_lt_mul
      have : 10000 * 2701 = 27010000 := rfl
      omega
    omega
  have hLiq5Eq : (fU + (fU * (5 * mU + (mU * mU * 12 + 9999) / 10000) + 9999) / 10000).toNat = liqAtP5N := by
    have h9n : (9999 : UInt64).toNat = 9999 := rfl; have h10kn : (10000 : UInt64).toNat = 10000 := rfl
    have hBps : BPS_DEN.toNat = 10000 := rfl
    have hF10k : fU.toNat ≤ 10000 := Nat.le_trans hLiqLe' (by omega)
    have hProd : fU.toNat * k5MoveBpsN ≤ 10000 * 10200 := Nat.mul_le_mul hF10k (by rwa [← hK5Eq])
    have hMul : (fU * (5 * mU + (mU * mU * 12 + 9999) / 10000)).toNat = fU.toNat * k5MoveBpsN := by
      rw [UInt64.toNat_mul, hK5Eq, Nat.mod_eq_of_lt (by omega)]
    have hNum : (fU * (5 * mU + (mU * mU * 12 + 9999) / 10000) + 9999).toNat = fU.toNat * k5MoveBpsN + 9999 := by
      rw [u64_add_toNat_noWrap (by rw [hMul, h9n]; omega), hMul, h9n]
    have hDiv : ((fU * (5 * mU + (mU * mU * 12 + 9999) / 10000) + 9999) / 10000).toNat = (fU.toNat * k5MoveBpsN + 9999) / 10000 := by
      rw [UInt64.toNat_div, hNum, h10kn]
    have hDivLe : (fU.toNat * k5MoveBpsN + 9999) / 10000 ≤ (10000 * 10200 + 9999) / 10000 :=
      Nat.div_le_div_right (by omega)
    rw [u64_add_toNat_noWrap (by rw [hDiv]; omega), hDiv]
  have hK5SumLe : k5MoveBpsN + liqAtP5N ≤ mmBpsN := by
    have hLe := UInt64.le_iff_toNat_le.mp hRuleB.1; rw [((checkedAdd64_ok_iff ..).mp hSumK5).2.2.1, hMvEq, hLiqEq] at hLe
    rw [hMmEq] at hLe; change (5 * mU + (mU * mU * 12 + 9999) / 10000).toNat + _ ≤ _ at hLe
    rwa [hK5Eq, hLiq5Eq] at hLe
  have hImGap : mmBpsN + maxMoveBpsN ≤ imBpsN := by
    have hLe := UInt64.le_iff_toNat_le.mp hRuleB.2; rw [((checkedAdd64_ok_iff ..).mp hSumMm).2.2.1, hMmEq, hMvEq, hImEq] at hLe; exact hLe
  have h5Sum : 5 * maxMoveBpsN + liqFeeBpsN ≤ mmBpsN := by dsimp only [k5MoveBpsN, liqAtP5N] at hK5SumLe; omega
  -- Peel `checkFundingCfg`, `mulDiv64Ceil`, `nextMarketId` update, `zeroWordsLoop`, and `mkt` stores!
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sCfc, hChkF, hPeel⟩
  have ⟨hsCfc, _⟩ := kernel_checkFundingCfg_spec _ sPre sCfc hChkF; subst sCfc
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨initNot, sNot, hNot, hPeel⟩
  have hSpPre : StackRoom sPre 4096 := ⟨by change 4096 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  have ⟨_, _, _, _, _, hStNot, hAccNot, _, _⟩ :=
    MathSpecs.mulDiv64Ceil_full_spec _ _ POS_SCALE initNot sPre sNot (hSpPre.mono (by omega)) hNot
  have hSpNot := hStNot.room_after (need := 100) (hSpPre.mono (by omega))
  stepReq hPeel
  stepLoad64 hPeel
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hPeel with ⟨nxtMid, _, hPeel⟩
  stepStore64 hPeel
  let sAfterDex := sNot.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextMarketId) nxtMid
  -- Remaining program (`zeroWordsLoop` + stores) writes strictly inside `mData + [0, MktOff.size)`!
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  have hNW_M : ∀ off w : UInt64, off.toNat + w.toNat ≤ MktOff.size.toNat → (mData + off).toNat + w.toNat ≤ 2 ^ 64 := fun off w ho => by
    dsimp only [mData]
    have hO : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + off).toNat =
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat + off.toNat :=
      u64_add_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) ho) _) hmV.2)
    rw [hO, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left ho _) (Nat.le_of_lt hmV.2)
  have hMSub : ∀ (off w : UInt64), off.toNat + w.toNat ≤ MktOff.size.toNat →
      ∀ x, inSpan (mData + off) w x → inSpanNat mData MktOff.size.toNat x := fun off w ho x hx =>
    hmV.inSpan_sub ho hx
  have hMSub168 : ∀ (off w : UInt64), 168 ≤ off.toNat → off.toNat + w.toNat ≤ MktOff.size.toNat →
      ∀ x, inSpan (mData + off) w x → inSpanNat (mData + 168) (MktOff.size.toNat - 168) x := fun off w hlo hhi x hx =>
    writesWithin_mkt_sub mData hmV hlo hhi hx
  have hMSub4 : ∀ (off w : UInt64), 4 ≤ off.toNat → off.toNat + w.toNat ≤ MktOff.size.toNat →
      ∀ x, inSpan (mData + off) w x → inSpanNat (mData + 4) (MktOff.size.toNat - 4) x := fun off w hlo hhi x hx =>
    writesWithin_mkt_sub mData hmV hlo hhi hx
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sZ, hZ, hPeel⟩
  have hZW := zeroWordsLoop_writesWithin mData 0 (MktOff.size >>> 3)
    (by dsimp only [mData]; rw [u64_add_0, show (MktOff.size >>> 3).toNat = 58 by decide]; exact Nat.le_of_lt hmV.2)
    (by decide) sAfterDex () sZ hZ
  have hAccAfterDex : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat mData MktOff.size.toNat x → sZ.mem x = sAfterDex.mem x := fun x _ hNotM =>
    hZW x fun hin => hNotM (by
      dsimp only [mData] at *
      unfold inSpanNat at hin ⊢; rw [u64_add_0] at hin
      have h58 : (MktOff.size >>> 3).toNat = 58 := by decide
      have h464 : MktOff.size.toNat = 464 := rfl; have := hmV.2; omega)
  rw [bind_ok_iff] at hPeel; rcases hPeel with ⟨_, sMag, hMagSt, hPeel⟩
  rw [storeU32_ok_iff] at hMagSt; subst sMag
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sSt, hSt, hPeel⟩; rw [storeU8_ok_iff] at hSt
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sMf2, hMf2, hPeel⟩; rw [storeU16_ok_iff] at hMf2
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sMid, hMid, hPeel⟩; rw [storeU64_ok_iff] at hMid
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sPk1, hPk1, hPeel⟩
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sPk2, hPk2, hPeel⟩
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sMp, hMp, hPeel⟩; rw [storeU64_ok_iff] at hMp
  rcases (bind_ok_iff ..).mp hPeel with ⟨cs2, sCk2, hCk2, hPeel⟩
  have hSpZ : StackRoom sZ 80 := by
    have hSpEqZ := zeroWordsLoop_stackSp mData 0 (MktOff.size >>> 3) sAfterDex sZ hZ
    unfold StackRoom at hSpNot ⊢; rw [hSpEqZ, writeU64_stackSp]
    exact ⟨Nat.le_trans (by decide) hSpNot.1, hSpNot.2⟩
  have hSpMp : StackRoom sMp 80 := by
    have hW1 : sPk1.stackSp = sMid.stackSp := pubkeyCopy_stackSp hPk1
    have hW2 : sPk2.stackSp = sPk1.stackSp := pubkeyCopy_stackSp hPk2
    unfold StackRoom at hSpZ ⊢
    rw [hMp]; simp only [writeU64_stackSp]
    rw [hW2, hW1, hMid, writeU64_stackSp, hMf2, writeU16_stackSp, hSt, writeU8_stackSp]; exact hSpZ
  have ⟨_, hAccCk2, _⟩ := getClockSlot_step cs2 sMp sCk2 (hSpMp.mono (by omega)) hCk2
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sLs, hLs, hPeel⟩; rw [storeU64_ok_iff] at hLs
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sMs, hMs, hPeel⟩; rw [storeU64_ok_iff] at hMs
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sIm, hIm, hPeel⟩; rw [storeU64_ok_iff] at hIm
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sMm, hMm, hPeel⟩; rw [storeU64_ok_iff] at hMm
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sLf, hLf, hPeel⟩; rw [storeU64_ok_iff] at hLf
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sTf, hTf, hPeel⟩; rw [storeU64_ok_iff] at hTf
  rcases (bind_ok_iff ..).mp hPeel with ⟨_, sMv, hMv, hPeel⟩; rw [storeU64_ok_iff] at hMv
  have hMktSz : MktOff.size.toNat = 464 := rfl
  have hmV2 : mData.toNat + 464 < 2 ^ 64 := hmV.2
  have hPeelOutside : ∀ (st1 st2 : SvmState) (off w : UInt64), 168 ≤ off.toNat → off.toNat + w.toNat ≤ 464 →
      memEqOutside st2.mem st1.mem (inSpan (mData + off) w) →
      memEqOutside st2.mem st1.mem (inSpanNat (mData + 168) (464 - 168)) := fun _ _ off w hlo hhi hEq x hx =>
    hEq x (fun hin => hx (hMSub168 off w hlo hhi x hin))
  have hMvOut : memEqOutside sPost.mem sMv.mem (inSpanNat (mData + 168) (MktOff.size.toNat - 168)) := by
    rw [hMktSz]
    rcases (bind_ok_iff ..).mp hPeel with ⟨_, s1, hs1, hP⟩; rw [storeU64_ok_iff] at hs1
    rcases (bind_ok_iff ..).mp hP with ⟨_, s2, hs2, hP⟩; rw [storeU64_ok_iff] at hs2
    rcases (bind_ok_iff ..).mp hP with ⟨_, s3, hs3, hP⟩; rw [storeU64_ok_iff] at hs3
    rcases (bind_ok_iff ..).mp hP with ⟨_, s4, hs4, hP⟩; rw [storeU64_ok_iff] at hs4
    rcases (bind_ok_iff ..).mp hP with ⟨_, s5, hs5, hP⟩; rw [storeU64_ok_iff] at hs5
    rcases (bind_ok_iff ..).mp hP with ⟨_, s6, hs6, hP⟩; rw [storeU64_ok_iff] at hs6
    have h1 : memEqOutside s6.mem sMv.mem (inSpanNat (mData + 168) (464 - 168)) := fun x hx => by
      have hSub : ∀ off : UInt64, 168 ≤ off.toNat → off.toNat + 8 ≤ 464 →
          ∀ (st : SvmState) v, (st.writeU64 (mData + off) v).mem x = st.mem x := fun off hlo hhi st v =>
        mem_writeU64_outside_span _ _ x _ (hNW_M off 8 hhi) (fun hin => hx (hMSub168 off 8 hlo hhi x hin))
      rw [hs6, hSub MktOff.minMm (by decide) (by decide),
          hs5, hSub MktOff.kShort (by decide) (by decide),
          hs4, hSub MktOff.kLong (by decide) (by decide),
          hs3, hSub MktOff.adlShort (by decide) (by decide),
          hs2, hSub MktOff.adlLong (by decide) (by decide),
          hs1, hSub MktOff.maxOi (by decide) (by decide)]
    have h113 : ∃ s7, (do
        storeU64 mData MktOff.fundingCfg (if UInt64.ofNat ix.size ≥ 121 then sPre.readU64 ((afterAccsPtr ACC_MEM_LO specs + 8) + 113) else 0)
        if UInt64.ofNat ix.size ≥ 155 then pubkeyCopy (mData + MktOff.insuranceAuth) ((afterAccsPtr ACC_MEM_LO specs + 8) + 123) else pure ()
        if UInt64.ofNat ix.size ≥ 187 then pubkeyCopy (mData + MktOff.bufferAuth) ((afterAccsPtr ACC_MEM_LO specs + 8) + 155) else pure ()) s7 = .ok () sPost ∧
        memEqOutside s7.mem s6.mem (inSpanNat (mData + 168) (464 - 168)) := by
      by_cases hc : UInt64.ofNat ix.size ≥ 113
      · rw [ite_eq_left hc] at hP
        rcases (bind_ok_iff ..).mp hP with ⟨_, s7, hs7, hP2⟩
        exact ⟨s7, hP2, hPeelOutside _ _ MktOff.rewardRecipient 32 (by decide) (by decide)
          (WritesWithin.pubkeyCopy _ _ (hNW_M MktOff.rewardRecipient 32 (by decide)) _ () s7 hs7)⟩
      · rw [ite_eq_right hc] at hP
        exact ⟨s6, hP, fun _ _ => rfl⟩
    rcases h113 with ⟨s7, hP, h2⟩
    rcases (bind_ok_iff ..).mp hP with ⟨_, s8, hs8, hP⟩; rw [storeU64_ok_iff] at hs8
    have h3 : memEqOutside s8.mem s7.mem (inSpanNat (mData + 168) (464 - 168)) := fun x hx => by
      rw [hs8]; exact mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.fundingCfg 8 (by decide))
        (fun hin => hx (hMSub168 MktOff.fundingCfg 8 (by decide) (by decide) x hin))
    have h155 : ∃ s9, (if UInt64.ofNat ix.size ≥ 187 then pubkeyCopy (mData + MktOff.bufferAuth) ((afterAccsPtr ACC_MEM_LO specs + 8) + 155) else pure ()) s9 = .ok () sPost ∧
        memEqOutside s9.mem s8.mem (inSpanNat (mData + 168) (464 - 168)) := by
      by_cases hc : UInt64.ofNat ix.size ≥ 155
      · rw [ite_eq_left hc] at hP
        rcases (bind_ok_iff ..).mp hP with ⟨_, s9, hs9, hP2⟩
        exact ⟨s9, hP2, hPeelOutside _ _ MktOff.insuranceAuth 32 (by decide) (by decide)
          (WritesWithin.pubkeyCopy _ _ (hNW_M MktOff.insuranceAuth 32 (by decide)) _ () s9 hs9)⟩
      · rw [ite_eq_right hc] at hP
        exact ⟨s8, hP, fun _ _ => rfl⟩
    rcases h155 with ⟨s9, hP, h4⟩
    have h5 : memEqOutside sPost.mem s9.mem (inSpanNat (mData + 168) (464 - 168)) := by
      by_cases hc : UInt64.ofNat ix.size ≥ 187
      · rw [ite_eq_left hc] at hP
        exact hPeelOutside _ _ MktOff.bufferAuth 32 (by decide) (by decide)
          (WritesWithin.pubkeyCopy _ _ (hNW_M MktOff.bufferAuth 32 (by decide)) _ () sPost hP)
      · rw [ite_eq_right hc] at hP
        rw [pure_ok_iff] at hP; rw [hP.2]; exact fun _ _ => rfl
    intro x hx
    rw [h5 x hx, h4 x hx, h3 x hx, h2 x hx, h1 x hx]
  have hPk1W := WritesWithin.pubkeyCopy (mData + MktOff.dex) (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0))
    (hNW_M MktOff.dex 32 (by decide)) _ () sPk1 hPk1
  have hPk2W := WritesWithin.pubkeyCopy (mData + MktOff.oracleAuth) (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3))
    (hNW_M MktOff.oracleAuth 32 (by decide)) sPk1 () sPk2 hPk2
  have hM4n : (4 : UInt64).toNat = 4 := rfl
  have hM168n : (168 : UInt64).toNat = 168 := rfl
  have hM4 : (mData + 4).toNat = mData.toNat + 4 := by
    have := u64_add_toNat_noWrap (a := mData) (b := 4) (by rw [hM4n]; exact Nat.lt_trans (Nat.add_lt_add_left (by decide) _) hmV2)
    rwa [hM4n] at this
  have hM168 : (mData + 168).toNat = mData.toNat + 168 := by
    have := u64_add_toNat_noWrap (a := mData) (b := 168) (by rw [hM168n]; exact Nat.lt_trans (Nat.add_lt_add_left (by decide) _) hmV2)
    rwa [hM168n] at this
  have hOutsideDM : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size x →
      ¬ inSpanNat mData MktOff.size.toNat x → sPost.mem x = sPre.mem x := fun x hx hNotD hNotM => by
    have hN4 : ¬ inSpanNat (mData + 4) (MktOff.size.toNat - 4) x := fun h => hNotM (by
      unfold inSpanNat at h ⊢; rw [hM4] at h; rw [hMktSz] at h ⊢; omega)
    have hN168 : ¬ inSpanNat (mData + 168) (MktOff.size.toNat - 168) x := fun h => hNotM (by
      unfold inSpanNat at h ⊢; rw [hM168] at h; rw [hMktSz] at h ⊢; omega)
    have hN0 : ¬ inSpan mData 4 x := fun h => hNotM (hmV.inSpan_sub (off := 0) (w := 4) (by decide) (by rwa [u64_add_0]))
    have hW64 : ∀ (st : SvmState) (off v : UInt64), 4 ≤ off.toNat → off.toNat + 8 ≤ MktOff.size.toNat →
        (st.writeU64 (mData + off) v).mem x = st.mem x := fun st off v ho hhi =>
      mem_writeU64_outside_span _ _ x _ (hNW_M off 8 hhi) fun hin => hN4 (hMSub4 off 8 ho hhi x hin)
    rw [hMvOut x hN168, hMv, hW64 _ MktOff.maxMoveBps _ (by decide) (by decide),
        hTf, hW64 _ MktOff.tradeFeeBps _ (by decide) (by decide),
        hLf, hW64 _ MktOff.liqFeeBps _ (by decide) (by decide),
        hMm, hW64 _ MktOff.mmBps _ (by decide) (by decide),
        hIm, hW64 _ MktOff.imBps _ (by decide) (by decide),
        hMs, hW64 _ MktOff.maxStaleness _ (by decide) (by decide),
        hLs, hW64 _ MktOff.lastOracleSlot _ (by decide) (by decide),
        hAccCk2 x (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx))),
        hMp, hW64 _ MktOff.markPrice _ (by decide) (by decide),
        hPk2W x (fun hin => hN4 (hMSub4 MktOff.oracleAuth 32 (by decide) (by decide) x hin)),
        hPk1W x (fun hin => hN4 (hMSub4 MktOff.dex 32 (by decide) (by decide) x hin)),
        hMid, hW64 _ MktOff.marketId _ (by decide) (by decide),
        hMf2, mem_writeU16_outside _ _ x _ (hNW_M MktOff.maxFrontBps 2 (by decide)) (fun hin => hN4 (hMSub4 MktOff.maxFrontBps 2 (by decide) (by decide) x hin)),
        hSt, mem_writeU8_outside _ _ x _ (fun hin => hN4 (hMSub4 MktOff.status 1 (by decide) (by decide) x hin)),
        mem_writeU32_outside _ _ x _ (hNW_M MktOff.magic 4 (by decide))
          (by rw [show MktOff.magic = 0 from rfl, u64_add_0]; exact hN0),
        hAccAfterDex x hx hNotM]
    dsimp only [sAfterDex]
    rw [mem_writeU64_outside_span _ _ x _ (hdV.off_noWrap (off := DexOff.nextMarketId) (w := 8) (by decide) (by decide)).2.1
      (fun hin => hNotD (hdV.inSpan_sub (by decide) hin)),
      hAccNot x (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx)))]
  have hI1B : (accPtr ACC_MEM_LO specs 1).toNat + 88 + MktOff.size.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have := hI1.2.1; rwa [hSz1Eq] at this
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hP40 : (AccountView.ownerPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 40 :=
    ptr_add_nat ABI.accOwnerOffset 40 (by omega) h40
  have hP80 : (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 80 :=
    ptr_add_nat ABI.accDataLenOffset 80 (by omega) h80
  have hDP1 : mData.toNat = (accPtr ACC_MEM_LO specs 1).toNat + 88 :=
    ptr_add_nat ABI.accDataOffset 88 (by omega) h88
  have hHdrEq1 : ∀ x : UInt64, (accPtr ACC_MEM_LO specs 1).toNat ≤ x.toNat → x.toNat < mData.toNat → sPost.mem x = sPre.mem x := by
    intro x hLo hHi
    exact hOutsideDM x (Nat.le_trans hI1.1 hLo)
      (slot_hdr_disj_dataPtr (progId := df.percProgId) hB h1 h0 hnd1 hnd0 (by rw [hOr0, hdSz]; decide) hLo hHi)
      (by unfold inSpanNat; exact fun hin => Nat.not_lt_of_ge hin.1 hHi)
  have hC2M := commitTx_writable_at_slot c metas signers sPost hWrt1 h1 rfl hnd1
  let m2 := readChainAcctFromSlot sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty (metas[1]'h1).key).executable
  have hOwn2 : m2.owner = df.percProgId := by
    change readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO specs 1)) = df.percProgId
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hP40]; omega)
        (fun x hx => hHdrEq1 x (by unfold inSpanNat at hx; rw [hP40] at hx; omega) (by unfold inSpanNat at hx; rw [hP40] at hx; omega)),
      hI1.2.2.2.2.1, hOwn1Eq]
  have hDLen2 : (sPost.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset)).toNat = MktOff.size.toNat := by
    have hR := readU64_eq_of_mem_agree (s1 := sPost) (s2 := sPre) (p := accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset)
      (by rw [hP80]; omega)
      (fun x hx => hHdrEq1 x (by unfold inSpanNat at hx; rw [hP80] at hx; omega) (by unfold inSpanNat at hx; rw [hP80] at hx; omega))
    rw [hR, hI1.2.2.2.2.2.2.1, hSz1Eq, UInt64.toNat_ofNat_of_lt' (by decide)]
  have hSz2 : m2.data.size = MktOff.size.toNat := by rw [readChainAcctFromSlot_size, hDLen2]
  have hMag2 : acctMagic m2 = MAGIC_MARKET := by
    unfold acctMagic
    rw [readChainAcctFromSlot_readU32 _ _ _ _ 0 (by rw [hDLen2]; decide) (by rw [hDLen2]; exact hmV.2)]
    rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
    have hNW_M0 : mData.toNat + 4 ≤ 2 ^ 64 := by omega
    have hR0 : sPost.readU32 mData = sMv.readU32 mData :=
      readU32_eq_of_mem_agree hNW_M0 fun x hx =>
        hMvOut x (fun hin => by
          unfold inSpanNat at hx hin
          rw [hM168] at hin; omega)
    have hDisj0 : ∀ (off w : UInt64), 4 ≤ off.toNat → off.toNat + w.toNat ≤ MktOff.size.toNat →
        ∀ x, inSpan mData 4 x → ¬ inSpan (mData + off) w x := fun off w ho hhi x hx hin => by
      have h4n : (4 : UInt64).toNat = 4 := rfl
      unfold inSpan at hx hin
      have hOffNW : (mData + off).toNat = mData.toNat + off.toNat := u64_add_toNat_noWrap (by rw [hMktSz] at hhi; omega)
      rw [hOffNW] at hin; omega
    have hW64_0 : ∀ (st : SvmState) (off v : UInt64), 4 ≤ off.toNat → off.toNat + 8 ≤ MktOff.size.toNat →
        (st.writeU64 (mData + off) v).readU32 mData = st.readU32 mData := fun st off v ho hhi =>
      readU32_eq_of_mem_agree hNW_M0 fun x hx =>
        mem_writeU64_outside_span _ _ x _ (hNW_M off 8 hhi) (hDisj0 off 8 ho hhi x hx)
    rw [hR0, hMv, hW64_0 _ MktOff.maxMoveBps _ (by decide) (by decide),
        hTf, hW64_0 _ MktOff.tradeFeeBps _ (by decide) (by decide),
        hLf, hW64_0 _ MktOff.liqFeeBps _ (by decide) (by decide),
        hMm, hW64_0 _ MktOff.mmBps _ (by decide) (by decide),
        hIm, hW64_0 _ MktOff.imBps _ (by decide) (by decide),
        hMs, hW64_0 _ MktOff.maxStaleness _ (by decide) (by decide),
        hLs, hW64_0 _ MktOff.lastOracleSlot _ (by decide) (by decide)]
    rw [readU32_eq_of_mem_agree hNW_M0 fun x hx =>
          hAccCk2 x (fun h => by have := hmV.1; unfold inSpanNat at hx; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans this hx.1)))]
    rw [hMp, hW64_0 _ MktOff.markPrice _ (by decide) (by decide),
        readU32_eq_of_mem_agree hNW_M0 (fun x hx =>
          hPk2W x (hDisj0 MktOff.oracleAuth 32 (by decide) (by decide) x ⟨hx.1, hx.2⟩)),
        readU32_eq_of_mem_agree hNW_M0 (fun x hx =>
          hPk1W x (hDisj0 MktOff.dex 32 (by decide) (by decide) x ⟨hx.1, hx.2⟩)),
        hMid, hW64_0 _ MktOff.marketId _ (by decide) (by decide),
        hMf2, readU32_eq_of_mem_agree hNW_M0 (fun x hx =>
          mem_writeU16_outside _ _ x _ (hNW_M MktOff.maxFrontBps 2 (by decide)) (hDisj0 MktOff.maxFrontBps 2 (by decide) (by decide) x ⟨hx.1, hx.2⟩)),
        hSt, readU32_eq_of_mem_agree hNW_M0 (fun x hx =>
          mem_writeU8_outside _ _ x _ (hDisj0 MktOff.status 1 (by decide) (by decide) x ⟨hx.1, hx.2⟩)),
        show mData = mData + MktOff.magic from (u64_add_0 mData).symm, readU32_writeU32_same]
  have hPost128 : ∀ (off : UInt64), off.toNat + 8 ≤ 168 → sPost.readU64 (mData + off) = sMv.readU64 (mData + off) := fun off ho =>
    readU64_eq_of_mem_agree (hNW_M off 8 (by have h8n : (8 : UInt64).toNat = 8 := rfl; rw [hMktSz]; omega)) fun x hx =>
      hMvOut x (fun hin => by
        have hO := (hmV.off_noWrap (off := off) (w := 8) (by have h8n : (8 : UInt64).toNat = 8 := rfl; rw [hMktSz]; omega) (by decide)).1
        unfold inSpanNat at hx hin; rw [hM168] at hin; rw [hO] at hx; dsimp only [mData] at hin
        exact Nat.not_lt_of_ge (Nat.add_le_add_left ho _) (Nat.lt_of_le_of_lt hin.1 hx.2))
  have hM2_64 : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
      byteArrayReadU64 m2.data off.toNat = sPost.readU64 (mData + off) := fun off ho => by
    have hSumLt : mData.toNat + off.toNat < 2 ^ 64 := by rw [hMktSz] at ho; omega
    have hM : (mData + off).toNat = mData.toNat + off.toNat := u64_add_toNat_noWrap hSumLt
    have := readChainAcctFromSlot_readU64 sPost (metas[1]'h1).key (accPtr ACC_MEM_LO specs 1)
      (c.acctOrEmpty (metas[1]'h1).key).executable off.toNat (by rw [hDLen2]; exact ho)
      (by rw [hMktSz] at ho; exact by omega)
    simpa [UInt64.ofNat_toNat] using this
  have hDjM : ∀ (st : SvmState) (o1 o2 v : UInt64), o1.toNat + 8 ≤ MktOff.size.toNat → o2.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o1, size := 8 } : FieldSpan).disjoint { off := o2, size := 8 } = true →
      (st.writeU64 (mData + o2) v).readU64 (mData + o1) = st.readU64 (mData + o1) := fun st o1 o2 v h1' h2' hdj =>
    readU64_eq_of_mem_agree (hNW_M o1 8 h1') fun x hx =>
      mem_writeU64_outside_span _ _ x _ (hNW_M o2 8 h2') (spanValid_field_disj hmV h1' h2' hdj hx)
  have hMv2 : acctMktMaxMoveBps m2 = byteArrayReadU64 ix 41 := by
    rw [acctMktMaxMoveBps, hM2_64 MktOff.maxMoveBps (by decide), hPost128 MktOff.maxMoveBps (by decide),
        hMv, SvmState.readU64_writeU64_same]; exact hMvEq
  have hTf2 : acctMktTradeFeeBps m2 = byteArrayReadU64 ix 33 := by
    rw [acctMktTradeFeeBps, hM2_64 MktOff.tradeFeeBps (by decide), hPost128 MktOff.tradeFeeBps (by decide),
        hMv, hDjM _ MktOff.tradeFeeBps MktOff.maxMoveBps _ (by decide) (by decide) (by decide),
        hTf, SvmState.readU64_writeU64_same]; exact hTfEq
  have hLf2 : acctMktLiqFeeBps m2 = byteArrayReadU64 ix 25 := by
    rw [acctMktLiqFeeBps, hM2_64 MktOff.liqFeeBps (by decide), hPost128 MktOff.liqFeeBps (by decide),
        hMv, hDjM _ MktOff.liqFeeBps MktOff.maxMoveBps _ (by decide) (by decide) (by decide),
        hTf, hDjM _ MktOff.liqFeeBps MktOff.tradeFeeBps _ (by decide) (by decide) (by decide),
        hLf, SvmState.readU64_writeU64_same]; exact hLiqEq
  have hMm2 : acctMktMmBps m2 = byteArrayReadU64 ix 17 := by
    rw [acctMktMmBps, hM2_64 MktOff.mmBps (by decide), hPost128 MktOff.mmBps (by decide),
        hMv, hDjM _ MktOff.mmBps MktOff.maxMoveBps _ (by decide) (by decide) (by decide),
        hTf, hDjM _ MktOff.mmBps MktOff.tradeFeeBps _ (by decide) (by decide) (by decide),
        hLf, hDjM _ MktOff.mmBps MktOff.liqFeeBps _ (by decide) (by decide) (by decide),
        hMm, SvmState.readU64_writeU64_same]; exact hMmEq
  have hIm2 : acctMktImBps m2 = byteArrayReadU64 ix 9 := by
    rw [acctMktImBps, hM2_64 MktOff.imBps (by decide), hPost128 MktOff.imBps (by decide),
        hMv, hDjM _ MktOff.imBps MktOff.maxMoveBps _ (by decide) (by decide) (by decide),
        hTf, hDjM _ MktOff.imBps MktOff.tradeFeeBps _ (by decide) (by decide) (by decide),
        hLf, hDjM _ MktOff.imBps MktOff.liqFeeBps _ (by decide) (by decide) (by decide),
        hMm, hDjM _ MktOff.imBps MktOff.mmBps _ (by decide) (by decide) (by decide),
        hIm, SvmState.readU64_writeU64_same]; exact hImEq
  have hRules2 : KeeperTraceAlgebra.ChainMktCreationRules df cPost (metas[1]'h1).key :=
    ⟨m2, hC2M, ⟨hOwn2, hSz2, hMag2⟩, by rw [hMv2, hMm2]; exact by omega,
      by rw [hMm2, hMv2, hIm2]; exact hImGap, by rw [hMv2]; exact hMaxM⟩
  refine ⟨hLen4, hIx81, hMmPos, hMmLtIm, hImLe, hLiqLe, hMaxM, hTfLe, hK5SumLe, h5Sum, hImGap,
    T7T8.issue20_openSpreadCapBps_bounds imBpsN mmBpsN maxMoveBpsN hImGap, fun _ => ⟨m2, hC2M, hRules2,
    congrArg UInt64.toNat hIm2, congrArg UInt64.toNat hMm2, congrArg UInt64.toNat hLf2,
    congrArg UInt64.toNat hTf2, congrArg UInt64.toNat hMv2⟩⟩

private theorem bernoulli_sub_pow (D m : Nat) : ∀ n : Nat, n * m ≤ D → D ^ n * (D - n * m) ≤ D * (D - m) ^ n := by
  intro n; induction n with
  | zero => intro _; simp
  | succ k ih =>
    intro hkm; have hkm' : k * m ≤ D := by rw [Nat.succ_mul] at hkm; omega
    have hQuad : D * (D - (k + 1) * m) ≤ (D - k * m) * (D - m) := by
      have h1 : D * ((k + 1) * m) = k * m * D + D * m := by rw [Nat.succ_mul, Nat.mul_add, Nat.mul_comm D (k * m)]
      have h2 : (D - k * m) * (D - m) = D * D - k * m * D - (D * m - k * m * m) := by rw [Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.sub_mul]
      have := Nat.mul_le_mul_right D hkm'; have := Nat.mul_le_mul_right m hkm'
      have : k * m * D + D * m ≤ D * D := by have := Nat.mul_le_mul_right D hkm; rw [Nat.succ_mul, Nat.add_mul, Nat.mul_comm m D] at this; exact this
      rw [Nat.mul_sub_left_distrib, h1, h2]; omega
    calc D ^ (k + 1) * (D - (k + 1) * m) = D ^ k * (D * (D - (k + 1) * m)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ D ^ k * ((D - k * m) * (D - m)) := Nat.mul_le_mul_left _ hQuad
      _ = (D ^ k * (D - k * m)) * (D - m) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (D * (D - m) ^ k) * (D - m) := Nat.mul_le_mul_right _ (ih hkm')
      _ = D * (D - m) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

private theorem pow5_add_expand (a b : Nat) :
    (a + b) ^ 5 = a ^ 5 + 5 * a ^ 4 * b + 10 * a ^ 3 * (b * b) + 10 * a ^ 2 * (b * b * b) + 5 * a * (b * b * b * b) + b * b * b * b * b := by
  have h2 : (a + b) ^ 2 = a * a + 2 * (a * b) + b * b := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; have : b * a = a * b := Nat.mul_comm b a; omega
  have h3 : (a + b) ^ 3 = a * a * a + 3 * (a * a * b) + 3 * (a * b * b) + b * b * b := by
    rw [Nat.pow_succ, h2, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have : 2 * (a * b) * a = 2 * (a * a * b) := by ac_rfl
    have : 2 * (a * b) * b = 2 * (a * b * b) := by ac_rfl
    have : b * b * a = a * b * b := by ac_rfl
    omega
  have h4 : (a + b) ^ 4 = a * a * a * a + 4 * (a * a * a * b) + 6 * (a * a * b * b) + 4 * (a * b * b * b) + b * b * b * b := by
    rw [Nat.pow_succ, h3, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have : 3 * (a * a * b) * a = 3 * (a * a * a * b) := by ac_rfl
    have : 3 * (a * a * b) * b = 3 * (a * a * b * b) := by ac_rfl
    have : 3 * (a * b * b) * a = 3 * (a * a * b * b) := by ac_rfl
    have : 3 * (a * b * b) * b = 3 * (a * b * b * b) := by ac_rfl
    have : b * b * b * a = a * b * b * b := by ac_rfl
    omega
  rw [Nat.pow_succ, h4, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have hA5 : a * a * a * a * a = a ^ 5 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hA4 : a * a * a * a * b = a ^ 4 * b := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have : 4 * (a * a * a * b) * a = 4 * (a ^ 4 * b) := by rw [← hA4]; ac_rfl
  have : 5 * a ^ 4 * b = 5 * (a ^ 4 * b) := Nat.mul_assoc _ _ _
  have : 4 * (a * a * a * b) * b = 4 * (a ^ 3 * (b * b)) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have : 6 * (a * a * b * b) * a = 6 * (a ^ 3 * (b * b)) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have : 10 * a ^ 3 * (b * b) = 10 * (a ^ 3 * (b * b)) := Nat.mul_assoc _ _ _
  have : 6 * (a * a * b * b) * b = 6 * (a ^ 2 * (b * b * b)) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have : 4 * (a * b * b * b) * a = 4 * (a ^ 2 * (b * b * b)) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have : 10 * a ^ 2 * (b * b * b) = 10 * (a ^ 2 * (b * b * b)) := Nat.mul_assoc _ _ _
  have : 4 * (a * b * b * b) * b = 4 * (a * (b * b * b * b)) := by ac_rfl
  have : b * b * b * b * a = a * (b * b * b * b) := by ac_rfl
  have : 5 * a * (b * b * b * b) = 5 * (a * (b * b * b * b)) := Nat.mul_assoc _ _ _; omega

/-- **Proof A, Rule 7 Part 2 (`proofA_creation_rules_imply_five_move_keeper_window`)**:
    For EVERY market passing `handleCreateMarket`'s margin rules, universal upward & downward
    5-move compounded domination holds and ANY 5 clamped moves + post-jump `liqFee` stay inside `eq₀`. -/
theorem proofA_creation_rules_imply_five_move_keeper_window
    (P : Nat → Nat) (qty m f mmBps eq₀ liqFee : Nat)
    (hmLe : m ≤ 1500) (hfLe : f ≤ mmBps) (hmmLe : mmBps ≤ BPS_DEN.toNat)
    (hK5 : let k5 := 5 * m + (m * m * 12 + 9999) / 10000; k5 + (f + (f * k5 + 9999) / 10000) ≤ mmBps)
    (hStep : ∀ i, MathSpecs.natAbsDiff (P (i + 1)) (P i) ≤ (P i * m) / BPS_DEN.toNat)
    (hMm : (T7T8.ceilDiv (qty * P 0) POS_SCALE.toNat * mmBps) / BPS_DEN.toNat ≤ eq₀)
    (hFee : liqFee ≤ ((qty * P 5) / POS_SCALE.toNat * f) / BPS_DEN.toNat) :
    (BPS_DEN.toNat + m) ^ 5 * (BPS_DEN.toNat + f) ≤ BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat + mmBps) ∧
    BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - mmBps) ≤ (BPS_DEN.toNat - m) ^ 5 * (BPS_DEN.toNat - f) ∧
    let loss₅ := (qty * MathSpecs.natAbsDiff (P 5) (P 0)) / POS_SCALE.toNat
    loss₅ ≤ eq₀ ∧ loss₅ + liqFee ≤ eq₀ := by
  have hDVal : BPS_DEN.toNat = 10000 := rfl; let k5 := 5 * m + (m * m * 12 + 9999) / 10000; let l5 := f + (f * k5 + 9999) / 10000
  have hBpsPos : 0 < BPS_DEN.toNat := by decide
  have hScalePos : 0 < POS_SCALE.toNat := by decide
  have hPowPos : 0 < BPS_DEN.toNat ^ 5 := Nat.pow_pos hBpsPos
  have hPow5Up : (BPS_DEN.toNat + m) ^ 5 ≤ BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat + k5) := by
    have hCeil1 : m * m * 12 ≤ 10000 * ((m * m * 12 + 9999) / 10000) := by omega
    have hM3 : m * m * m ≤ 1500 * (m * m) := by rw [Nat.mul_comm 1500]; exact Nat.mul_le_mul_left _ hmLe
    have hM4 : m * m * m * m ≤ 2250000 * (m * m) := by calc m * m * m * m = (m * m) * (m * m) := by ac_rfl
      _ ≤ (1500 * 1500) * (m * m) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hmLe hmLe)
    have hM5 : m * m * m * m * m ≤ 3375000000 * (m * m) := by calc m * m * m * m * m = (m * m * m) * (m * m) := by ac_rfl
      _ ≤ (1500 * 1500 * 1500) * (m * m) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hmLe hmLe) hmLe)
    have hBound2 : 10 * 10000 ^ 3 * (m * m) + 10 * 10000 ^ 2 * (m * m * m) + 5 * 10000 * (m * m * m * m) + m * m * m * m * m ≤ 12 * 10000 ^ 3 * (m * m) := by
      have := Nat.mul_le_mul_left (10 * 10000 ^ 2) hM3; have := Nat.mul_le_mul_left (5 * 10000) hM4; omega
    have hCeilScaled : 12 * 10000 ^ 3 * (m * m) ≤ 10000 ^ 4 * ((m * m * 12 + 9999) / 10000) := by
      calc 12 * 10000 ^ 3 * (m * m) = 10000 ^ 3 * (m * m * 12) := by ac_rfl
        _ ≤ 10000 ^ 3 * (10000 * ((m * m * 12 + 9999) / 10000)) := Nat.mul_le_mul_left _ hCeil1
        _ = 10000 ^ 4 * ((m * m * 12 + 9999) / 10000) := by rw [← Nat.mul_assoc]
    rw [hDVal, pow5_add_expand 10000 m]; dsimp only [k5]; rw [Nat.mul_add, Nat.mul_add]
    have : (10000 : Nat) ^ 4 * (5 * m) = 5 * 10000 ^ 4 * m := by ac_rfl
    omega
  have hUpPoly : (BPS_DEN.toNat + m) ^ 5 * (BPS_DEN.toNat + f) ≤ BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat + mmBps) := by
    have hCeil2 : f * k5 ≤ 10000 * ((f * k5 + 9999) / 10000) := by omega
    have hProd : (10000 + k5) * (10000 + f) ≤ 10000 * (10000 + mmBps) := by
      have : (10000 + k5) * (10000 + f) = 10000 * 10000 + 10000 * f + k5 * 10000 + k5 * f := by simp only [Nat.add_mul, Nat.mul_add]; omega
      have : 10000 * (10000 + (k5 + l5)) = 10000 * 10000 + 10000 * k5 + 10000 * f + 10000 * ((f * k5 + 9999) / 10000) := by dsimp only [l5]; simp only [Nat.mul_add]; omega
      have := Nat.mul_le_mul_left 10000 (show 10000 + (k5 + l5) ≤ 10000 + mmBps by dsimp only [k5, l5] at hK5 ⊢; omega)
      have : k5 * 10000 = 10000 * k5 := Nat.mul_comm _ _; have : k5 * f = f * k5 := Nat.mul_comm _ _; omega
    calc (BPS_DEN.toNat + m) ^ 5 * (BPS_DEN.toNat + f) ≤ BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat + k5) * (BPS_DEN.toNat + f) := Nat.mul_le_mul_right _ hPow5Up
      _ = BPS_DEN.toNat ^ 4 * ((BPS_DEN.toNat + k5) * (BPS_DEN.toNat + f)) := Nat.mul_assoc _ _ _
      _ ≤ BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat * (BPS_DEN.toNat + mmBps)) := Nat.mul_le_mul_left _ (by rw [hDVal]; exact hProd)
      _ = BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat + mmBps) := by rw [← Nat.mul_assoc, ← Nat.pow_succ]
  have hDnPoly : BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - mmBps) ≤ (BPS_DEN.toNat - m) ^ 5 * (BPS_DEN.toNat - f) := by
    have h5mf : 5 * m + f ≤ mmBps := by dsimp only [k5, l5] at hK5; omega
    have hBern' : BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat - 5 * m) ≤ (BPS_DEN.toNat - m) ^ 5 := by
      apply Nat.le_of_mul_le_mul_left _ hBpsPos
      calc BPS_DEN.toNat * (BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat - 5 * m)) = BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - 5 * m) := by rw [← Nat.mul_assoc, Nat.mul_comm BPS_DEN.toNat (BPS_DEN.toNat ^ 4), ← Nat.pow_succ]
        _ ≤ BPS_DEN.toNat * (BPS_DEN.toNat - m) ^ 5 := bernoulli_sub_pow BPS_DEN.toNat m 5 (by omega)
    have hQuad : BPS_DEN.toNat * (BPS_DEN.toNat - (5 * m + f)) ≤ (BPS_DEN.toNat - 5 * m) * (BPS_DEN.toNat - f) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.sub_mul]
      have := Nat.mul_le_mul_right BPS_DEN.toNat (show 5 * m ≤ BPS_DEN.toNat by omega); have := Nat.mul_le_mul_right f (show 5 * m ≤ BPS_DEN.toNat by omega)
      have : BPS_DEN.toNat * (5 * m + f) = 5 * m * BPS_DEN.toNat + BPS_DEN.toNat * f := by rw [Nat.mul_add, Nat.mul_comm BPS_DEN.toNat (5 * m)]
      omega
    calc BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - mmBps) ≤ BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - (5 * m + f)) := Nat.mul_le_mul_left _ (by omega)
      _ = BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat * (BPS_DEN.toNat - (5 * m + f))) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ BPS_DEN.toNat ^ 4 * ((BPS_DEN.toNat - 5 * m) * (BPS_DEN.toNat - f)) := Nat.mul_le_mul_left _ hQuad
      _ = (BPS_DEN.toNat ^ 4 * (BPS_DEN.toNat - 5 * m)) * (BPS_DEN.toNat - f) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (BPS_DEN.toNat - m) ^ 5 * (BPS_DEN.toNat - f) := Nat.mul_le_mul_right _ hBern'
  refine ⟨hUpPoly, hDnPoly, ?_⟩
  let loss₅ := (qty * MathSpecs.natAbsDiff (P 5) (P 0)) / POS_SCALE.toNat
  let not₀ := T7T8.ceilDiv (qty * P 0) POS_SCALE.toNat
  have hNot0 : qty * P 0 ≤ not₀ * POS_SCALE.toNat := by
    dsimp only [not₀, T7T8.ceilDiv]; unfold MathSpecs.ceilDiv
    cases Nat.eq_zero_or_pos (qty * P 0) with
    | inl hz => simp [hz]
    | inr hp =>
      have hDM := Nat.div_add_mod (qty * P 0 + POS_SCALE.toNat - 1) POS_SCALE.toNat
      have hLt := Nat.mod_lt (qty * P 0 + POS_SCALE.toNat - 1) hScalePos
      have hC : ((qty * P 0 + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * POS_SCALE.toNat =
          POS_SCALE.toNat * ((qty * P 0 + POS_SCALE.toNat - 1) / POS_SCALE.toNat) := Nat.mul_comm _ _
      omega
  have hSumLe : (loss₅ + liqFee) * BPS_DEN.toNat * POS_SCALE.toNat * BPS_DEN.toNat ^ 5 ≤ not₀ * mmBps * POS_SCALE.toNat * BPS_DEN.toNat ^ 5 := by
    have hLossLe : loss₅ * BPS_DEN.toNat * POS_SCALE.toNat ≤ qty * MathSpecs.natAbsDiff (P 5) (P 0) * BPS_DEN.toNat := by
      calc loss₅ * BPS_DEN.toNat * POS_SCALE.toNat = (loss₅ * POS_SCALE.toNat) * BPS_DEN.toNat := by ac_rfl
        _ ≤ (qty * MathSpecs.natAbsDiff (P 5) (P 0)) * BPS_DEN.toNat := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have hFeeLe : liqFee * BPS_DEN.toNat * POS_SCALE.toNat ≤ qty * P 5 * f := by
      calc liqFee * BPS_DEN.toNat * POS_SCALE.toNat ≤ ((qty * P 5) / POS_SCALE.toNat * f) * POS_SCALE.toNat :=
            Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ hFee) (Nat.div_mul_le_self _ _))
        _ = ((qty * P 5) / POS_SCALE.toNat * POS_SCALE.toNat) * f := by ac_rfl
        _ ≤ (qty * P 5) * f := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have hMain : (qty * MathSpecs.natAbsDiff (P 5) (P 0) * BPS_DEN.toNat + qty * P 5 * f) * BPS_DEN.toNat ^ 5 ≤ qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 := by
      by_cases hDir : P 0 ≤ P 5
      · have hDiff : MathSpecs.natAbsDiff (P 5) (P 0) = P 5 - P 0 := by unfold MathSpecs.natAbsDiff; simp [hDir]
        have hUp5 : P 5 * BPS_DEN.toNat ^ 5 ≤ P 0 * (BPS_DEN.toNat + m) ^ 5 := T7T8.oracle_clamp_step_compound P m (fun i => by
          have hi := hStep i; by_cases hge : P (i + 1) ≥ P i
          · have hd : MathSpecs.natAbsDiff (P (i + 1)) (P i) = P (i + 1) - P i := by unfold MathSpecs.natAbsDiff; simp [hge]
            rw [hd] at hi; have h1 := Nat.mul_le_mul_right BPS_DEN.toNat hi; have := Nat.div_mul_le_self (P i * m) BPS_DEN.toNat
            rw [Nat.sub_mul] at h1; rw [Nat.mul_add]; omega
          · have : P (i + 1) ≤ P i := by omega
            have := Nat.mul_le_mul_right BPS_DEN.toNat this; rw [Nat.mul_add]; omega) 5
        have hSub : qty * (P 5 - P 0) * BPS_DEN.toNat + qty * P 5 * f = qty * P 5 * (BPS_DEN.toNat + f) - qty * P 0 * BPS_DEN.toNat := by
          rw [Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.mul_add]; have := Nat.mul_le_mul_right BPS_DEN.toNat (Nat.mul_le_mul_left qty hDir); omega
        rw [hDiff, hSub, Nat.sub_mul]
        have : qty * P 5 * (BPS_DEN.toNat + f) * BPS_DEN.toNat ^ 5 ≤ qty * P 0 * ((BPS_DEN.toNat + m) ^ 5 * (BPS_DEN.toNat + f)) := by
          calc qty * P 5 * (BPS_DEN.toNat + f) * BPS_DEN.toNat ^ 5 = qty * (P 5 * BPS_DEN.toNat ^ 5) * (BPS_DEN.toNat + f) := by ac_rfl
            _ ≤ qty * (P 0 * (BPS_DEN.toNat + m) ^ 5) * (BPS_DEN.toNat + f) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hUp5)
            _ = qty * P 0 * ((BPS_DEN.toNat + m) ^ 5 * (BPS_DEN.toNat + f)) := by ac_rfl
        have := Nat.mul_le_mul_left (qty * P 0) hUpPoly
        have : qty * P 0 * (BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat + mmBps)) = qty * P 0 * BPS_DEN.toNat * BPS_DEN.toNat ^ 5 + qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 := by rw [Nat.mul_add, Nat.mul_add]; ac_rfl
        omega
      · have hLt : P 5 < P 0 := Nat.lt_of_not_ge hDir
        have hDiff : MathSpecs.natAbsDiff (P 5) (P 0) = P 0 - P 5 := by
          unfold MathSpecs.natAbsDiff; by_cases hge : P 5 ≥ P 0
          · omega
          · simp [hge]
        have hDn5 : P 0 * (BPS_DEN.toNat - m) ^ 5 ≤ P 5 * BPS_DEN.toNat ^ 5 := T7T8.oracle_clamp_down_compound P m (fun i => by
          have hi := hStep i; by_cases hle : P (i + 1) ≤ P i
          · have hd : MathSpecs.natAbsDiff (P (i + 1)) (P i) = P i - P (i + 1) := by
              unfold MathSpecs.natAbsDiff; by_cases hge : P (i + 1) ≥ P i
              · simp [hge]; omega
              · simp [hge]
            rw [hd] at hi; have h1 := Nat.mul_le_mul_right BPS_DEN.toNat hi; have := Nat.div_mul_le_self (P i * m) BPS_DEN.toNat
            rw [Nat.sub_mul] at h1; have := Nat.mul_le_mul_right BPS_DEN.toNat hle; rw [Nat.mul_sub_left_distrib]; omega
          · have := Nat.mul_le_mul_right BPS_DEN.toNat (show P i ≤ P (i + 1) by omega)
            have := Nat.mul_le_mul_left (P i) (Nat.sub_le BPS_DEN.toNat m); omega) 5
        have hSub : qty * (P 0 - P 5) * BPS_DEN.toNat + qty * P 5 * f = qty * P 0 * BPS_DEN.toNat - qty * P 5 * (BPS_DEN.toNat - f) := by
          rw [Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.mul_sub_left_distrib]
          have := Nat.mul_le_mul_left (qty * P 5) (show f ≤ BPS_DEN.toNat by omega)
          have := Nat.mul_le_mul_right BPS_DEN.toNat (Nat.mul_le_mul_left qty (Nat.le_of_lt hLt)); omega
        rw [hDiff, hSub, Nat.sub_mul]; have := Nat.mul_le_mul_left (qty * P 0) hDnPoly
        have : qty * P 0 * ((BPS_DEN.toNat - m) ^ 5 * (BPS_DEN.toNat - f)) ≤ qty * P 5 * (BPS_DEN.toNat - f) * BPS_DEN.toNat ^ 5 := by
          calc qty * P 0 * ((BPS_DEN.toNat - m) ^ 5 * (BPS_DEN.toNat - f)) = qty * (P 0 * (BPS_DEN.toNat - m) ^ 5) * (BPS_DEN.toNat - f) := by ac_rfl
            _ ≤ qty * (P 5 * BPS_DEN.toNat ^ 5) * (BPS_DEN.toNat - f) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hDn5)
            _ = qty * P 5 * (BPS_DEN.toNat - f) * BPS_DEN.toNat ^ 5 := by ac_rfl
        have : qty * P 0 * (BPS_DEN.toNat ^ 5 * (BPS_DEN.toNat - mmBps)) = qty * P 0 * BPS_DEN.toNat * BPS_DEN.toNat ^ 5 - qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; ac_rfl
        have : qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 ≤ qty * P 0 * BPS_DEN.toNat * BPS_DEN.toNat ^ 5 := by
          calc qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 = qty * P 0 * BPS_DEN.toNat ^ 5 * mmBps := by ac_rfl
            _ ≤ qty * P 0 * BPS_DEN.toNat ^ 5 * BPS_DEN.toNat := Nat.mul_le_mul_left _ hmmLe
            _ = qty * P 0 * BPS_DEN.toNat * BPS_DEN.toNat ^ 5 := by ac_rfl
        omega
    calc (loss₅ + liqFee) * BPS_DEN.toNat * POS_SCALE.toNat * BPS_DEN.toNat ^ 5
        = (loss₅ * BPS_DEN.toNat * POS_SCALE.toNat + liqFee * BPS_DEN.toNat * POS_SCALE.toNat) * BPS_DEN.toNat ^ 5 := by rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
      _ ≤ (qty * MathSpecs.natAbsDiff (P 5) (P 0) * BPS_DEN.toNat + qty * P 5 * f) * BPS_DEN.toNat ^ 5 := Nat.mul_le_mul_right _ (Nat.add_le_add hLossLe hFeeLe)
      _ ≤ qty * P 0 * mmBps * BPS_DEN.toNat ^ 5 := hMain
      _ ≤ not₀ * POS_SCALE.toNat * mmBps * BPS_DEN.toNat ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hNot0)
      _ = not₀ * mmBps * POS_SCALE.toNat * BPS_DEN.toNat ^ 5 := by ac_rfl
  have hMulBps : (loss₅ + liqFee) * BPS_DEN.toNat ≤ not₀ * mmBps := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hScalePos hPowPos)
    calc (loss₅ + liqFee) * BPS_DEN.toNat * (POS_SCALE.toNat * BPS_DEN.toNat ^ 5)
        = (loss₅ + liqFee) * BPS_DEN.toNat * POS_SCALE.toNat * BPS_DEN.toNat ^ 5 := by ac_rfl
      _ ≤ not₀ * mmBps * POS_SCALE.toNat * BPS_DEN.toNat ^ 5 := hSumLe
      _ = (not₀ * mmBps) * (POS_SCALE.toNat * BPS_DEN.toNat ^ 5) := by ac_rfl
  have hFinal : loss₅ + liqFee ≤ eq₀ :=
    Nat.le_trans ((Nat.le_div_iff_mul_le hBpsPos).mpr hMulBps) hMm
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) hFinal, hFinal⟩

/-! ## Section 7: Unified Non-Vacuous Proof A Rulebook Bundle (`proofA_exact_rules_bundle`) -/

/-- **Unified Non-Vacuous Proof A Rulebook Bundle (`proofA_exact_rules_bundle`)**:
    ZERO vacuous clauses, ZERO unconstrained existentials. Conjoins ALL seven Proof A rules
    directly at the compiled Solana instruction / `commitTx c …` chain level:
    1. **Rule 1 (`Op 4` Oracle Direction + External Funding Cap)** (`proofA_op4_oracle_direction_chain_exact`),
    2. **Rules 2 & 3 (`Op 12` Exact Trigger, Non-Vacuous Contrapositive & Flat Fee)**
       (`proofA_op12_chain_exact_trigger_and_flat_fee` & `proofA_op12_chain_healthy_cannot_liquidate`),
    3. **Rule 4 (`Op 11` & `Op 23` User Limit Price + Cut 9a `openCapBps = imBps - mmBps`)**
       (`proofA_op11_op23_user_limit_price_exact`),
    4. **Rule 5 (`settleAndRefreshLeg` & `Op 10` Exact Gain Credited at `K_SCALE`)**
       (`proofA_settle_exact_gain_credited_k_scale` & `proofA_op10_refreshLeg_exact_gain_chain`),
    5. **Rule 6 (`Op 10` Full 1:1 Payout + Automatic `ChainPnlSolvent` Pot-Cover Discharge)**
       (`proofA_healthy_market_full_pot_pays_exact_claim` & `proofA_active_flat_market_full_payout_from_pnlSolvent`),
    6. **Rule 7 (`Op 2` Margin Rules & Compounded 5-Move Keeper Window)**
       (`proofA_op2_createMarket_exports_margin_rules` & `proofA_creation_rules_imply_five_move_keeper_window`). -/
theorem proofA_exact_rules_bundle :
    -- Rule 1: `Op 4` Oracle Direction + External Funding Cap (`proofA_op4_oracle_direction_chain_exact`)
    (∀ (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (sPost : SvmState),
      AgaveTxBounds c metas signers ix →
      Program.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost →
      let cPost := commitTx c metas signers sPost
      let newPrice := byteArrayReadU64 ix 1
      let fundSign := byteArrayRead ix 9
      let fundE6   := byteArrayReadU64 ix 10
      2 ≤ metas.length ∧ 18 ≤ ix.size ∧
      ∀ (h0 : 0 < metas.length) (h1 : 1 < metas.length),
        ∃ (m1 m2 : ChainAcct),
          c.accts (metas[0]'h0).key = some m1 ∧ cPost.accts (metas[0]'h0).key = some m2 ∧
        isLiveMktAcct df.percProgId m1 ∧ isLiveMktAcct df.percProgId m2 ∧
        (metas[1]'h1).key ∈ signers ∧ (metas[1]'h1).key = acctMktOracleAuth m1 ∧
        0 < newPrice.toNat ∧ newPrice.toNat ≤ MAX_PRICE.toNat ∧
        acctMktStatus m1 = STATUS_ACTIVE ∧ (acctMktLastOracleSlot m1).toNat < c.slot.toNat ∧
        acctMktMarkPrice m2 = newPrice ∧ acctMktLastOracleSlot m2 = c.slot ∧
        ((acctMktOiLong m1 = 0 ∧ acctMktOiShort m1 = 0 ∧
          acctMktRawBasisLong m1 = 0 ∧ acctMktRawBasisShort m1 = 0) →
          fundSign = 0 ∧ fundE6 = 0) ∧
        ((0 < (acctMktOiLong m1).toNat ∨ 0 < (acctMktOiShort m1).toNat ∨
          0 < (acctMktRawBasisLong m1).toNat ∨ 0 < (acctMktRawBasisShort m1).toNat) →
          let oldPrice := acctMktMarkPrice m1; let lastSlot := acctMktLastOracleSlot m1
          let rawMaxMove := acctMktMaxMoveBps m1
          let effMaxMove := if c.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
          let maxAllowed := mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat
          let diff := natAbsDiff newPrice.toNat oldPrice.toNat
          let oiL := (acctMktOiLong m1).toNat; let oiS := (acctMktOiShort m1).toNat
          let rL := (acctMktRawBasisLong m1).toNat; let rS := (acctMktRawBasisShort m1).toNat
          let adlL := (acctMktAdlLong m1).toNat; let adlS := (acctMktAdlShort m1).toNat
          let kL := (acctMktKLong m1).toNat; let kS := (acctMktKShort m1).toNat
          let kL' := (acctMktKLong m2).toNat; let kS' := (acctMktKShort m2).toNat
          let pGainL := if oldPrice.toNat < newPrice.toNat then T5.oracleWinDelta adlL diff else 0
          let pLossL := if newPrice.toNat < oldPrice.toNat then T5.oracleLoseDelta oiL rL diff else 0
          let pGainS := if newPrice.toNat < oldPrice.toNat then T5.oracleWinDelta adlS diff else 0
          let pLossS := if oldPrice.toNat < newPrice.toNat then T5.oracleLoseDelta oiS rS diff else 0
          let fGainL := if 0 < fundE6.toNat ∧ fundSign ≠ 0 then T5.oracleWinDelta adlL fundE6.toNat else 0
          let fLossL := if 0 < fundE6.toNat ∧ fundSign = 0 then T5.oracleLoseDelta oiL rL fundE6.toNat else 0
          let fGainS := if 0 < fundE6.toNat ∧ fundSign = 0 then T5.oracleWinDelta adlS fundE6.toNat else 0
          let fLossS := if 0 < fundE6.toNat ∧ fundSign ≠ 0 then T5.oracleLoseDelta oiS rS fundE6.toNat else 0
          diff + fundE6.toNat ≤ maxAllowed ∧
          kL' + pLossL + fLossL = kL + pGainL + fGainL ∧ kS' + pLossS + fLossS = kS + pGainS + fGainS ∧
          (fundE6 = 0 → oldPrice.toNat ≤ newPrice.toNat →
            kL ≤ kL' ∧ kL' = kL + T5.oracleWinDelta adlL (newPrice.toNat - oldPrice.toNat) ∧
            kS' ≤ kS ∧ kS' + T5.oracleLoseDelta oiS rS (newPrice.toNat - oldPrice.toNat) = kS) ∧
          (fundE6 = 0 → newPrice.toNat ≤ oldPrice.toNat →
            kL' ≤ kL ∧ kL' + T5.oracleLoseDelta oiL rL (oldPrice.toNat - newPrice.toNat) = kL ∧
            kS ≤ kS' ∧ kS' = kS + T5.oracleWinDelta adlS (oldPrice.toNat - newPrice.toNat)) ∧
          (0 < fundE6.toNat → newPrice = oldPrice →
            (fundSign = 0 → kL' ≤ kL ∧ kL' + T5.oracleLoseDelta oiL rL fundE6.toNat = kL ∧ kS ≤ kS' ∧ kS' = kS + T5.oracleWinDelta adlS fundE6.toNat) ∧
            (fundSign ≠ 0 → kS' ≤ kS ∧ kS' + T5.oracleLoseDelta oiS rS fundE6.toNat = kS ∧ kL ≤ kL' ∧ kL' = kL + T5.oracleWinDelta adlL fundE6.toNat)) ∧
          (acctMktFundingCfg m1 = 0 → fundSign = 0 ∧ fundE6 = 0 ∧ diff ≤ maxAllowed) ∧
          (acctMktFundingCfg m1 ≠ 0 →
            let maxFundBps := ((acctMktFundingCfg m1 >>> 32) &&& 0xFFFF).toNat
            let dtCap := min (c.slot.toNat - lastSlot.toNat) (SLOTS_PER_8H.toNat * 10)
            fundSign.toNat ≤ 1 ∧ fundE6.toNat ≤ maxAllowed - diff ∧
            fundE6.toNat ≤ (oldPrice.toNat * maxFundBps * dtCap) / (BPS_DEN.toNat * SLOTS_PER_8H.toNat)))) ∧
    -- Rules 2 & 3: `Op 12` Exact Liquidation Trigger, Non-Vacuous Contrapositive & Flat Fee (`proofA_op12_chain_*`)
    (∀ (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (sPost : SvmState),
      AgaveTxBounds c metas signers ix →
      Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost →
      let mode : UInt8 := if 2 ≤ ix.size then byteArrayRead ix 1 else 0
      let reqQty : UInt64 := if 10 ≤ ix.size then byteArrayReadU64 ix 2 else 0
      let cPost := commitTx c metas signers sPost
      7 ≤ metas.length ∧ (mode = 0 ∨ mode = 1) ∧
      ∀ (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
        (h3 : 3 < metas.length) (h5 : 5 < metas.length),
        (metas[0]'h0).key ≠ (metas[1]'h1).key ∧
        (metas[0]'h0).key ≠ (metas[2]'h2).key ∧
        (metas[1]'h1).key ≠ (metas[2]'h2).key ∧
        (metas[3]'h3).key ≠ (metas[5]'h5).key ∧
        ∃ (dAcct1 mAcct1 vAcct1 vAcct2 : ChainAcct) (slotIdx : Nat)
          (curSlot : UInt64) (sClk sSet : SvmState)
          (shortfall freeCap legLock legMm posPnl rawClose liqFee : UInt64),
          let specs := txAccSpecs c metas signers
          let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
          let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
          let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
          let lp := Program.legPtrAt fData (UInt64.ofNat slotIdx)
          c.accts (metas[0]'h0).key = some dAcct1 ∧ c.accts (metas[1]'h1).key = some mAcct1 ∧
          c.accts (metas[2]'h2).key = some vAcct1 ∧ cPost.accts (metas[2]'h2).key = some vAcct2 ∧
          isLiveDexAcct df.percProgId dAcct1 ∧ isLiveMktAcct df.percProgId mAcct1 ∧ isLivePflAcct df.percProgId vAcct1 ∧
          acctMktDex mAcct1 = (metas[0]'h0).key ∧ acctPflDex vAcct1 = (metas[0]'h0).key ∧
          acctMktStatus mAcct1 = STATUS_ACTIVE ∧ slotIdx < MAX_LEGS.toNat ∧
          acctLegActive vAcct1 slotIdx ≠ 0 ∧ acctLegMarket vAcct1 slotIdx = (metas[1]'h1).key ∧
          acctLegMarketId vAcct1 slotIdx = acctMktMarketId mAcct1 ∧
          acctLegSide vAcct1 slotIdx ≠ SIDE_FLAT ∧ 0 < (acctLegRawBasis vAcct1 slotIdx).toNat ∧
          StackRoom sClk 56 ∧
          (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
          Program.settleAndRefreshLeg dData mData fData (UInt64.ofNat slotIdx) curSlot (mode == 0) sClk = .ok shortfall sSet ∧
          freeCap = sSet.readU64 (fData + PflOff.capital) ∧ legLock = sSet.readU64 (lp + LegOff.lockedMm) ∧
          legMm = sSet.readU64 (lp + LegOff.cachedMm) ∧ posPnl = sSet.readU64 (lp + LegOff.posPnl) ∧
          (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
          (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat < legMm.toNat) ∧
          (mode = 0 → 0 < shortfall.toNat) ∧ (mode = 1 → shortfall = 0) ∧
          rawClose.toNat =
            (if 0 < shortfall.toNat ∨ (freeCap.toNat = 0 ∧ legLock.toNat = 0) ∨
                reqQty.toNat = 0 ∨ (acctLegRawBasis vAcct1 slotIdx).toNat ≤ reqQty.toNat
             then (acctLegRawBasis vAcct1 slotIdx).toNat else reqQty.toNat) ∧
          0 < rawClose.toNat ∧ rawClose.toNat ≤ (acctLegRawBasis vAcct1 slotIdx).toNat ∧
          (let side := acctLegSide vAcct1 slotIdx
           let adlSide := if side == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1
           let closeEff := floorMulDiv rawClose.toNat adlSide.toNat ADL_ONE.toNat
           let effNotional := ceilMulDiv closeEff (acctMktMarkPrice mAcct1).toNat POS_SCALE.toNat
           let maxFee := floorMulDiv effNotional (acctMktLiqFeeBps mAcct1).toNat BPS_DEN.toNat
           liqFee.toNat = min maxFee (freeCap.toNat + legLock.toNat)) ∧
          acctPflTotalCap vAcct2 + liqFee.toNat =
            (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
          (acctLegRawBasis vAcct2 slotIdx).toNat =
            (if rawClose.toNat = (acctLegRawBasis vAcct1 slotIdx).toNat then 0
             else (acctLegRawBasis vAcct1 slotIdx).toNat - rawClose.toNat) ∧
          (0 < liqFee.toNat →
            ∃ lt1 vp1 lt2 vp2 : ChainAcct,
              c.accts (metas[3]'h3).key = some lt1 ∧ c.accts (metas[5]'h5).key = some vp1 ∧
              cPost.accts (metas[3]'h3).key = some lt2 ∧ cPost.accts (metas[5]'h5).key = some vp2 ∧
              lt1.owner = splTokenProgId ∧ vp1.owner = splTokenProgId ∧
              lt1.data.size = SPL_TOKEN_SIZE.toNat ∧ vp1.data.size = SPL_TOKEN_SIZE.toNat ∧
              (byteArrayReadU64 lt2.data 64).toNat = (byteArrayReadU64 lt1.data 64).toNat + liqFee.toNat ∧
              (byteArrayReadU64 vp2.data 64).toNat + liqFee.toNat = (byteArrayReadU64 vp1.data 64).toNat) ∧
          (mode = 0 →
            ∃ dAcct2 : ChainAcct,
              cPost.accts (metas[0]'h0).key = some dAcct2 ∧
              (acctDexTotalCapital dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.totalCapital)).toNat ∧
              (acctDexVaultBalance dAcct2).toNat + liqFee.toNat = (sSet.readU64 (dData + DexOff.vaultBalance)).toNat)) ∧
    (∀ (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (sPost : SvmState),
      AgaveTxBounds c metas signers ix →
      Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost →
      ∀ (h1 : 1 < metas.length) (h2 : 2 < metas.length) (mAcct1 vAcct1 : ChainAcct),
      c.accts (metas[1]'h1).key = some mAcct1 → c.accts (metas[2]'h2).key = some vAcct1 →
      (∀ slotIdx : Nat, slotIdx < MAX_LEGS.toNat →
        acctLegActive vAcct1 slotIdx ≠ 0 → acctLegMarket vAcct1 slotIdx = (metas[1]'h1).key →
        acctLegMarketId vAcct1 slotIdx = acctMktMarketId mAcct1 →
        acctLegSide vAcct1 slotIdx ≠ SIDE_FLAT → 0 < (acctLegRawBasis vAcct1 slotIdx).toNat →
        let side := acctLegSide vAcct1 slotIdx
        let rawB := (acctLegRawBasis vAcct1 slotIdx).toNat
        let adlSide := if side == SIDE_LONG then acctMktAdlLong mAcct1 else acctMktAdlShort mAcct1
        let effQty := floorMulDiv rawB adlSide.toNat ADL_ONE.toNat
        let mmReq := marginWithFloorActiveNat side rawB effQty
          (acctMktMarkPrice mAcct1).toNat (acctMktMmBps mAcct1).toNat (acctMktMinMm mAcct1).toNat
        let loss := acctLegSettleLoss mAcct1 vAcct1 slotIdx
        let preAvail := (acctPflCapital vAcct1).toNat + (acctLegLockedMm vAcct1 slotIdx).toNat + (acctLegPosPnl vAcct1 slotIdx).toNat
        loss ≤ preAvail ∧ mmReq ≤ preAvail - loss) → False) ∧
    -- Rule 4: `Op 11` & `Op 23` User Limit Price + Cut 9a (`proofA_op11_op23_user_limit_price_exact`)
    ((∀ imBps mmBps maxMoveBps : Nat, mmBps + maxMoveBps ≤ imBps →
        let cap := imBps - mmBps; maxMoveBps ≤ cap ∧ mmBps + cap ≤ imBps) ∧
     (∀ (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState),
        AgaveTxBounds c metas signers ix →
        Program.handleTrade ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost →
        6 ≤ metas.length ∧ 10 ≤ ix.size ∧
        let mode := byteArrayRead ix 1; let qty := byteArrayReadU64 ix 2
        let execPrice := if 18 ≤ ix.size then byteArrayReadU64 ix 10 else 0
        0 < qty.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧ (mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4) ∧
        ∀ (_h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
          (h3 : 3 < metas.length) (h4 : 4 < metas.length) (h5 : 5 < metas.length),
          (metas[2]'h2).key ≠ (metas[4]'h4).key ∧ (metas[3]'h3).key ∈ signers ∧ (metas[5]'h5).key ∈ signers ∧
          ∃ mAcct1 mAcct2 : ChainAcct,
            c.accts (metas[1]'h1).key = some mAcct1 ∧ (commitTx c metas signers sPost).accts (metas[1]'h1).key = some mAcct2 ∧
            isLiveMktAcct df.percProgId mAcct1 ∧ isLiveMktAcct df.percProgId mAcct2 ∧
            acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧ acctMktImBps mAcct2 = acctMktImBps mAcct1 ∧
            acctMktMmBps mAcct2 = acctMktMmBps mAcct1 ∧ acctMktMaxMoveBps mAcct2 = acctMktMaxMoveBps mAcct1 ∧
            ((acctMktMmBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
              (acctMktOpenSpreadCapBps mAcct1).toNat = (acctMktImBps mAcct1).toNat - (acctMktMmBps mAcct1).toNat ∧
              ((acctMktMmBps mAcct1).toNat + (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
                (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktOpenSpreadCapBps mAcct1).toNat ∧
                (acctMktMmBps mAcct1).toNat + (acctMktOpenSpreadCapBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat)) ∧
            ((mode = 0 ∨ mode = 2 ∨ mode = 3) → execPrice.toNat ≠ 0 →
              natAbsDiff execPrice.toNat (acctMktMarkPrice mAcct1).toNat ≤
                mulDivNat (acctMktMarkPrice mAcct1).toNat (acctMktOpenSpreadCapBps mAcct1).toNat BPS_DEN.toNat)) ∧
     (∀ (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
        (hCpi : VerifyCpiHandler) (sPost : SvmState),
        CpiPolicyAgave df.percProgId hCpi → AgaveTxBounds c metas signers ix →
        Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost →
        let k := (byteArrayRead ix 1).toNat
        1 ≤ k ∧ k ≤ MAX_LEGS.toNat ∧ 6 + k ≤ metas.length ∧ 2 + k * 18 ≤ ix.size ∧
        ∀ (i : Nat) (_hiK : i < k) (hSlot : 6 + i < metas.length) (hMcSlot : 5 < metas.length),
          let mode := byteArrayRead ix (2 + i * 18); let takerIsLong := byteArrayRead ix (2 + i * 18 + 1)
          let maxQty := byteArrayReadU64 ix (2 + i * 18 + 2); let limitPrice := byteArrayReadU64 ix (2 + i * 18 + 10)
          let takerBuys := (mode ≠ 1 ∧ takerIsLong ≠ 0) ∨ (mode = 1 ∧ takerIsLong = 0)
          let mcData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
          let execPrice := sPost.readU64 (mcData + UInt64.ofNat (16 + i * 16))
          let fillQty := sPost.readU64 (mcData + UInt64.ofNat (16 + i * 16 + 8))
          (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ 0 < maxQty.toNat ∧
          0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧ 0 < fillQty.toNat ∧ fillQty.toNat ≤ maxQty.toNat ∧
          (0 < limitPrice.toNat → (takerBuys → execPrice.toNat ≤ limitPrice.toNat) ∧ (¬ takerBuys → limitPrice.toNat ≤ execPrice.toNat)) ∧
          ∃ (mcAcct2 mAcct1 mAcct2 : ChainAcct),
            (commitTx c metas signers sPost).accts (metas[5]'hMcSlot).key = some mcAcct2 ∧
            (16 + (i + 1) * 16 ≤ mcAcct2.data.size →
              byteArrayReadU64 mcAcct2.data (16 + i * 16) = execPrice ∧
              byteArrayReadU64 mcAcct2.data (16 + i * 16 + 8) = fillQty) ∧
            c.accts (metas[6 + i]'hSlot).key = some mAcct1 ∧
            (commitTx c metas signers sPost).accts (metas[6 + i]'hSlot).key = some mAcct2 ∧
            isLiveMktAcct df.percProgId mAcct1 ∧ isLiveMktAcct df.percProgId mAcct2 ∧
            acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧ acctMktImBps mAcct2 = acctMktImBps mAcct1 ∧
            acctMktMmBps mAcct2 = acctMktMmBps mAcct1 ∧ acctMktMaxMoveBps mAcct2 = acctMktMaxMoveBps mAcct1 ∧
            ((acctMktMmBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
              (acctMktOpenSpreadCapBps mAcct1).toNat = (acctMktImBps mAcct1).toNat - (acctMktMmBps mAcct1).toNat ∧
              ((acctMktMmBps mAcct1).toNat + (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat →
                (acctMktMaxMoveBps mAcct1).toNat ≤ (acctMktOpenSpreadCapBps mAcct1).toNat ∧
                (acctMktMmBps mAcct1).toNat + (acctMktOpenSpreadCapBps mAcct1).toNat ≤ (acctMktImBps mAcct1).toNat)) ∧
            ((mode = 0 ∨ limitPrice = 0) →
              natAbsDiff execPrice.toNat (acctMktMarkPrice mAcct1).toNat ≤
                mulDivNat (acctMktMarkPrice mAcct1).toNat (acctMktOpenSpreadCapBps mAcct1).toNat BPS_DEN.toNat))) ∧
    -- Rule 5: `settleAndRefreshLeg` & `Op 10` Exact Gain Credited (`proofA_settle_exact_gain_credited_k_scale` & `proofA_op10_refreshLeg_exact_gain_chain`)
    (∀ (dData mData fData slotIdx curSlot sf : UInt64) (allowBankrupt : Bool) (s s' : SvmState),
      DexPtrValid dData → MktPtrValid mData → PflPtrValid fData → slotIdx.toNat < MAX_LEGS.toNat →
      spansDisjoint dData DexOff.size mData MktOff.size → spansDisjoint dData DexOff.size fData PflOff.size →
      spansDisjoint mData MktOff.size fData PflOff.size → StackRoom s 56 →
      Program.settleAndRefreshLeg dData mData fData slotIdx curSlot allowBankrupt s = .ok sf s' →
      let lp := Program.legPtrAt fData slotIdx; let side := s.readU8 (lp + LegOff.side)
      let rawB := s.readU64 (lp + LegOff.rawBasis); let entryK := s.readU64 (lp + LegOff.entryK)
      let kSide := s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
      let posPnl0 := (s.readU64 (lp + LegOff.posPnl)).toNat; let curTot := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
      let rPool := (s.readU64 (mData + MktOff.realizedPool)).toNat; let dK := kSide.toNat - entryK.toNat
      let exactGain := floorMulDiv rawB.toNat dK (POS_SCALE.toNat * K_SCALE.toNat)
      let realized := ((s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat) -
                      ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat)
      (side ≠ SIDE_FLAT → 0 < rawB.toNat → entryK.toNat < kSide.toNat →
        posPnl0 + exactGain < 2 ^ 64 → curTot + exactGain < 2 ^ 64 →
        sf = 0 ∧ s'.readU64 (lp + LegOff.entryK) = kSide ∧
        (s'.readU64 (lp + LegOff.posPnl)).toNat + realized = posPnl0 + exactGain ∧
        (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + realized = curTot + exactGain ∧
        (∃ (posPnlMid : UInt64) (sMid : SvmState),
          posPnlMid.toNat = posPnl0 + exactGain ∧ (sMid.readU64 (mData + MktOff.totalPosPnl)).toNat = curTot + exactGain ∧
          (do let posPnl2 ← Program.realizeWinnerPnl dData mData fData posPnlMid
              storeU64 lp LegOff.posPnl posPnl2; Program.syncLegMargins mData fData slotIdx curSlot; return (0 : UInt64)) sMid = .ok sf s') ∧
        (s.readU8 (mData + MktOff.status) ≠ STATUS_ACTIVE →
          realized = 0 ∧ (s'.readU64 (lp + LegOff.posPnl)).toNat = posPnl0 + exactGain ∧
          (s'.readU64 (mData + MktOff.totalPosPnl)).toNat = curTot + exactGain) ∧
        (s.readU8 (mData + MktOff.status) = STATUS_ACTIVE → posPnl0 ≤ curTot → curTot + exactGain ≤ rPool →
          (s'.readU64 (lp + LegOff.posPnl)).toNat = 0 ∧ realized = posPnl0 + exactGain ∧
          (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + (posPnl0 + exactGain) = curTot + exactGain) ∧
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
          (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat) ∧
      (entryK.toNat < kSide.toNat →
        exactGain * (POS_SCALE.toNat * K_SCALE.toNat) ≤ rawB.toNat * dK ∧
        rawB.toNat * dK < (exactGain + 1) * (POS_SCALE.toNat * K_SCALE.toNat))) ∧
    (∀ (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState),
      AgaveTxBounds c metas signers ix →
      Program.handleRefreshLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost →
      let optFlag : UInt8 := if 2 ≤ ix.size then byteArrayRead ix 1 else 0; let cPost := commitTx c metas signers sPost
      3 ≤ metas.length ∧ (optFlag = 0 ∨ optFlag = 2) ∧
      ∀ (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length),
        ∃ (dAcct1 mAcct1 pAcct1 mAcct2 pAcct2 : ChainAcct) (slotIdx : Nat),
          (metas[0]'h0).key ≠ (metas[1]'h1).key ∧ (metas[0]'h0).key ≠ (metas[2]'h2).key ∧ (metas[1]'h1).key ≠ (metas[2]'h2).key ∧
        c.accts (metas[0]'h0).key = some dAcct1 ∧ c.accts (metas[1]'h1).key = some mAcct1 ∧ c.accts (metas[2]'h2).key = some pAcct1 ∧
        cPost.accts (metas[1]'h1).key = some mAcct2 ∧ cPost.accts (metas[2]'h2).key = some pAcct2 ∧
        isLiveDexAcct df.percProgId dAcct1 ∧ isLiveMktAcct df.percProgId mAcct1 ∧ isLivePflAcct df.percProgId pAcct1 ∧
        acctMktDex mAcct1 = (metas[0]'h0).key ∧ acctPflDex pAcct1 = (metas[0]'h0).key ∧
        ((metas[0]'h0).key = df.dexKey →
        ((acctMktStatus mAcct1 = STATUS_ACTIVE ∨ acctMktStatus mAcct1 = STATUS_WINDDOWN) ∧
         slotIdx < MAX_LEGS.toNat ∧ acctLegActive pAcct1 slotIdx ≠ 0 ∧ acctLegMarket pAcct1 slotIdx = (metas[1]'h1).key ∧
         (optFlag = 0 → isLiveMktAcct df.percProgId mAcct2 ∧ isLivePflAcct df.percProgId pAcct2 ∧
           let side := acctLegSide pAcct1 slotIdx; let rawB := (acctLegRawBasis pAcct1 slotIdx).toNat
           let entryK := (acctLegEntryK pAcct1 slotIdx).toNat
           let kSide := (if side == SIDE_LONG then acctMktKLong mAcct1 else acctMktKShort mAcct1).toNat
           let posPnl0 := (acctLegPosPnl pAcct1 slotIdx).toNat; let curTot := (acctMktTotalPosPnl mAcct1).toNat
           let rPool := (acctMktRealizedPool mAcct1).toNat
           let exactGain := floorMulDiv rawB (kSide - entryK) (POS_SCALE.toNat * K_SCALE.toNat)
           let realized := acctPflTotalCap pAcct2 - acctPflTotalCap pAcct1
           side ≠ SIDE_FLAT → 0 < rawB → entryK < kSide → posPnl0 + exactGain < 2 ^ 64 → curTot + exactGain < 2 ^ 64 →
           acctPflTotalCap pAcct1 ≤ acctPflTotalCap pAcct2 ∧
           acctLegEntryK pAcct2 slotIdx = (if side == SIDE_LONG then acctMktKLong mAcct1 else acctMktKShort mAcct1) ∧
           (acctLegPosPnl pAcct2 slotIdx).toNat + realized = posPnl0 + exactGain ∧
           (acctMktTotalPosPnl mAcct2).toNat + realized = curTot + exactGain ∧
           (acctMktStatus mAcct1 ≠ STATUS_ACTIVE →
             realized = 0 ∧ (acctLegPosPnl pAcct2 slotIdx).toNat = posPnl0 + exactGain ∧
             (acctMktTotalPosPnl mAcct2).toNat = curTot + exactGain) ∧
           (acctMktStatus mAcct1 = STATUS_ACTIVE → posPnl0 ≤ curTot → curTot + exactGain ≤ rPool →
             (acctLegPosPnl pAcct2 slotIdx).toNat = 0 ∧ realized = posPnl0 + exactGain ∧
             (acctMktTotalPosPnl mAcct2).toNat + (posPnl0 + exactGain) = curTot + exactGain))))) ∧
    -- Rule 6: Full 1:1 Payout + Automatic `ChainPnlSolvent` Pot-Cover Discharge (`proofA_active_flat_market_full_payout_from_pnlSolvent`)
    (∀ (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (sPost : SvmState) (pflKeys : List Pubkey),
      AgaveTxBounds c metas signers ix → (if 2 ≤ ix.size then byteArrayRead ix 1 else 0) = 0 →
      Program.handleRefreshLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost →
      let cPost := commitTx c metas signers sPost
      3 ≤ metas.length ∧
      ∀ (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length),
        ∃ (dAcct1 mAcct1 pAcct1 mAcct2 pAcct2 : ChainAcct) (slotIdx : Nat),
          c.accts (metas[0]'h0).key = some dAcct1 ∧ c.accts (metas[1]'h1).key = some mAcct1 ∧ c.accts (metas[2]'h2).key = some pAcct1 ∧
        cPost.accts (metas[1]'h1).key = some mAcct2 ∧ cPost.accts (metas[2]'h2).key = some pAcct2 ∧
        isLiveDexAcct df.percProgId dAcct1 ∧ isLiveMktAcct df.percProgId mAcct1 ∧ isLivePflAcct df.percProgId pAcct1 ∧
        acctMktDex mAcct1 = (metas[0]'h0).key ∧ acctPflDex pAcct1 = (metas[0]'h0).key ∧
        slotIdx < MAX_LEGS.toNat ∧ acctLegActive pAcct1 slotIdx ≠ 0 ∧ acctLegMarket pAcct1 slotIdx = (metas[1]'h1).key ∧
        ((metas[0]'h0).key = df.dexKey →
         ChainPnlSolvent.ChainMktPnlSolventInv df c (metas[1]'h1).key pflKeys → ChainMktPotMutex df.percProgId mAcct1 →
         acctMktStatus mAcct1 = STATUS_ACTIVE → acctMktRawBasisLong mAcct1 = 0 → acctMktRawBasisShort mAcct1 = 0 →
         (acctLegSide pAcct1 slotIdx = SIDE_FLAT ∨ acctLegSide pAcct1 slotIdx = SIDE_LONG ∨ acctLegSide pAcct1 slotIdx = SIDE_SHORT) →
         (0 < (acctLegPosPnl pAcct1 slotIdx).toNat → 0 < (acctMktTotalPosPnl mAcct1).toNat) →
         acctMktInsFronted mAcct1 = 0 ∧ (acctMktTotalPosPnl mAcct1).toNat ≤ (acctMktRealizedPool mAcct1).toNat ∧
         (acctLegSide pAcct1 slotIdx = SIDE_FLAT ∨ (acctLegRawBasis pAcct1 slotIdx).toNat = 0) ∧
         let claim := (acctLegPosPnl pAcct1 slotIdx).toNat
         acctLegPosPnl pAcct2 slotIdx = 0 ∧ acctPflTotalCap pAcct2 = acctPflTotalCap pAcct1 + claim ∧
         (acctMktRealizedPool mAcct2).toNat + claim = (acctMktRealizedPool mAcct1).toNat ∧
         (acctMktTotalPosPnl mAcct2).toNat + claim = (acctMktTotalPosPnl mAcct1).toNat ∧
         acctMktInsurance mAcct2 = acctMktInsurance mAcct1 ∧ acctMktInsFronted mAcct2 = 0)) ∧
    -- Rule 7: `Op 2` Margin Rules + Compounded 5-Move Keeper Window (`proofA_op2_createMarket_exports_margin_rules`)
    (∀ (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState),
      AgaveTxBounds c metas signers ix →
      Program.handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost →
      let cPost := commitTx c metas signers sPost
      let imBps := (byteArrayReadU64 ix 9).toNat; let mmBps := (byteArrayReadU64 ix 17).toNat
      let liqFeeBps := (byteArrayReadU64 ix 25).toNat; let tradeFeeBps := (byteArrayReadU64 ix 33).toNat
      let maxMoveBps := (byteArrayReadU64 ix 41).toNat
      let k5MoveBps := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
      let liqAtP5 := liqFeeBps + (liqFeeBps * k5MoveBps + 9999) / 10000
      4 ≤ metas.length ∧ 81 ≤ ix.size ∧ 0 < mmBps ∧ mmBps < imBps ∧ imBps ≤ BPS_DEN.toNat ∧
      liqFeeBps ≤ mmBps ∧ maxMoveBps ≤ 1500 ∧ tradeFeeBps ≤ 1000 ∧
      k5MoveBps + liqAtP5 ≤ mmBps ∧ 5 * maxMoveBps + liqFeeBps ≤ mmBps ∧ mmBps + maxMoveBps ≤ imBps ∧
      (let cap := imBps - mmBps; maxMoveBps ≤ cap ∧ mmBps + cap ≤ imBps) ∧
      ∀ (h1 : 1 < metas.length), ∃ (m2 : ChainAcct),
        cPost.accts (metas[1]'h1).key = some m2 ∧ KeeperTraceAlgebra.ChainMktCreationRules df cPost (metas[1]'h1).key ∧
        (acctMktImBps m2).toNat = imBps ∧ (acctMktMmBps m2).toNat = mmBps ∧
        (acctMktLiqFeeBps m2).toNat = liqFeeBps ∧ (acctMktTradeFeeBps m2).toNat = tradeFeeBps ∧
        (acctMktMaxMoveBps m2).toNat = maxMoveBps) :=
  ⟨fun df c metas signers ix sPost hB hCall => proofA_op4_oracle_direction_chain_exact df c metas signers ix sPost hB hCall,
   fun df c metas signers ix sPost hB hCall => proofA_op12_chain_exact_trigger_and_flat_fee df c metas signers ix sPost hB hCall,
   fun df c metas signers ix sPost hB hCall h1 h2 m1 v1 hm1 hv1 hH =>
     proofA_op12_chain_healthy_cannot_liquidate df c metas signers ix sPost hB hCall h1 h2 m1 v1 hm1 hv1 hH,
   proofA_op11_op23_user_limit_price_exact,
   fun dData mData fData slotIdx curSlot sf ab s s' hd hm hf hI hDM hDF hMF hSp hSet =>
     let h := proofA_settle_exact_gain_credited_k_scale dData mData fData slotIdx curSlot sf ab s s' hd hm hf hI hDM hDF hMF hSp hSet
     ⟨h.1, h.2.1⟩,
   fun df c metas signers ix sPost hB hCall => proofA_op10_refreshLeg_exact_gain_chain df c metas signers ix sPost hB hCall,
   fun df c metas signers ix sPost pks hB h0 hCall =>
     proofA_active_flat_market_full_payout_from_pnlSolvent df c metas signers ix sPost pks hB h0 hCall,
   fun df c metas signers ix sPost hB hCall => proofA_op2_createMarket_exports_margin_rules df c metas signers ix sPost hB hCall⟩

end Percolator.Verify.ProofA_ExactRules
