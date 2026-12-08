/-
  Percolator.Verify.ProofA.Shared — Shared low-level SVM peel helpers & settlement
  lemmas used across Proof A rule modules (`Op10Gain`, `Op12Liquidate`, `Op11Op23Trade`,
  `Op4Op2OracleAndMargin`).
  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import LeanSVM.Verify
import Percolator.Verify.Spec
import Percolator.Verify.KernelSpecs

namespace Percolator.Verify.ProofA.Shared

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Verify Percolator.Verify.Spec Percolator.Verify.KernelSpecs

/-! ## Section 0: Shared Helpers & Local Peel Tactics -/

theorem ite_sol_cases {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    {s s' : SvmState} {r : α} (h : (if c then a else b) s = .ok r s') :
    a s = .ok r s' ∨ b s = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact Or.inl h
  · simp only [hc, ↓reduceIte] at h; exact Or.inr h

theorem ite_sol_cases_iff {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    {s s' : SvmState} {r : α} (h : (if c then a else b) s = .ok r s') :
    (c ∧ a s = .ok r s') ∨ (¬ c ∧ b s = .ok r s') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact Or.inl ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h; exact Or.inr ⟨hc, h⟩

theorem bind_storeU64_ok {α : Type} {p off v : UInt64} {k : Unit → SolanaM α} {r : α} {s s' : SvmState}
    (h : (storeU64 p off v >>= k) s = .ok r s') : k () (s.writeU64 (p + off) v) = .ok r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h1, h2⟩; rw [storeU64_ok_iff] at h1; subst s1; exact h2

scoped macro "stepLoad64 " h:ident : tactic => `(tactic| have $h := bind_loadU64_ok $h)
scoped macro "stepStore64 " h:ident : tactic => `(tactic| have $h := bind_storeU64_ok $h)

theorem ptr_add_nat {b : UInt64} (c : UInt64) (n : Nat) (h : b.toNat + n < 2 ^ 64) (hc : c.toNat = n) :
    (b + c).toNat = b.toNat + n := by rw [u64_add_toNat_noWrap (by omega), hc]

theorem readU64_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hAg : ∀ x, inSpanNat p 8 x → s1.mem x = s2.mem x) : s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_memEqRange hNW fun x hx =>
    hAg x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)

theorem readU32_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 4 ≤ 2 ^ 64) (hAg : ∀ x, inSpanNat p 4 x → s1.mem x = s2.mem x) : s1.readU32 p = s2.readU32 p :=
  readU32_eq_of_memEqRange hNW fun x hx =>
    hAg x (by unfold inSpan at hx; unfold inSpanNat; have : (4 : UInt64).toNat = 4 := rfl; omega)

theorem nonDup_of_requireNonDup {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hNd : Program.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (serializeTx c metas signers ix progId) = .ok () (serializeTx c metas signers ix progId)) :
    ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false :=
  nonDup_of_marker_on_validInput (hB.valid_input progId) (by rw [txAccSpecs_length]; exact hj)
    ((prog_requireNonDup_ok_iff _ _ _).mp hNd).1

theorem readPubkey_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 32 ≤ 2 ^ 64) (hAg : ∀ x, inSpanNat p 32 x → s1.mem x = s2.mem x) : readPubkey s1 p = readPubkey s2 p := by
  have h0 : s1.readU64 p = s2.readU64 p := readU64_eq_of_mem_agree (by omega) fun x hx => hAg x (by unfold inSpanNat at hx ⊢; omega)
  have h8 : ∀ off : UInt64, off.toNat + 8 ≤ 32 → s1.readU64 (p + off) = s2.readU64 (p + off) := fun off ho =>
    readU64_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by omega)]; omega) fun x hx =>
      hAg x (by unfold inSpanNat at hx ⊢; rw [u64_add_toNat_noWrap (by omega)] at hx; omega)
  unfold readPubkey; rw [h0, h8 8 (by decide), h8 16 (by decide), h8 24 (by decide)]

theorem slot_rdU64 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {a : ChainAcct} (ha : c.accts (metas[j]'hj).key = some a) (off : UInt64) (ho : off.toNat + 8 ≤ a.data.size) :
    (serializeTx c metas signers ix progId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
      byteArrayReadU64 a.data off.toNat := by
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [ha]
  have hR := serializeTx_slot_readU64 c metas signers ix progId hB hj hnd off.toNat (by rw [hOr]; exact ho)
  rw [hOr, UInt64.ofNat_toNat] at hR; exact hR

theorem ixPtr_bounds {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) :
    ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat ∧
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + ix.size + 32 < 2 ^ 64 := by
  have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := (hB.valid_input progId).accPtr_toNat (Nat.le_refl _)
  have hno := hB.2.2; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hP8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := by rw [u64_add_toNat_noWrap (by rw [hAft, h8]; omega), hAft, h8]
  exact ⟨by rw [hP8]; omega, by rw [hP8]; omega⟩

theorem serializeTx_ix_readU64 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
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

theorem findLegLoop_dec (idx : UInt64) (hge : ¬ idx >= MAX_LEGS) :
    (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat := by
  have hlt : idx.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun hle => hge (UInt64.le_iff_toNat_le.mpr hle))
  have h1 : (1 : UInt64).toNat = 1 := rfl; have hmax : MAX_LEGS.toNat = 8 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]; omega

theorem findLegLoop_found_active (pflData mid idx : UInt64) {r : UInt64} {s s' : SvmState}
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

theorem slot_leg_active_and_market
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

theorem serializeTx_ix_readU8 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (off : Nat) (hfit : off < ix.size) :
    (serializeTx c metas signers ix progId).readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off) =
      byteArrayRead ix off :=
  serializeTx_ix_byte c metas signers ix progId hB.2.2 (i := off) hfit

theorem slot_dataPtr_disjoint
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

theorem slot_hdr_disj_dataPtr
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

theorem readChainAcct_live_pres_of_hdr_agree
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

theorem settleRefreshFootprint_sub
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

theorem settleRefresh_preserves_outside_data4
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

theorem u64_min_ite_toNat (a b : UInt64) : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  by_cases h : a < b <;> simp only [h, ↓reduceIte]
  · have := UInt64.lt_iff_toNat_lt.mp h; omega
  · have : ¬ a.toNat < b.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega

/-! ### Helper: `syncLegMargins` exact `cachedMm` & `capital + lp.lockedMm` preservation -/

theorem syncLegMargins_exact_mm_and_cap_lock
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

theorem realizeFrontedPnl_totalPosPnl_eq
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

theorem realizeWinnerPnl_exact_eq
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

theorem zeroWordsLoop_zero_u64 (base : Ptr) :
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


end Percolator.Verify.ProofA.Shared
