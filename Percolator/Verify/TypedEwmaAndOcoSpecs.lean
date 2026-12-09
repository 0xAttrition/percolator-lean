/-
Percolator.Verify.TypedEwmaAndOcoSpecs — handler proofs on compiled SolanaM terms.
Kernel only: [propext, Classical.choice, Quot.sound]. No sorry, no custom axioms.
-/
import Percolator.Layout
import LeanSVM.Verify
import Percolator.EwmaOracle
import Percolator.LimitMatcher
namespace Percolator.Verify.TypedEwmaAndOcoSpecs
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable
  requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open LeanSVM.Input
open LeanSVM.CPI
open Percolator
open Percolator.LimitMatcher
open Percolator.EwmaOracle
open Percolator.OracleAdapter
open Percolator.Verify
open LeanSVM.Math
private theorem ite_left {c : Prop} [Decidable c] {α : Type} {t e : α} (hc : c) :
    (if c then t else e) = t := ite_eq_left hc
private theorem ite_right {c : Prop} [Decidable c] {α : Type} {t e : α} (hnc : ¬ c) :
    (if c then t else e) = e := ite_eq_right hnc
private theorem stride10 : (BookOff.orderStride >>> 3) = 10 := by decide
private theorem bytes_zero_of_zeroWords (op : UInt64) (sPre s' : SvmState)
    (hNW : op.toNat + 80 < 2 ^ 64)
    (h : zeroWords op 0 (BookOff.orderStride >>> 3) sPre = .ok () s') :
    (∀ x : UInt64, op.toNat ≤ x.toNat → x.toNat < op.toNat + 80 → s'.mem x = 0) ∧ s'.readU8 (op + OrdOff.active) = 0 ∧ s'.readU64 (op + OrdOff.remainingQty) = 0 := by
  have hN : (BookOff.orderStride >>> 3).toNat = 10 := by rw [stride10]; rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl; have hvalid :
      op.toNat + (0 : UInt64).toNat + (BookOff.orderStride >>> 3).toNat * 8 < 2 ^ 64 := by
    rw [hN, h0]; omega
  obtain ⟨_, hz, _⟩ := zeroWords_exact op 0 (BookOff.orderStride >>> 3) sPre s' hvalid h
  have hz' : ∀ x : UInt64, op.toNat ≤ x.toNat → x.toNat < op.toNat + 80 → s'.mem x = 0 := by
    intro x hx1 hx2; apply hz x
    · rw [h0]; omega
    · rw [hN, h0]; omega
  have hActN : (op + OrdOff.active).toNat = op.toNat := by
    unfold OrdOff.active; rw [u64_add_0]
  have hRemN : (op + OrdOff.remainingQty).toNat = op.toNat + 32 := by
    have hr : OrdOff.remainingQty = 32 := rfl; rw [hr, u64_add_toNat_noWrap (by omega), h32]
  refine ⟨hz', ?_, ?_⟩
  · have hm : s'.mem (op + OrdOff.active) = 0 :=
      hz' (op + OrdOff.active) (by rw [hActN]; exact Nat.le_refl _) (by rw [hActN]; omega)
    simpa [SvmState.readU8] using hm
  · apply readU64_of_mem_zero s' (op + OrdOff.remainingQty) (by rw [hRemN]; omega)
    intro x hx1 hx2; apply hz'
    · rw [hRemN] at hx1; omega
    · rw [hRemN] at hx2; omega
private theorem clear_ends_in_zeroWords (d slotIdx : UInt64) (s s' : SvmState)
    (h : clearOrderSlot d slotIdx s = .ok () s') :
    ∃ sPre, zeroWords (orderPtrAt d slotIdx) 0 (BookOff.orderStride >>> 3) sPre = .ok () s' := by
  unfold clearOrderSlot at h; rw [bind_ok_iff] at h; rcases h with ⟨act, s1, hLd, h⟩
  have hmp := (loadU8_ok_iff (orderPtrAt d slotIdx) OrdOff.active act s s1).mp hLd; have hs1 : s = s1 := Eq.symm hmp.2
  subst hs1
  by_cases hOn : (act != 0) = true
  · rw [ite_left hOn] at h
    rw [bind_ok_iff] at h; rcases h with ⟨oco8, s2, hO, h⟩
    have hmo := (loadU8_ok_iff (orderPtrAt d slotIdx) OrdOff.ocoLink oco8 s s2).mp hO
    have hs2 : s = s2 := Eq.symm hmo.2; subst hs2
    by_cases hIn : (decide (oco8.toUInt64 < MAX_ORDERS) && oco8.toUInt64 != slotIdx) = true
    · rw [ite_left hIn] at h
      rw [bind_ok_iff] at h; rcases h with ⟨pAct, s3, hPA, h⟩
      have hpa := (loadU8_ok_iff (orderPtrAt d oco8.toUInt64) OrdOff.active pAct s s3).mp hPA
      have hs3 : s = s3 := Eq.symm hpa.2; subst hs3; rw [bind_ok_iff] at h; rcases h with ⟨pLnk, s4, hPL, h⟩
      have hpl := (loadU8_ok_iff (orderPtrAt d oco8.toUInt64) OrdOff.ocoLink pLnk s s4).mp hPL
      have hs4 : s = s4 := Eq.symm hpl.2; subst hs4
      by_cases hRec : (pAct != 0 && pLnk.toUInt64 == slotIdx) = true
      · rw [ite_left hRec] at h
        rw [bind_ok_iff] at h; rcases h with ⟨_, s5, _, hZ⟩; exact ⟨s5, hZ⟩
      · rw [ite_right hRec] at h
        exact ⟨s, h⟩
    · rw [ite_right hIn] at h
      exact ⟨s, h⟩
  · rw [ite_right hOn] at h
    exact ⟨s, h⟩
private theorem clearOrderSlot_zeroes (d slotIdx : UInt64) (s s' : SvmState)
    (h : clearOrderSlot d slotIdx s = .ok () s')
    (hNW : (orderPtrAt d slotIdx).toNat + 80 < 2 ^ 64) :
    let op := orderPtrAt d slotIdx
    (∀ x : UInt64, op.toNat ≤ x.toNat → x.toNat < op.toNat + 80 → s'.mem x = 0) ∧ s'.readU8 (op + OrdOff.active) = 0 ∧ s'.readU64 (op + OrdOff.remainingQty) = 0 := by
  rcases clear_ends_in_zeroWords d slotIdx s s' h with ⟨sPre, hZ⟩
  simpa using bytes_zero_of_zeroWords (orderPtrAt d slotIdx) sPre s' hNW hZ
private theorem peel_pure_require {m : SolanaM Bool} (hm : PureM m) {err : UInt64}
    {k : Unit → SolanaM Unit} {s s' : SvmState}
    (h : (m >>= fun b => SolanaM.require b err >>= k) s = .ok () s') :
    (∃ b, m s = .ok b s ∧ b = true) ∧ k () s = .ok () s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨b, s1, hmRun, h⟩; have hs1 : s = s1 := Eq.symm (hm s b s1 hmRun); subst hs1
  rw [bind_ok_iff] at h; rcases h with ⟨_, s2, hR, hk⟩; have hr := (require_ok_iff b err () s s2).mp hR
  have hs2 : s = s2 := Eq.symm hr.2; subst hs2; exact ⟨⟨b, hmRun, hr.1⟩, hk⟩
private theorem signer_byte_ne {acc : AccountView} {s : SvmState} {b : Bool}
    (h : AccountView.isSigner acc s = .ok b s) (hb : b = true) :
    s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 := by
  unfold AccountView.isSigner at h; rw [bind_ok_iff] at h; rcases h with ⟨byte, s0, hLd, hP⟩
  have hmp := (rawLoadU8_ok_iff (acc + ABI.accIsSignerOffset) byte s s0).mp hLd
  have hbyte : byte = s.readU8 (acc + ABI.accIsSignerOffset) := hmp.1
  have hs0 : s0 = s := hmp.2; rw [hs0] at hP; have hp := (pure_ok_iff (byte != 0) b s s).mp hP
  have hbEq : b = (byte != 0) := hp.1; rw [hb, hbyte] at hbEq; simpa [bne_iff_ne] using hbEq.symm
private theorem keys_eq_of_pubkeyRequire {p1 p2 : Ptr} {s : SvmState} {b : Bool}
    (h : pubkeyEq p1 p2 s = .ok b s) (hb : b = true) :
    readPubkey s p1 = readPubkey s p2 := by
  have hmp := (pubkeyEq_ok_iff p1 p2 b s s).mp h; have hbD : b = decide (readPubkey s p1 = readPubkey s p2) := hmp.1
  rw [hb] at hbD; simpa [decide_eq_true_eq] using hbD.symm
theorem limitMatcher_oco_cancel_clears_slot
    (input : Ptr) (s s' : SvmState)
    (h : handleCancelOrder input s = .ok () s') :
    ∃ (ctx owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slot : UInt64),
      Input.parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, progId) s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ readPubkey s (AccountView.keyPtr owner) =
        readPubkey s (AccountView.dataPtr ctx + BookOff.owner) ∧ slot = (s.readU8 (ix.ptr + 1)).toUInt64 ∧ slot < MAX_ORDERS ∧ ((orderPtrAt (AccountView.dataPtr ctx) slot).toNat + 80 < 2 ^ 64 →
        let op := orderPtrAt (AccountView.dataPtr ctx) slot
        (∀ x : UInt64, op.toNat ≤ x.toNat → x.toNat < op.toNat + 80 → s'.mem x = 0) ∧ s'.readU8 (op + OrdOff.active) = 0 ∧ s'.readU64 (op + OrdOff.remainingQty) = 0) := by
  unfold handleCancelOrder at h; rw [do_bind_pure_ok_iff (PureM.parseStrict2 input PErr.aliasedAccounts)] at h
  rcases h with ⟨a, hParse, h⟩; rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
  have ⟨⟨_, hSgn, hSgnT⟩, h⟩ :=
    peel_pure_require (PureM.isSigner a.2.1) h
  have hSigner := signer_byte_ne hSgn hSgnT; have ⟨_, h⟩ := peel_pure_require (PureM.isWritable a.1) h
  have ⟨_, h⟩ := peel_pure_require (PureM.pubkeyEq a.1.ownerPtr a.2.2.2) h; rw [bind_ok_iff] at h
  rcases h with ⟨dl, s1, hDL, h⟩; unfold AccountView.dataLen at hDL
  have hdl := (rawLoadU64_ok_iff (a.1 + ABI.accDataLenOffset) dl s s1).mp hDL; have hs1 : s = s1 := Eq.symm hdl.2
  subst hs1; rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩; rw [bind_ok_iff] at h; rcases h with ⟨mag, s2, hMag, h⟩
  have hmag := (loadU32_ok_iff a.1.dataPtr BookOff.magic mag s s2).mp hMag; have hs2 : s = s2 := Eq.symm hmag.2
  subst hs2; rw [do_require_bind_ok] at h; rcases h with ⟨_, h⟩
  have ⟨⟨_, hKey, hKeyT⟩, h⟩ :=
    peel_pure_require (PureM.pubkeyEq a.2.1.keyPtr (a.1.dataPtr + BookOff.owner)) h
  have hBookOwner := keys_eq_of_pubkeyRequire hKey hKeyT; rw [bind_ok_iff] at h; rcases h with ⟨slot8, s3, hSl, h⟩
  have hsl := (loadU8_ok_iff a.2.2.1.ptr 1 slot8 s s3).mp hSl; have hslot8 : slot8 = s.readU8 (a.2.2.1.ptr + 1) := hsl.1
  have hs3 : s = s3 := Eq.symm hsl.2; subst hs3; rw [do_require_bind_ok] at h; rcases h with ⟨hSlot, h⟩
  have hSlotLt : slot8.toUInt64 < MAX_ORDERS := (decide_eq_true_eq).mp hSlot
  refine ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, slot8.toUInt64,
    hParse, hSigner, hBookOwner, ?_, hSlotLt, ?_⟩
  · rw [hslot8]
  · intro hNW
    exact clearOrderSlot_zeroes a.1.dataPtr slot8.toUInt64 s s' h hNW
private theorem goPure {α : Type} {m : SolanaM α} (hm : PureM m) {k : α → SolanaM Unit}
    {s s' : SvmState} (h : (m >>= k) s = .ok () s') :
    ∃ a, m s = .ok a s ∧ k a s = .ok () s' :=
  (do_bind_pure_ok_iff hm k () s s').mp h
private theorem goReq {b : Bool} {err : UInt64} {k : Unit → SolanaM Unit} {s s' : SvmState}
    (h : (SolanaM.require b err >>= k) s = .ok () s') :
    b = true ∧ k () s = .ok () s' :=
  (do_require_bind_ok b err k () s s').mp h
private theorem goU8 {p off : UInt64} {k : UInt8 → SolanaM Unit} {s s' : SvmState}
    (h : (loadU8 p off >>= k) s = .ok () s') :
    k (s.readU8 (p + off)) s = .ok () s' := by
  have ⟨v, hv, hk⟩ := goPure (PureM.loadU8 p off) h; rw [(do_loadU8_ok hv).1] at hk; exact hk
private theorem goU32 {p off : UInt64} {k : UInt32 → SolanaM Unit} {s s' : SvmState}
    (h : (loadU32 p off >>= k) s = .ok () s') :
    k (s.readU32 (p + off)) s = .ok () s' := by
  have ⟨v, hv, hk⟩ := goPure (PureM.loadU32 p off) h; rw [(do_loadU32_ok hv).1] at hk; exact hk
private theorem goU64' {p off : UInt64} {k : UInt64 → SolanaM Unit} {s s' : SvmState}
    (h : (loadU64 p off >>= k) s = .ok () s') :
    ∃ v, v = s.readU64 (p + off) ∧ k v s = .ok () s' := by
  have ⟨v, hv, hk⟩ := goPure (PureM.loadU64 p off) h; exact ⟨v, (do_loadU64_ok hv).1, hk⟩
private theorem goU8' {p off : UInt64} {k : UInt8 → SolanaM Unit} {s s' : SvmState}
    (h : (loadU8 p off >>= k) s = .ok () s') :
    ∃ v, v = s.readU8 (p + off) ∧ k v s = .ok () s' := by
  have ⟨v, hv, hk⟩ := goPure (PureM.loadU8 p off) h; exact ⟨v, (do_loadU8_ok hv).1, hk⟩
private theorem goRaw {p : UInt64} {k : UInt8 → SolanaM Unit} {s s' : SvmState}
    (h : (rawLoadU8 p >>= k) s = .ok () s') :
    k (s.readU8 p) s = .ok () s' := by
  have ⟨v, hv, hk⟩ := goPure (PureM.rawLoadU8 p) h; rw [(do_rawReadU8_ok hv).1] at hk; exact hk
private theorem goPair {α β : Type} {m : SolanaM (α × β)} {k : α × β → SolanaM Unit}
    {s s' : SvmState} (h : (m >>= k) s = .ok () s') :
    ∃ a b s1, m s = .ok (a, b) s1 ∧ k (a, b) s1 = .ok () s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨p, s1, hm, hk⟩; rcases p with ⟨a, b⟩; exact ⟨a, b, s1, hm, hk⟩
private theorem goBind {α : Type} {m : SolanaM α} {k : α → SolanaM Unit} {s s' : SvmState}
    (h : (m >>= k) s = .ok () s') :
    ∃ a s1, m s = .ok a s1 ∧ k a s1 = .ok () s' :=
  (bind_ok_iff m k () s s').mp h
private theorem goPureRet {α : Type} {v : α} {k : α → SolanaM Unit} {s s' : SvmState}
    (h : (SolanaM.pure v >>= k) s = .ok () s') : k v s = .ok () s' := by
  have ⟨a, hp, hk⟩ := goPure (PureM.solanaPure v) h; rw [(do_solanaPure_ok_iff v a s s).mp hp |>.1] at hk; exact hk
private theorem strip_guard {c p : Bool} {err : UInt64} {X : SolanaM Unit} {s s' : SvmState}
    (h : (if c = true then (SolanaM.require p err >>= fun _ => X) else X) s = .ok () s') :
    X s = .ok () s' := by
  by_cases hc : c = true
  · rw [if_pos hc, bind_ok_iff] at h; rcases h with ⟨_, s2, hR, hk⟩
    have hr := (require_ok_iff p err () s s2).mp hR
    have hs2 : s = s2 := Eq.symm hr.2; subst hs2; exact hk
  · rw [if_neg hc] at h; exact h
private theorem writable_byte_ne {acc : AccountView} {s : SvmState} {b : Bool}
    (h : AccountView.isWritable acc s = .ok b s) (hb : b = true) :
    s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 := by
  unfold AccountView.isWritable at h; rw [bind_ok_iff] at h; rcases h with ⟨byte, s0, hLd, hP⟩
  have hmp := (rawLoadU8_ok_iff (acc + ABI.accIsWritableOffset) byte s s0).mp hLd
  have hbyte : byte = s.readU8 (acc + ABI.accIsWritableOffset) := hmp.1
  have hs0 : s0 = s := hmp.2; rw [hs0] at hP; have hp := (pure_ok_iff (byte != 0) b s s).mp hP
  have hbEq : b = (byte != 0) := hp.1; rw [hb, hbyte] at hbEq; simpa [bne_iff_ne] using hbEq.symm
private theorem beq_eq_of_true {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : (a == b) = true) :
    a = b := (beq_iff_eq).mp h
private theorem minChoice_le (a b : UInt64) :
    (if a < b then a else b).toNat ≤ b.toNat := by
  by_cases hc : a < b
  · rw [ite_left hc]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hc)
  · rw [ite_right hc]; exact Nat.le_refl _
private theorem settleStep_clamp (cur target step : UInt64) (isEmpty : Bool) :
    (isEmpty = true → computeSettleStepU64 cur target step isEmpty = target) ∧ (isEmpty = false → target ≥ cur →
      computeSettleStepU64 cur target step isEmpty =
        cur + (if target - cur < step then target - cur else step) ∧ (if target - cur < step then target - cur else step).toNat ≤ step.toNat) ∧ (isEmpty = false → ¬ target ≥ cur →
      computeSettleStepU64 cur target step isEmpty =
        cur - (if cur - target < step then cur - target else step) ∧ (if cur - target < step then cur - target else step).toNat ≤ step.toNat) := by
  unfold computeSettleStepU64; refine ⟨?_, ?_, ?_⟩
  · intro hE; rw [ite_left hE]
  · intro hEf hGe
    have hE : ¬ isEmpty = true := by rw [hEf]; decide
    rw [ite_right hE, ite_left hGe]; exact ⟨rfl, minChoice_le _ _⟩
  · intro hEf hLt
    have hE : ¬ isEmpty = true := by rw [hEf]; decide
    rw [ite_right hE, ite_right hLt]; exact ⟨rfl, minChoice_le _ _⟩
private theorem addOff (d off : UInt64) (hD : d.toNat + 368 ≤ 2 ^ 64) (ho : off.toNat ≤ 360) :
    (d + off).toNat = d.toNat + off.toNat :=
  u64_add_toNat_noWrap (by omega)
private theorem fieldNW (d off : UInt64) (hD : d.toNat + 368 ≤ 2 ^ 64) (ho : off.toNat + 8 ≤ 368) :
    (d + off).toNat + 8 ≤ 2 ^ 64 := by
  have h := addOff d off hD (by omega); omega
private theorem atNat (d off : UInt64) (n : Nat) (hD : d.toNat + 368 ≤ 2 ^ 64)
    (ho : off.toNat = n) (hn : n ≤ 360) :
    (d + off).toNat = d.toNat + n := by
  rw [addOff d off hD (by rw [ho]; omega), ho]
private theorem frame2 (d nextMark curSlot : UInt64) (sC : SvmState)
    (hD : d.toNat + 368 ≤ 2 ^ 64) :
    ((sC.writeU64 (d + EwoOff.ewmaPrice) nextMark).writeU64 (d + EwoOff.lastCrankSlot) curSlot).readU64
        (d + EwoOff.ewmaPrice) = nextMark ∧ ((sC.writeU64 (d + EwoOff.ewmaPrice) nextMark).writeU64 (d + EwoOff.lastCrankSlot) curSlot).readU64
        (d + EwoOff.lastCrankSlot) = curSlot ∧ ((sC.writeU64 (d + EwoOff.ewmaPrice) nextMark).writeU64 (d + EwoOff.lastCrankSlot) curSlot).readU64
        (d + EwoOff.settledPrice) = sC.readU64 (d + EwoOff.settledPrice) ∧ readPubkey ((sC.writeU64 (d + EwoOff.ewmaPrice) nextMark).writeU64 (d + EwoOff.lastCrankSlot) curSlot)
        (d + EwoOff.percProg) = readPubkey sC (d + EwoOff.percProg) ∧ readPubkey ((sC.writeU64 (d + EwoOff.ewmaPrice) nextMark).writeU64 (d + EwoOff.lastCrankSlot) curSlot)
        (d + EwoOff.market) = readPubkey sC (d + EwoOff.market) ∧ ((sC.writeU64 (d + EwoOff.ewmaPrice) nextMark).writeU64 (d + EwoOff.lastCrankSlot) curSlot).readU8
        (d + EwoOff.state) = sC.readU8 (d + EwoOff.state) := by
  let aE := d + EwoOff.ewmaPrice; let aS := d + EwoOff.settledPrice; let aL := d + EwoOff.lastCrankSlot
  let aP := d + EwoOff.percProg; let aM := d + EwoOff.market; let aT := d + EwoOff.state
  have nE := atNat d EwoOff.ewmaPrice 336 hD (by rfl) (by decide)
  have nS := atNat d EwoOff.settledPrice 344 hD (by rfl) (by decide)
  have nL := atNat d EwoOff.lastCrankSlot 352 hD (by rfl) (by decide)
  have nP := atNat d EwoOff.percProg 16 hD (by rfl) (by decide)
  have nM := atNat d EwoOff.market 48 hD (by rfl) (by decide); have nT := atNat d EwoOff.state 4 hD (by rfl) (by decide)
  have nwE : aE.toNat + 8 ≤ 2 ^ 64 := by rw [nE]; omega
  have nwS : aS.toNat + 8 ≤ 2 ^ 64 := by rw [nS]; omega
  have nwL : aL.toNat + 8 ≤ 2 ^ 64 := by rw [nL]; omega
  have nwP : aP.toNat + 32 ≤ 2 ^ 64 := by rw [nP]; omega
  have nwM : aM.toNat + 32 ≤ 2 ^ 64 := by rw [nM]; omega
  let s1 := sC.writeU64 aE nextMark; let sF := s1.writeU64 aL curSlot
  have h8 : (8 : UInt64).toNat = 8 := by rfl
  have hEL : spansDisjoint aL 8 aE 8 := by
    unfold spansDisjoint; rw [nL, nE, h8]; right; omega
  have hES : spansDisjoint aE 8 aS 8 := by
    unfold spansDisjoint; rw [nE, nS, h8]; left; omega
  have hLS : spansDisjoint aL 8 aS 8 := by
    unfold spansDisjoint; rw [nL, nS, h8]; right; omega
  have hEread : sF.readU64 aE = nextMark := by
    rw [readU64_writeU64_disjoint_span s1 aL aE curSlot nwL nwE hEL]; exact readU64_writeU64_same' sC aE nextMark
  have hLread : sF.readU64 aL = curSlot := readU64_writeU64_same' s1 aL curSlot
  have hSread : sF.readU64 aS = sC.readU64 aS := by
    rw [readU64_writeU64_disjoint_span s1 aL aS curSlot nwL nwS hLS]
    exact readU64_writeU64_disjoint_span sC aE aS nextMark nwE nwS hES
  have hOE : memEqOutside s1.mem sC.mem (inSpan aE 8) :=
    fun x hx => mem_writeU64_outside_span sC aE x nextMark nwE hx
  have hOL : memEqOutside sF.mem s1.mem (inSpan aL 8) :=
    fun x hx => mem_writeU64_outside_span s1 aL x curSlot nwL hx
  have hU := memEqOutside_trans_union hOE hOL
  have hPub (a : UInt64) (n : Nat) (hn : a.toNat = d.toNat + n) (hw : a.toNat + 32 ≤ 2 ^ 64)
      (hend : n + 32 ≤ 336) :
      readPubkey sF a = readPubkey sC a := by
    apply readPubkey_eq_of_mem_eq_outside hw hU; intro x hx hW; unfold inSpan at hx; unfold inSpan at hW; rw [hn] at hx
    rw [nE, nL] at hW
    have h32 : (32 : UInt64).toNat = 32 := by rfl
    rw [h32] at hx; rw [h8] at hW; rcases hW with hW | hW <;> omega
  have hSt : sF.readU8 aT = sC.readU8 aT := by
    apply readU8_eq_of_mem_eq_outside hU; intro hW; unfold inSpan at hW; rw [nT, nE, nL, h8] at hW
    rcases hW with hW | hW <;> omega
  exact ⟨hEread, hLread, hSread, hPub aP 16 nP nwP (by decide),
    hPub aM 48 nM nwM (by decide), hSt⟩
private theorem commitStop
    (d nextMark curSlot : UInt64) (cfg mkt ewo perc : AccountView) (bump : UInt8)
    {s s' : SvmState}
    (h : (cpiUpdateOracle cfg mkt ewo perc nextMark bump >>= fun _ =>
          storeU64 d EwoOff.ewmaPrice nextMark >>= fun _ =>
          storeU64 d EwoOff.lastCrankSlot curSlot) s = .ok () s')
    (hD : d.toNat + 368 ≤ 2 ^ 64) :
    ∃ sC, cpiUpdateOracle cfg mkt ewo perc nextMark bump s = .ok () sC ∧ s'.readU64 (d + EwoOff.ewmaPrice) = nextMark ∧ s'.readU64 (d + EwoOff.lastCrankSlot) = curSlot ∧ s'.readU64 (d + EwoOff.settledPrice) = sC.readU64 (d + EwoOff.settledPrice) ∧ readPubkey s' (d + EwoOff.percProg) = readPubkey sC (d + EwoOff.percProg) ∧ readPubkey s' (d + EwoOff.market) = readPubkey sC (d + EwoOff.market) ∧ s'.readU8 (d + EwoOff.state) = sC.readU8 (d + EwoOff.state) := by
  have ⟨_, sC, hc, h⟩ := goBind h; have nwE := fieldNW d EwoOff.ewmaPrice hD (by decide)
  have nwL := fieldNW d EwoOff.lastCrankSlot hD (by decide); rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hw, h2⟩
  have hs1 : s1 = sC.writeU64 (d + EwoOff.ewmaPrice) nextMark := (do_writeU64_ok nwE hw).1; rw [hs1] at h2
  have hs' := (do_writeU64_ok nwL h2).1; have hf := frame2 d nextMark curSlot sC hD; rw [← hs'] at hf
  exact ⟨sC, hc, hf⟩
private theorem keepByte (d : UInt64) (b : UInt8) (s : SvmState)
    (hD : d.toNat + 368 ≤ 2 ^ 64) :
    let sB := s.writeU8 (d + EwoOff.state) b
    sB.readU64 (d + EwoOff.ewmaPrice) = s.readU64 (d + EwoOff.ewmaPrice) ∧ sB.readU64 (d + EwoOff.lastCrankSlot) = s.readU64 (d + EwoOff.lastCrankSlot) ∧ sB.readU64 (d + EwoOff.settledPrice) = s.readU64 (d + EwoOff.settledPrice) ∧ readPubkey sB (d + EwoOff.percProg) = readPubkey s (d + EwoOff.percProg) ∧ readPubkey sB (d + EwoOff.market) = readPubkey s (d + EwoOff.market) ∧ sB.readU8 (d + EwoOff.state) = b := by
  let sB := s.writeU8 (d + EwoOff.state) b; let aT := d + EwoOff.state
  have nT := atNat d EwoOff.state 4 hD (by rfl) (by decide)
  have nE := atNat d EwoOff.ewmaPrice 336 hD (by rfl) (by decide)
  have nL := atNat d EwoOff.lastCrankSlot 352 hD (by rfl) (by decide)
  have nS := atNat d EwoOff.settledPrice 344 hD (by rfl) (by decide)
  have nP := atNat d EwoOff.percProg 16 hD (by rfl) (by decide)
  have nM := atNat d EwoOff.market 48 hD (by rfl) (by decide)
  have h1 : (1 : UInt64).toNat = 1 := by rfl
  have h8 : (8 : UInt64).toNat = 8 := by rfl
  have h32 : (32 : UInt64).toNat = 32 := by rfl
  have hM : memEqOutside sB.mem s.mem (inSpan aT 1) :=
    fun x hx => mem_writeU8_outside s aT x b hx
  have nTa : aT.toNat = d.toNat + 4 := by
    rw [show aT = d + EwoOff.state from rfl]; exact nT
  have miss (a w : UInt64) (n : Nat) (hn : a.toNat = d.toNat + n) (hge : 5 ≤ n) :
      ∀ x, inSpan a w x → ¬ inSpan aT 1 x := by
    intro x hx hT; unfold inSpan at hx; unfold inSpan at hT; rw [hn] at hx; rw [nTa, h1] at hT; omega
  have hE := readU64_eq_of_mem_eq_outside (by rw [nE]; omega) hM
      (miss (d + EwoOff.ewmaPrice) 8 336 nE (by decide))
  have hL := readU64_eq_of_mem_eq_outside (by rw [nL]; omega) hM
      (miss (d + EwoOff.lastCrankSlot) 8 352 nL (by decide))
  have hS := readU64_eq_of_mem_eq_outside (by rw [nS]; omega) hM
      (miss (d + EwoOff.settledPrice) 8 344 nS (by decide))
  have hP := readPubkey_eq_of_mem_eq_outside (by rw [nP]; omega) hM
      (miss (d + EwoOff.percProg) 32 16 nP (by decide))
  have hMk := readPubkey_eq_of_mem_eq_outside (by rw [nM]; omega) hM
      (miss (d + EwoOff.market) 32 48 nM (by decide))
  exact ⟨hE, hL, hS, hP, hMk, readU8_writeU8_same s aT b⟩
private theorem commitCont
    (d nextMark curSlot target : UInt64) (cfg mkt ewo perc : AccountView) (bump : UInt8)
    {s s' : SvmState}
    (h : (cpiUpdateOracle cfg mkt ewo perc nextMark bump >>= fun _ =>
          storeU64 d EwoOff.ewmaPrice nextMark >>= fun _ =>
          storeU64 d EwoOff.lastCrankSlot curSlot >>= fun _ =>
          if (nextMark == target) = true then storeU8 d EwoOff.state STATE_TERMINATED
          else pure ()) s = .ok () s')
    (hD : d.toNat + 368 ≤ 2 ^ 64) :
    ∃ sC, cpiUpdateOracle cfg mkt ewo perc nextMark bump s = .ok () sC ∧ s'.readU64 (d + EwoOff.ewmaPrice) = nextMark ∧ s'.readU64 (d + EwoOff.lastCrankSlot) = curSlot ∧ s'.readU64 (d + EwoOff.settledPrice) = sC.readU64 (d + EwoOff.settledPrice) ∧ readPubkey s' (d + EwoOff.percProg) = readPubkey sC (d + EwoOff.percProg) ∧ readPubkey s' (d + EwoOff.market) = readPubkey sC (d + EwoOff.market) ∧ (s'.readU8 (d + EwoOff.state) = sC.readU8 (d + EwoOff.state) ∨
        s'.readU8 (d + EwoOff.state) = STATE_TERMINATED) := by
  have ⟨_, sC, hc, h⟩ := goBind h; have nwE := fieldNW d EwoOff.ewmaPrice hD (by decide)
  have nwL := fieldNW d EwoOff.lastCrankSlot hD (by decide); have ⟨_, s1, hwE, h⟩ := goBind h
  have hs1 : s1 = sC.writeU64 (d + EwoOff.ewmaPrice) nextMark := (do_writeU64_ok nwE hwE).1; rw [hs1] at h
  have ⟨_, s2, hwL, h⟩ := goBind h; have hs2 : s2 =
      (sC.writeU64 (d + EwoOff.ewmaPrice) nextMark).writeU64 (d + EwoOff.lastCrankSlot) curSlot :=
    (do_writeU64_ok nwL hwL).1
  have hf := frame2 d nextMark curSlot sC hD; rw [← hs2] at hf
  rcases (do_when_ok_iff ((nextMark == target) = true)
      (storeU8 d EwoOff.state STATE_TERMINATED) () s2 s').mp h with ⟨_, hB⟩ | ⟨_, heq⟩
  · have hw := do_writeU8_ok hB
    have hk := keepByte d STATE_TERMINATED s2 hD; rw [← hw.1] at hk
    exact ⟨sC, hc, hk.1.trans hf.1, hk.2.1.trans hf.2.1, hk.2.2.1.trans hf.2.2.1,
      hk.2.2.2.1.trans hf.2.2.2.1, hk.2.2.2.2.1.trans hf.2.2.2.2.1, Or.inr hk.2.2.2.2.2⟩
  · have hsEq : s' = s2 := heq
    rw [hsEq]; exact ⟨sC, hc, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, Or.inl hf.2.2.2.2.2⟩
private def PriceStep (cur next step : UInt64) (empty : Bool) : Prop :=
  (∃ target, next = computeSettleStepU64 cur target step empty ∧ (empty = true → next = target) ∧ (empty = false → target ≥ cur →
        next = cur + (if target - cur < step then target - cur else step)) ∧ (empty = false → ¬ target ≥ cur →
        next = cur - (if cur - target < step then cur - target else step))) ∨
    next = cur ∨
    (∃ nudge, nudge.toNat ≤ step.toNat ∧ (next = (if cur + nudge ≤ MAX_PRICE then cur + nudge else MAX_PRICE) ∨
        next = (if cur > nudge + BPS_DEN then cur - nudge else BPS_DEN)))
private theorem step_of_settle (cur target step : UInt64) (empty : Bool) :
    PriceStep cur (computeSettleStepU64 cur target step empty) step empty := by
  have sc := settleStep_clamp cur target step empty
  exact Or.inl ⟨target, rfl, fun h => sc.1 h, fun hE hG => (sc.2.1 hE hG).1,
    fun hE hL => (sc.2.2 hE hL).1⟩
private theorem step_of_nudge (cur next step nudge : UInt64) (empty : Bool)
    (hn : nudge.toNat ≤ step.toNat)
    (hp : next = (if cur + nudge ≤ MAX_PRICE then cur + nudge else MAX_PRICE) ∨
      next = (if cur > nudge + BPS_DEN then cur - nudge else BPS_DEN)) :
    PriceStep cur next step empty :=
  Or.inr (Or.inr ⟨nudge, hn, hp⟩)
private abbrev CrankOut (s' : SvmState) (d : UInt64) (st : UInt8) (mkt live : AccountView) : Prop :=
  ∃ (nextMark curMark curSlot maxAllowed : UInt64) (sC : SvmState) (isEmpty : Bool)
    (eff lastSlot rawMax : UInt64) (sPre sPost : SvmState),
    s'.readU64 (d + EwoOff.ewmaPrice) = nextMark ∧ s'.readU64 (d + EwoOff.lastCrankSlot) = curSlot ∧ s'.readU64 (d + EwoOff.settledPrice) = sC.readU64 (d + EwoOff.settledPrice) ∧ readPubkey s' (d + EwoOff.percProg) = readPubkey sC (d + EwoOff.percProg) ∧ readPubkey s' (d + EwoOff.market) = readPubkey sC (d + EwoOff.market) ∧ (s'.readU8 (d + EwoOff.state) = sC.readU8 (d + EwoOff.state) ∨
      s'.readU8 (d + EwoOff.state) = STATE_TERMINATED) ∧ isEmpty = (sPre.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) == 0 && sPre.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) == 0 && sPre.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong) == 0 && sPre.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort) == 0) ∧ PriceStep curMark nextMark maxAllowed isEmpty ∧ eff = (if (curSlot == lastSlot + 1 && decide (rawMax > 1)) = true then rawMax >>> 1 else rawMax) ∧ mulDiv64 curMark eff BPS_DEN sPre = .ok maxAllowed sPost ∧ (8 ≤ sPre.stackSp.toNat → maxAllowed.toNat = curMark.toNat * eff.toNat / BPS_DEN.toNat) ∧ ((st == STATE_SETTLING) = true ∨
      ∃ (fk : UInt8) (pin : Bool) (maxAge ts : UInt64) (sP sR : SvmState) (rawP rawC : UInt64),
        parseOracleFeed live (d + EwoOff.liveFeed) (d + EwoOff.liveFeedOwner)
          (d + EwoOff.liveFeedId) fk pin true maxAge curSlot ts sP = .ok (rawP, rawC) sR)
theorem ewmaOracle_crank_price_clamp_and_horizon
    (input : Ptr) (s s' : SvmState)
    (h : EwmaOracle.handleCrank input s = .ok () s') :
    ∃ (cfg mkt live ewo perc : AccountView) (progId d : UInt64) (st : UInt8),
      AccountView.nextCursor cfg s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok live s ∧ AccountView.nextCursor live s = .ok ewo s ∧ AccountView.nextCursor ewo s = .ok perc s ∧ s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧ readPubkey s (AccountView.ownerPtr cfg) = readPubkey s progId ∧ s.readU64 (cfg + ABI.accDataLenOffset) = EwoOff.size ∧ d = AccountView.dataPtr cfg ∧ s.readU32 (d + EwoOff.magic) = MAGIC_EWMA_ORACLE ∧ (st == STATE_LIVE || st == STATE_SETTLING) = true ∧ st = s.readU8 (d + EwoOff.state) ∧ readPubkey s (AccountView.keyPtr perc) = readPubkey s (d + EwoOff.percProg) ∧ readPubkey s (AccountView.keyPtr mkt) = readPubkey s (d + EwoOff.market) ∧ readPubkey s (AccountView.ownerPtr mkt) = readPubkey s (AccountView.keyPtr perc) ∧ s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧ s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧ (d.toNat + 368 ≤ 2 ^ 64 → CrankOut s' d st mkt live) := by
  unfold EwmaOracle.handleCrank at h; rw [do_bind_pure_ok_iff (PureM.parseIxOnly input)] at h
  rcases h with ⟨packed, _, h⟩; rcases packed with ⟨_, cfg, _, progId⟩; have ⟨_, h⟩ := goReq h
  have ⟨mkt, hMktC, h⟩ := goPure (PureM.nextCursor cfg) h; have ⟨live, hLiveC, h⟩ := goPure (PureM.nextCursor mkt) h
  have ⟨ewo, hEwoC, h⟩ := goPure (PureM.nextCursor live) h; have ⟨perc, hPercC, h⟩ := goPure (PureM.nextCursor ewo) h
  have h := goRaw (goRaw (goRaw (goRaw (goRaw h)))); have ⟨_, h⟩ := goReq h
  have ⟨bw, hW, h⟩ := goPure (PureM.isWritable cfg) h; have ⟨hWt, h⟩ := goReq h; have hWrt := writable_byte_ne hW hWt
  have ⟨bp, hOwn0, h⟩ := goPure (PureM.pubkeyEq (AccountView.ownerPtr cfg) progId) h; have ⟨hOwnT, h⟩ := goReq h
  have hOwn := keys_eq_of_pubkeyRequire hOwn0 hOwnT; have ⟨_, hDL, h⟩ := goPure (PureM.dataLen cfg) h
  unfold AccountView.dataLen at hDL; rw [(do_rawReadU64_ok hDL).1] at h; have ⟨hSz, h⟩ := goReq h
  have hSize := beq_eq_of_true hSz; have h := goU32 h; have ⟨hMagB, h⟩ := goReq h; have hMag := beq_eq_of_true hMagB
  have h := goU8 h; have ⟨hGate, h⟩ := goReq h; let d := AccountView.dataPtr cfg; let st := s.readU8 (d + EwoOff.state)
  have hp1 := peel_pure_require (PureM.pubkeyEq (AccountView.keyPtr perc) (d + EwoOff.percProg)) h
  have ⟨_, hb1, ht1⟩ := hp1.1; have hPerc := keys_eq_of_pubkeyRequire hb1 ht1
  have hp2 := peel_pure_require (PureM.pubkeyEq (AccountView.keyPtr mkt) (d + EwoOff.market)) hp1.2
  have ⟨_, hb2, ht2⟩ := hp2.1; have hMktK := keys_eq_of_pubkeyRequire hb2 ht2; have hp3 := peel_pure_require
    (PureM.pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr perc)) hp2.2
  have ⟨_, hb3, ht3⟩ := hp3.1; have hMktOwn := keys_eq_of_pubkeyRequire hb3 ht3
  have ⟨_, hDL2, h⟩ := goPure (PureM.dataLen mkt) hp3.2; unfold AccountView.dataLen at hDL2
  rw [(do_rawReadU64_ok hDL2).1] at h; have ⟨hMktSzB, h⟩ := goReq h; have hMktSz := beq_eq_of_true hMktSzB
  have h := goU32 h; have ⟨hMktMagB, h⟩ := goReq h; have hMktMag := beq_eq_of_true hMktMagB
  refine ⟨cfg, mkt, live, ewo, perc, progId, d, st, hMktC, hLiveC, hEwoC, hPercC, hWrt, hOwn, hSize, rfl, hMag, hGate, rfl,
    hPerc, hMktK, hMktOwn, hMktSz, hMktMag, ?_⟩
  intro hD; have ⟨curSlot, curTs, sClk, _, h⟩ := goPair h; have ⟨curMark, _, h⟩ := goU64' h
  have ⟨lastSlot, _, h⟩ := goU64' h; have ⟨rawMax, _, h⟩ := goU64' h; have ⟨oiL, hOiL, h⟩ := goU64' h
  have ⟨oiS, hOiS, h⟩ := goU64' h; have ⟨rL, hRL, h⟩ := goU64' h; have ⟨rS, hRS, h⟩ := goU64' h
  let isEmpty := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
  have hIsEmpty : isEmpty = (sClk.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) == 0 && sClk.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) == 0 && sClk.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong) == 0 && sClk.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort) == 0) := by
    simp only [isEmpty, hOiL, hOiS, hRL, hRS]
  let eff := if (curSlot == lastSlot + 1 && decide (rawMax > 1)) = true then rawMax >>> 1 else rawMax
  have ⟨maxAllowed, sMd, hMd, h⟩ := goBind h
  have hquot : 8 ≤ sClk.stackSp.toNat →
      maxAllowed.toNat = curMark.toNat * eff.toNat / BPS_DEN.toNat := by
    intro hsp; exact (mulDiv64_ok_spec curMark eff BPS_DEN maxAllowed sClk sMd hsp hMd).2.1
  have ⟨bump, _, h⟩ := goU8' h; have pack {s0 s1 : SvmState} {next : UInt64}
      (hC : (cpiUpdateOracle cfg mkt ewo perc next bump >>= fun _ =>
          storeU64 d EwoOff.ewmaPrice next >>= fun _ =>
          storeU64 d EwoOff.lastCrankSlot curSlot) s0 = .ok () s1)
      (hp : PriceStep curMark next maxAllowed isEmpty)
      (fd : (st == STATE_SETTLING) = true ∨
        ∃ (fk : UInt8) (pin : Bool) (maxAge ts : UInt64) (sP sR : SvmState) (rP rC : UInt64),
          parseOracleFeed live (d + EwoOff.liveFeed) (d + EwoOff.liveFeedOwner)
            (d + EwoOff.liveFeedId) fk pin true maxAge curSlot ts sP = .ok (rP, rC) sR) :
      CrankOut s1 d st mkt live := by
    have ⟨sC, _, hf⟩ := commitStop d next curSlot cfg mkt ewo perc bump hC hD
    exact ⟨next, curMark, curSlot, maxAllowed, sC, isEmpty, eff, lastSlot, rawMax, sClk, sMd,
      hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, Or.inl hf.2.2.2.2.2,
      hIsEmpty, hp, rfl, hMd, hquot, fd⟩
  by_cases hSet : (st == STATE_SETTLING) = true
  · rw [ite_left hSet] at h
    have ⟨target, _, h⟩ := goU64' h; dsimp only at h
    let nextMark := computeSettleStepU64 curMark target maxAllowed isEmpty
    have ⟨sC, _, hf⟩ := commitCont d nextMark curSlot target cfg mkt ewo perc bump h hD
    exact ⟨nextMark, curMark, curSlot, maxAllowed, sC, isEmpty, eff, lastSlot, rawMax, sClk, sMd,
      hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
      hIsEmpty, step_of_settle curMark target maxAllowed isEmpty, rfl, hMd, hquot, Or.inl hSet⟩
  · rw [ite_right hSet] at h
    have ⟨feedKind, _, h⟩ := goU8' h; have ⟨flags, _, h⟩ := goU8' h; have ⟨maxAge, _, h⟩ := goU64' h
    have ⟨_, _, h⟩ := goU64' h; have ⟨rawP, rawC, sF, hParse, h⟩ := goPair h; dsimp only at h
    have feed : (st == STATE_SETTLING) = true ∨
        ∃ (fk : UInt8) (pin : Bool) (maxAge ts : UInt64) (sP sR : SvmState) (rP rC : UInt64),
          parseOracleFeed live (d + EwoOff.liveFeed) (d + EwoOff.liveFeedOwner)
            (d + EwoOff.liveFeedId) fk pin true maxAge curSlot ts sP = .ok (rP, rC) sR :=
      Or.inr ⟨feedKind, (flags &&& FLAG_PIN_LIVE_FID) != 0, maxAge, curTs, sMd, sF, rawP, rawC, hParse⟩
    by_cases hp : rawP > 0
    · rw [ite_left hp] at h
      have ⟨maxC, _, _, h⟩ := goBind h; have h := goPureRet h
      by_cases hC : (decide (rawP > 0) && decide (rawC ≤ maxC)) = true
      · rw [ite_left hC] at h
        have h := goPureRet h
        exact pack (strip_guard h) (step_of_settle curMark (if rawP < BPS_DEN then BPS_DEN else rawP)
          maxAllowed isEmpty) feed
      · rw [ite_right hC] at h
        by_cases hE : isEmpty = true
        · rw [ite_left hE] at h; exact pack (strip_guard (goPureRet h)) (Or.inr (Or.inl rfl)) feed
        · rw [ite_right hE] at h; have ⟨prem, _, h⟩ := goU64' h
          by_cases hZ : (prem == 0 || prem == PREM_ZERO) = true
          · rw [ite_left hZ] at h; exact pack (strip_guard (goPureRet h)) (Or.inr (Or.inl rfl)) feed
          · rw [ite_right hZ] at h; have ⟨_, _, h⟩ := goU64' h; have ⟨_, _, h⟩ := goU64' h
            have ⟨_, _, _, h⟩ := goBind h; have ⟨rawN, _, _, h⟩ := goBind h
            let nudge := if rawN < maxAllowed then rawN else maxAllowed
            by_cases hUp : prem > PREM_ZERO
            · rw [ite_left hUp] at h; exact pack (strip_guard (goPureRet h)) (step_of_nudge curMark
                (if curMark + nudge ≤ MAX_PRICE then curMark + nudge else MAX_PRICE)
                maxAllowed nudge isEmpty (minChoice_le rawN maxAllowed) (Or.inl rfl)) feed
            · rw [ite_right hUp] at h; exact pack (strip_guard (goPureRet h)) (step_of_nudge curMark
                (if curMark > nudge + BPS_DEN then curMark - nudge else BPS_DEN)
                maxAllowed nudge isEmpty (minChoice_le rawN maxAllowed) (Or.inr rfl)) feed
    · rw [ite_right hp] at h
      have h := goPureRet h
      have hdead : ¬ ((decide (rawP > 0) && false) = true) := by rw [Bool.and_false]; decide
      rw [ite_right hdead] at h
      by_cases hE : isEmpty = true
      · rw [ite_left hE] at h; exact pack (strip_guard (goPureRet h)) (Or.inr (Or.inl rfl)) feed
      · rw [ite_right hE] at h; have ⟨prem, _, h⟩ := goU64' h
        by_cases hZ : (prem == 0 || prem == PREM_ZERO) = true
        · rw [ite_left hZ] at h; exact pack (strip_guard (goPureRet h)) (Or.inr (Or.inl rfl)) feed
        · rw [ite_right hZ] at h; have ⟨_, _, h⟩ := goU64' h; have ⟨_, _, h⟩ := goU64' h
          have ⟨_, _, _, h⟩ := goBind h; have ⟨rawN, _, _, h⟩ := goBind h
          let nudge := if rawN < maxAllowed then rawN else maxAllowed
          by_cases hUp : prem > PREM_ZERO
          · rw [ite_left hUp] at h; exact pack (strip_guard (goPureRet h)) (step_of_nudge curMark
              (if curMark + nudge ≤ MAX_PRICE then curMark + nudge else MAX_PRICE)
              maxAllowed nudge isEmpty (minChoice_le rawN maxAllowed) (Or.inl rfl)) feed
          · rw [ite_right hUp] at h; exact pack (strip_guard (goPureRet h)) (step_of_nudge curMark
              (if curMark > nudge + BPS_DEN then curMark - nudge else BPS_DEN)
              maxAllowed nudge isEmpty (minChoice_le rawN maxAllowed) (Or.inr rfl)) feed

private theorem exec_byte_ne {acc : AccountView} {s : SvmState} {b : Bool}
    (h : AccountView.isExecutable acc s = .ok b s) (hb : b = true) :
    s.readU8 (acc + ABI.accIsExecutableOffset) ≠ 0 := by
  unfold AccountView.isExecutable at h; rw [bind_ok_iff] at h; rcases h with ⟨byte, s0, hLd, hP⟩
  have hmp := (rawLoadU8_ok_iff (acc + ABI.accIsExecutableOffset) byte s s0).mp hLd
  have hs0 : s0 = s := hmp.2; rw [hs0] at hP; have hp := (pure_ok_iff (byte != 0) b s s).mp hP
  have hbEq : b = (byte != 0) := hp.1; rw [hb, hmp.1] at hbEq; simpa [bne_iff_ne] using hbEq.symm

theorem ewmaOracle_init_pins_authorities (input : Ptr) (s s' : SvmState)
    (h : handleInitEwmaOracle input s = .ok () s') :
    ∃ (cfg ewo perc mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : UInt64) (mode : UInt8)
      (s1 : SvmState),
      s.readU8 (cfg + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧ readPubkey s (AccountView.ownerPtr cfg) = readPubkey s progId ∧ s.readU64 (cfg + ABI.accDataLenOffset) = EwoOff.size ∧ s.readU32 (AccountView.dataPtr cfg + EwoOff.magic) = 0 ∧ s.readU8 (perc + ABI.accIsExecutableOffset) ≠ 0 ∧ readPubkey s (AccountView.keyPtr perc) ≠ readPubkey s progId ∧ mode = s.readU8 (ix.ptr + 2) ∧ verifyEwoPda cfg ewo (s.readU8 (ix.ptr + 1)) progId s = .ok () s1 ∧ readPubkey s1 (AccountView.ownerPtr mkt) = readPubkey s1 (AccountView.keyPtr perc) ∧ s1.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧ s1.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧ s1.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧ readPubkey s1 (AccountView.dataPtr mkt + MktOff.oracleAuth) =
        readPubkey s1 (AccountView.keyPtr ewo) ∧ (mode == MODE_AFTER_HOURS || mode == MODE_TERMINAL) = true := by
  unfold handleInitEwmaOracle at h
  rw [do_bind_pure_ok_iff (PureM.parseIxOnly input)] at h; rcases h with ⟨packed, _, h⟩
  rcases packed with ⟨_, cfg, ix, progId⟩; have ⟨_, h⟩ := goReq h; have ⟨_, h⟩ := goReq h
  have ⟨ewo, _, h⟩ := goPure (PureM.nextCursor cfg) h; have ⟨perc, _, h⟩ := goPure (PureM.nextCursor ewo) h
  have ⟨mkt, _, h⟩ := goPure (PureM.nextCursor perc) h; have ⟨_, _, h⟩ := goPure (PureM.nextCursor mkt) h
  have h := goRaw (goRaw (goRaw (goRaw (goRaw h)))); have ⟨_, h⟩ := goReq h
  have ⟨⟨_, hS, hST⟩, h⟩ := peel_pure_require (PureM.isSigner cfg) h; have hSig := signer_byte_ne hS hST
  have ⟨⟨_, hW, hWT⟩, h⟩ := peel_pure_require (PureM.isWritable cfg) h; have hWrt := writable_byte_ne hW hWT
  have ⟨⟨_, hO, hOT⟩, h⟩ := peel_pure_require (PureM.pubkeyEq (AccountView.ownerPtr cfg) progId) h
  have hOwn := keys_eq_of_pubkeyRequire hO hOT
  have ⟨_, hDL, h⟩ := goPure (PureM.dataLen cfg) h; unfold AccountView.dataLen at hDL
  rw [(do_rawReadU64_ok hDL).1] at h; have ⟨hSz, h⟩ := goReq h; have hSize := beq_eq_of_true hSz
  have h := goU32 h; have ⟨hMagB, h⟩ := goReq h; have hMag := beq_eq_of_true hMagB
  have ⟨⟨_, hE, hET⟩, h⟩ := peel_pure_require (PureM.isExecutable perc) h; have hEx := exec_byte_ne hE hET
  have ⟨neq, hP, h⟩ := goPure (PureM.pubkeyEq (AccountView.keyPtr perc) progId) h
  have ⟨hN, h⟩ := goReq h
  have hneq : neq = false := by cases neq <;> first | rfl | nomatch hN
  have hKeys : readPubkey s (AccountView.keyPtr perc) ≠ readPubkey s progId := by
    have hm := (pubkeyEq_ok_iff (AccountView.keyPtr perc) progId neq s s).mp hP
    rw [hneq] at hm; exact (decide_eq_false_iff_not.mp hm.1.symm)
  have ⟨bump, hBump, h⟩ := goU8' h; have ⟨mode, hMode, h⟩ := goU8' h
  have ⟨_, _, h⟩ := goU8' h; have ⟨_, _, h⟩ := goU8' h
  have ⟨_, _, h⟩ := goU64' h; have ⟨_, _, h⟩ := goU64' h; have ⟨_, _, h⟩ := goU64' h; have ⟨_, _, h⟩ := goU64' h
  have ⟨_, _, h⟩ := goU64' h; have ⟨_, _, h⟩ := goU64' h; have ⟨_, _, h⟩ := goU64' h; have ⟨_, _, h⟩ := goU64' h
  have ⟨_, s1, hV, h⟩ := goBind h
  have ⟨⟨_, hMO, hMOT⟩, h⟩ := peel_pure_require (PureM.pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr perc)) h
  have hMOwn := keys_eq_of_pubkeyRequire hMO hMOT
  have ⟨_, hDL2, h⟩ := goPure (PureM.dataLen mkt) h; unfold AccountView.dataLen at hDL2
  rw [(do_rawReadU64_ok hDL2).1] at h; have ⟨hMSz, h⟩ := goReq h; have hMSize := beq_eq_of_true hMSz
  have h := goU32 h; have ⟨hMM, h⟩ := goReq h; have hMMag := beq_eq_of_true hMM
  have h := goU8 h; have ⟨hStB, h⟩ := goReq h; have hStat := beq_eq_of_true hStB
  have ⟨⟨_, hAu, hAuT⟩, h⟩ :=
    peel_pure_require (PureM.pubkeyEq (AccountView.dataPtr mkt + MktOff.oracleAuth) (AccountView.keyPtr ewo)) h
  have hAuth := keys_eq_of_pubkeyRequire hAu hAuT
  have ⟨hModeB, _⟩ := goReq h; rw [hBump] at hV
  exact ⟨cfg, ewo, perc, mkt, ix, progId, mode, s1, hSig, hWrt, hOwn, hSize, hMag, hEx, hKeys,
    hMode, hV, hMOwn, hMSize, hMMag, hStat, hAuth, hModeB⟩

theorem ewmaOracle_terminal_monotonic (input : Ptr) (s s' : SvmState)
    (h : EwmaOracle.handleCrank input s = .ok () s') :
    ∃ (d : UInt64) (st : UInt8),
      (st == STATE_LIVE || st == STATE_SETTLING) = true ∧ st = s.readU8 (d + EwoOff.state) ∧ (d.toNat + 368 ≤ 2 ^ 64 → ∃ (sC : SvmState),
        s'.readU64 (d + EwoOff.settledPrice) = sC.readU64 (d + EwoOff.settledPrice) ∧ (s'.readU8 (d + EwoOff.state) = sC.readU8 (d + EwoOff.state) ∨
          s'.readU8 (d + EwoOff.state) = STATE_TERMINATED)) := by
  rcases ewmaOracle_crank_price_clamp_and_horizon input s s' h with
    ⟨_, _, _, _, _, _, d, st, _, _, _, _, _, _, _, _, _, hG, hSt, _, _, _, _, _, hD⟩
  refine ⟨d, st, hG, hSt, ?_⟩; intro hw
  rcases hD hw with ⟨_, _, _, _, sC, _, _, _, _, _, _, _, _, hSet, _, _, hByte, _, _, _, _, _, _⟩
  exact ⟨sC, hSet, hByte⟩

theorem limitMatcher_oco_fill_cancels_sibling
    (d oPtr : UInt64) (qOff slot cur : UInt64) (s s' : SvmState) (b : Bool)
    (hAct : s.readU8 (orderPtrAt d slot + OrdOff.active) = 0)
    (h : tryFillOrderSlot d oPtr qOff slot cur s = .ok b s') :
    b = false ∧ s' = s := by
  unfold tryFillOrderSlot at h; rw [bind_ok_iff] at h; rcases h with ⟨act, s1, hLd, h⟩
  have hv := (do_loadU8_ok hLd).1; have hs : s = s1 := Eq.symm (do_loadU8_ok hLd).2; subst hs
  rw [hv, hAct, ite_left (by decide : ((0 : UInt8) == 0) = true)] at h
  have hp := (pure_ok_iff false b s s').mp h; exact ⟨hp.1, hp.2⟩
