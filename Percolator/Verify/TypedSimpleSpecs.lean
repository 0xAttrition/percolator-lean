import Percolator.Verify.TypedKernelSpecs
import Percolator.Layout
import LeanSVM.Verify
import Percolator.Core.SimpleOps
import LeanSVM.Verify.TypedCpiExt

/-!
Record-level facts about successful executions of the typed lifecycle handlers.
Ops 0 and 2 describe memory snapshots. Op 4 covers authority and price validation.
Op 16 includes committed readback when positive PnL remains and the dust sweep is inactive.
Conservation uses natural-number sums to exclude word overflow.
-/
namespace Percolator.Verify.TypedSimpleSpecs

open LeanSVM LeanSVM.Verify LeanSVM.Math
open Percolator.TypedAccounts Percolator.Core.SimpleOps

def Conserved (d : Dex) : Prop :=
  d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat

abbrev zeroDex := Dex.readBytes ByteArray.empty
abbrev zeroMarket := Market.readBytes ByteArray.empty
abbrev zeroHeader := PortfolioHeader.readBytes ByteArray.empty
abbrev zeroLeg := Leg.readBytes ByteArray.empty

private theorem pureOwned (a : AccountView) (p n : UInt64) : PureM (checkOwned a p n) := by
  unfold checkOwned
  exact PureM.bind (PureM.requireKeyEq a.ownerPtr p Err.illegalOwner) fun _ =>
    PureM.bind (PureM.dataLen _) fun _ => PureM.require _ _

private theorem pureMagic (a : AccountView) (p n : UInt64) (m : UInt32) (e : UInt64) :
    PureM (checkOwnedMagic a p n m e) := by
  unfold checkOwnedMagic checkMagic
  exact PureM.bind (pureOwned a p n) fun _ =>
    PureM.bind (PureM.readDataU32 a 0) fun _ => PureM.require _ _

private theorem pureUninit (a : AccountView) (e : UInt64) : PureM (checkUninitErr a e) := by
  unfold checkUninitErr checkMagic
  exact PureM.bind (PureM.readDataU32 a 0) fun _ => PureM.require _ _

local macro "step " h:ident " into " val:rcasesPat ", " st:rcasesPat ", " pf:rcasesPat : tactic =>
  `(tactic| rw [bind_ok_iff] at $h:ident <;>
    obtain ⟨$val:rcasesPat, $st:rcasesPat, $pf:rcasesPat, $h:ident⟩ := $h:ident)

private theorem clock {c m sg ix p k} (b : TxSlotBundle c m sg ix p k)
    {t : SvmState} {slot : UInt64} (h : Core.Kernels.getClockSlot b.sPre = .ok slot t) :
    slot = b.sPre.slot ∧ MemStackOr b.sPre t (fun _ => False) ∧ MathSpecs.StackRoom t 32 := by
  have hClk : getClockSlotWithErr Err.invalidAccountData b.sPre = .ok slot t := by
    simpa only [Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64, u64_add_0] using h
  have hf := getClockSlotWithErr_preserves_bundle b (dirty := [])
    (MemStackOr.refl b.sPre _) (by change 41 ≤ STACK_MEM_HI.toNat; decide)
    (Nat.le_refl _) (by change STACK_MEM_HI.toNat % 8 = 0; decide) hClk
  refine ⟨hf.1, hf.2.2.2.2.2.1, ?_⟩
  unfold MathSpecs.StackRoom
  rw [hf.2.2.1]
  change 32 ≤ (STACK_MEM_HI - 40).toNat ∧ (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat
  decide

private theorem fullFrame {s t : SvmState} {base size : UInt64}
    (h : StructMemWrites base [⟨0, size⟩] s t) :
    MemStackOr s t (inSpan base size) :=
  MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
    cases List.mem_singleton.mp hg
    simpa only [inFieldSpan, u64_add_0] using hx) h

open Lean in
local elab "simplePrivate% " id:ident : term =>
  pure (mkConst (mkPrivateNameCore `Percolator.Core.SimpleOps
    (`Percolator.Core.SimpleOps ++ id.getId)))

private theorem fresh {c m sg ix p k} (b : TxSlotBundle c m sg ix p k)
    {i : Fin k} (nd : b.nonDup i = true) {size : UInt64} (minSize : 4 ≤ size.toNat)
    {t : SvmState}
    (h : (simplePrivate% checkFreshAccount) (b.slotPtr i.val) b.progIdPtr size b.sPre =
      .ok () t) :
    t = b.sPre ∧ metaIsWritable m (b.key i) = true ∧
      ∃ a, c.accts (b.key i) = some a ∧ a.owner = p ∧ a.data.size = size.toNat ∧
        SpanValid (b.dataPtr i.val) size := by
  change (do
    AccountView.requireWritable (b.slotPtr i.val)
    checkOwned (b.slotPtr i.val) b.progIdPtr size
    checkUninitErr (b.slotPtr i.val)) b.sPre = .ok () t at h
  obtain ⟨w, h⟩ := bind_pureM_unit_ok (PureM.requireWritable _ _) h
  obtain ⟨o, h⟩ := bind_pureM_unit_ok (pureOwned _ _ _) h
  obtain ⟨_, a, ha, ho, hs, hv⟩ := b.lift_checkOwned nd (by omega) o
  exact ⟨pureUninit _ _ _ _ _ h, (b.lift_checkWritable nd w).1, a, ha, ho, hs, hv⟩

private theorem size_of_some {c m sg ix p k} (b : TxSlotBundle c m sg ix p k)
    {i : Fin k} {a : ChainAcct} (h : c.accts (b.key i) = some a) :
    (b.acct i).data.size = a.data.size := by
  change (c.acctOrEmpty (b.key i)).data.size = _
  rw [Chain.acctOrEmpty, h]

private theorem fieldFrame {c m sg ix p k} (b : TxSlotBundle c m sg ix p k)
    {i : Fin k} (nd : b.nonDup i = true) {size off width : UInt64}
    {a : ChainAcct} (ha : c.accts (b.key i) = some a) (hs : a.data.size = size.toNat)
    (hv : SpanValid (b.dataPtr i.val) size) {dirty : List Nat} (hi : i.val ∈ dirty)
    {s t : SvmState} (fit : off.toNat + width.toNat ≤ size.toNat)
    (h : StructMemWrites (b.dataPtr i.val) [⟨off, width⟩] s t) :
    MemStackOr s t (b.inDirtyDataSlots dirty) :=
  b.dirty_of_fieldWrite nd hi hv (by simp only [size_of_some b ha, hs, Nat.le_refl]) fit h

/-- Op 14 is permissionless and changes exactly the market's status. -/
theorem handleStartWindDown_spec {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : StartWindDownAccs.Bundle c metas signers ix p,
      let pre := Market.readBytes b.mktAcct.data
      pre.status = STATUS_ACTIVE ∧
      (if b.tx.sPre.slot ≥ pre.lastOracleSlot then b.tx.sPre.slot - pre.lastOracleSlot else 0) >
        pre.maxStaleness ∧
      (∃ a, (commitTx c metas signers t).accts b.mktKey = some a ∧
        a.owner = p ∧ a.data.size = Market.size.toNat ∧
        Market.readBytes a.data = {pre with status := STATUS_WINDDOWN}) ∧
      ∀ key, key ≠ b.mktKey → (c.accts key = none → metaIsWritable metas key = false) →
        (commitTx c metas signers t).accts key = c.accts key := by
  unfold handleStartWindDown at run
  step run into ⟨_, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl⟩ := StartWindDownAccs.unpack_sound bounds unpack
  step run into _, _, status
  obtain ⟨rfl, rfl⟩ := (Market.get_status_ok_iff ..).mp status
  obtain ⟨active, run⟩ := bind_require_ok run
  step run into _, _, getSlot
  obtain ⟨rfl, hClock, _⟩ := clock b.tx getSlot
  step run into _, _, lastSlot
  obtain ⟨rfl, rfl⟩ := (Market.get_lastOracleSlot_ok_iff ..).mp lastSlot
  step run into _, _, maxStale
  obtain ⟨rfl, rfl⟩ := (Market.get_maxStaleness_ok_iff ..).mp maxStale
  obtain ⟨stale, run⟩ := bind_require_ok run
  have readPre := Market.readBytes_eq_read_pre b.tx (b.allNonDup ⟨0, by decide⟩)
    (by simp only [size_of_some b.tx b.mkt_some, b.mkt_size, Nat.le_refl])
  have readClock := Market.read_eq_of_memStackOr b.mkt_spanValid hClock (by simp)
  obtain ⟨after, writes⟩ := Market.read_after_set_status _ _ _ _ b.mkt_spanValid run
  have frame := (hClock.weaken fun _ h => h.elim).trans_same
    (fieldFrame b.tx (b.allNonDup ⟨0, by decide⟩) b.mkt_some b.mkt_size b.mkt_spanValid
      (dirty := [0]) (by decide) (by decide) writes)
  obtain ⟨a, ha, hOwn, hSz, _, readPost⟩ := Market.readBytes_commitTx b.tx rfl frame
    (b.allNonDup ⟨0, by decide⟩) b.mkt_some (by simp only [b.mkt_size, Nat.le_refl]) b.mkt_writable
  have old : b.tx.acct ⟨0, by decide⟩ = b.mktAcct := by
    change c.acctOrEmpty (b.tx.key ⟨0, by decide⟩) = _
    rw [Chain.acctOrEmpty, b.mkt_some]
  rw [old] at readPre
  have clk := readClock
  change Market.read _ (AccountView.dataPtr (b.tx.slotPtr 0)) = _ at clk
  rw [clk, ← readPre] at stale
  change ((Market.read b.tx.sPre (b.tx.dataPtr 0)).status == STATUS_ACTIVE) = true at active
  exact ⟨b, by simpa only [← readPre, beq_iff_eq] using active, of_decide_eq_true stale,
    ⟨a, ha, hOwn.trans b.mkt_owner, hSz.trans (b.mkt_size.trans (congrArg UInt64.toNat market_offsets_rfl.1.symm)),
      readPost.trans (after.trans (by rw [readClock, ← readPre]))⟩,
    fun key hne hNew => b.commit_untouched rfl frame
      (fun i he hm => hne (he.symm.trans (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hm))))) hNew⟩

private theorem fieldWithin {s t : SvmState} {base size off width : UInt64}
    (hv : SpanValid base size) (fit : off.toNat + width.toNat ≤ size.toNat)
    (h : StructMemWrites base [⟨off, width⟩] s t) :
    MemStackOr s t (inSpan base size) :=
  MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
    cases List.mem_singleton.mp hg
    exact hv.inSpan_sub fit hx) h

private theorem keyAfter {c m sg ix p k} (b : TxSlotBundle c m sg ix p k)
    {i j : Fin k} (ni : b.nonDup i = true) (nj : b.nonDup j = true) {sz : UInt64}
    (hsz : sz.toNat ≤ (b.acct i).data.size)
    {t : SvmState} (frame : MemStackOr b.sPre t (inSpan (b.dataPtr i.val) sz)) :
    readPubkey t (AccountView.keyPtr (b.slotPtr j.val)) = b.key j := by
  have hf : MemStackOr b.sPre t (b.inDirtyDataSlots [i.val]) := frame.weaken
    (fun _ hx => ⟨i, by simp, ni, by
      unfold inSpan at hx
      unfold inSpanNat
      omega⟩)
  exact (b.slot_hdr_info_of_unchanged nj (b.hdr_unchanged_of_inDirtyDataSlots hf nj)).1

private theorem legsZero {base : UInt64} {s t : SvmState}
    (hv : SpanValid base PflOff.size) (h : zeroWordsRun base (PflOff.size >>> 3) s = .ok () t)
    (j : Nat) (hj : j < portfolioLayout.count.toNat) :
    portfolioLayout.readSlot t base (UInt64.ofNat j) = zeroLeg := by
  obtain ⟨_, _, _, _, z8, _, _, z64, zKey⟩ :=
    zeroInit_all_zero_fields _ _ hv (by decide) h
  let start : UInt64 := 144 + UInt64.ofNat j * 104
  have hj8 : j < 8 := hj
  have hStart : start.toNat = 144 + j * 104 := by
    unfold start
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
    simp only [show (144 : UInt64).toNat = 144 from rfl, show (104 : UInt64).toNat = 104 from rfl]
    rw [Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show j * 104 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 144 + j * 104 < 2 ^ 64 by omega)]
  change Leg.read t (base + PortfolioHeader.size + UInt64.ofNat j * Leg.size) = zeroLeg
  rw [UInt64.add_assoc]
  change Leg.read t (base + start) = zeroLeg
  unfold Leg.read zeroLeg Leg.readBytes
  simp only [UInt64.add_assoc]
  have fit (off : UInt64) (w : Nat) (hf : off.toNat + w ≤ 104) :
      (start + off).toNat + w ≤ PflOff.size.toNat := by
    rw [UInt64.toNat_add, hStart, Nat.mod_eq_of_lt (by omega)]
    change _ ≤ 976
    omega
  have r8 (off : UInt64) (hf : off.toNat + 1 ≤ 104) := z8 (start + off) (fit off 1 hf)
  have r64 (off : UInt64) (hf : off.toNat + 8 ≤ 104) := z64 (start + off) (fit off 8 hf)
  have rk (off : UInt64) (hf : off.toNat + 32 ≤ 104) := zKey (start + off) (fit off 32 hf)
  simp (discharger := decide) only [r8, r64, rk]
  rfl

private theorem headerZero {base : Ptr} {s t : SvmState} (hv : SpanValid base PflOff.size)
    (h : zeroWordsRun base (PflOff.size >>> 3) s = .ok () t) :
    PortfolioHeader.read t base = zeroHeader := by
  obtain ⟨_, _, _, _, z8, _, z32, z64, zKey⟩ :=
    zeroInit_all_zero_fields _ _ hv (by decide) h
  unfold PortfolioHeader.read zeroHeader PortfolioHeader.readBytes
  simp (discharger := decide) only [z8, z32, z64, zKey]
  rfl

/-- Op 5 pins the owner and DEX, clears every header field and all eight leg records,
and preserves the DEX account byte-for-byte. -/
theorem handleInitPortfolio_spec {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p,
      b.ownerKey ∈ signers ∧
      (∃ a, (commitTx c metas signers t).accts b.pflKey = some a ∧
        a.owner = p ∧ a.data.size = portfolioLayout.totalSize.toNat ∧
        PortfolioHeader.readBytes a.data =
          {zeroHeader with magic := MAGIC_PORTFOLIO, dex := b.dexKey, owner := b.ownerKey} ∧
        ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = zeroLeg) ∧
      ∀ key, key ≠ b.pflKey → (c.accts key = none → metaIsWritable metas key = false) →
        (commitTx c metas signers t).accts key = c.accts key := by
  unfold handleInitPortfolio at run
  step run into ⟨_, _, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitPortfolioAccs.unpack_sound bounds unpack
  step run into ⟨⟩, _, checkDex
  let d : Fin 3 := 0
  let f : Fin 3 := 1
  let o : Fin 3 := 2
  have nd := b.allNonDup
  obtain ⟨rfl, oldDex, hd, _, _, _, _⟩ := b.tx.lift_checkOwnedMagic (nd d) (by decide) checkDex
  step run into ⟨⟩, _, checkPfl
  obtain ⟨rfl, writable, old, hOld, hProg, size, hv⟩ := fresh b.tx (nd f) (by decide) checkPfl
  have hs : PflOff.size.toNat ≤ (b.tx.acct f).data.size := by simp only [size_of_some b.tx hOld, size, Nat.le_refl]
  have arr := portfolioLayout.frame_of_spanValid hv
  have hh := portfolioLayout.hdr_spanValid arr
  step run into ⟨⟩, s0, zero
  step run into ⟨⟩, s1, magic
  step run into ⟨⟩, s2, dex
  have ⟨w0, _, _, _, _, _, _, _, _⟩ := zeroInit_all_zero_fields _ _ hv (by decide) zero
  obtain ⟨m1, w1⟩ := PortfolioHeader.read_after_set_magic _ _ _ _ hh magic
  obtain ⟨dd, dn⟩ := b.tx.data_disj_keyPtr (nd f) (nd d)
    (off := PortfolioHeader.dexOff) (Nat.le_trans (by decide) hs)
  obtain ⟨m2, w2⟩ := PortfolioHeader.read_after_copy_dex _ _ _ _ hh dd dn dex
  obtain ⟨od, on⟩ := b.tx.data_disj_keyPtr (nd f) (nd o)
    (off := PortfolioHeader.ownerOff) (Nat.le_trans (by decide) hs)
  obtain ⟨m3, w3⟩ := PortfolioHeader.read_after_copy_owner _ _ _ _ hh od on run
  have a0 := fullFrame w0
  have a1 := a0.trans_same (fieldWithin hv (by decide) w1)
  have a2 := a1.trans_same (fieldWithin hv (by decide) w2)
  rw [m2, m1, headerZero hv zero, keyAfter b.tx (nd f) (nd d) hs a1,
    keyAfter b.tx (nd f) (nd o) hs a2] at m3
  have frame := (fieldFrame b.tx (nd f) hOld size hv (dirty := [1]) (by decide) (by decide) w0).trans_same
    ((fieldFrame b.tx (nd f) hOld size hv (by decide) (by decide) w1).trans_same
      ((fieldFrame b.tx (nd f) hOld size hv (by decide) (by decide) w2).trans_same
        (fieldFrame b.tx (nd f) hOld size hv (by decide) (by decide) w3)))
  obtain ⟨a, ha, hOwn, hSz, _, hdr, slots, _⟩ := portfolioLayout.readBytes_commitTx b.tx rfl
    frame (nd f) hOld (by rw [size]; decide) writable
  have legFrame := ((fieldWithin hh (by decide) w1).trans_same
    ((fieldWithin hh (by decide) w2).trans_same (fieldWithin hh (by decide) w3)))
  refine ⟨b, b.owner_signer, ⟨a, ha, hOwn.trans hProg,
    hSz.trans (size.trans (congrArg UInt64.toNat portfolioLayout_totalSize.symm)),
    hdr.trans m3, ?_⟩, ?_⟩
  · intro j hj
    rw [slots j hj, ← legsZero hv zero j hj]
    have hj' : (UInt64.ofNat j).toNat < portfolioLayout.count.toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj
    exact Leg.read_eq_of_memStackOr (portfolioLayout.slot_spanValid arr hj') legFrame
      (fun _ hSlot hHdr => not_inSpan_of_spansDisjoint
        (portfolioLayout.hdr_disj_slot arr hj') hSlot hHdr)
  · intro key hne hNew
    exact b.commit_untouched rfl frame
      (fun i he hm => hne (he.symm.trans
        (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hm))))) hNew

private theorem readMatcherClear {base : Ptr} {s t : SvmState}
    (hv : SpanValid base PortfolioHeader.size)
    (w : StructMemWrites base [⟨PortfolioHeader.matcherCtxOff, 32⟩] s t)
    (z : readPubkey t (base + PortfolioHeader.matcherCtxOff) = Pubkey.zero) :
    PortfolioHeader.read t base = {PortfolioHeader.read s base with matcherCtx := Pubkey.zero} := by
  unfold PortfolioHeader.read
  dsimp only
  rw [z]
  congr 1
  · exact readU32_after_write w hv (by decide) (by decide) (by decide)
  · exact readU8_after_write w hv (by decide) (by decide) (by decide)
  · exact readU64_after_write w hv (by decide) (by decide) (by decide)
  · exact readU64_after_write w hv (by decide) (by decide) (by decide)
  · exact readPubkey_after_write w hv (by decide) (by decide) (by decide)
  · exact readPubkey_after_write w hv (by decide) (by decide) (by decide)
  · exact readU64_after_write w hv (by decide) (by decide) (by decide)
  · exact readU64_after_write w hv (by decide) (by decide) (by decide)
  · exact readU64_after_write w hv (by decide) (by decide) (by decide)

/-- Op 22 preserves every other header field and every leg. The third account,
when present, supplies the new matcher key. -/
theorem handleSetPortfolioMatcher_spec {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.SetPortfolioMatcherBaseAccs.Bundle c metas signers ix p,
      ∃ old, c.accts b.pflKey = some old ∧
        (PortfolioHeader.readBytes old.data).owner = b.ownerKey ∧ b.ownerKey ∈ signers ∧
        ∃ a, (commitTx c metas signers t).accts b.pflKey = some a ∧
          a.owner = p ∧ a.data.size = portfolioLayout.totalSize.toNat ∧
          PortfolioHeader.readBytes a.data = {PortfolioHeader.readBytes old.data with
            matcherCtx := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero} ∧
          portfolioLayout.slotListBytes a.data = portfolioLayout.slotListBytes old.data ∧
          ∀ key, key ≠ b.pflKey → (c.accts key = none → metaIsWritable metas key = false) →
            (commitTx c metas signers t).accts key = c.accts key := by
  unfold handleSetPortfolioMatcher at run
  step run into ⟨_, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.SetPortfolioMatcherBaseAccs.unpack_sound bounds unpack
  let f : Fin 2 := 0
  let o : Fin 2 := 1
  step run into ⟨⟩, _, chkW
  obtain ⟨writable, rfl⟩ := b.tx.lift_checkWritable (b.allNonDup f) chkW
  step run into ⟨⟩, _, chkM
  obtain ⟨rfl, old, hold, hProg, size, _, hv⟩ :=
    b.tx.lift_checkOwnedMagic (b.allNonDup f) (by decide) chkM
  step run into ⟨⟩, _, chkO
  obtain ⟨auth, rfl⟩ := (PortfolioHeader.require_owner_ok_iff ..).mp chkO
  have sz : PflOff.size.toNat ≤ (b.tx.acct f).data.size := by
    simp only [size_of_some b.tx hold, size, Nat.le_refl]
  have readPre := PortfolioHeader.readBytes_eq_read_pre b.tx (b.allNonDup f)
    (Nat.le_trans (by decide) sz)
  have oldEq : b.tx.acct f = old := by change c.acctOrEmpty _ = _; rw [Chain.acctOrEmpty, hold]
  rw [oldEq] at readPre
  have hAuth : (PortfolioHeader.readBytes old.data).owner = b.ownerKey := by
    rw [readPre]
    change (PortfolioHeader.read b.tx.sPre (AccountView.dataPtr (b.tx.slotPtr 0))).owner =
      b.tx.key o
    rw [auth]
    change readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr o.val)) = b.tx.key o
    exact b.tx.lift_read_keyPtr (b.allNonDup o)
  step run into count, _, getCount
  have countPre : count = UInt64.ofNat metas.length := by
    change rawLoadU64 ACC_MEM_LO b.tx.sPre = .ok count _ at getCount
    rw [((rawLoadU64_ok_iff ..).mp getCount).1, b.tx.validInput.numAccsEq,
      TxSlotBundle.specs, txAccSpecs_length]
  have rSame := PureM.numAccounts ACC_MEM_LO _ _ _ getCount
  subst rSame
  have arr := portfolioLayout.frame_of_spanValid hv
  have hh := portfolioLayout.hdr_spanValid arr
  suffices result :
      PortfolioHeader.read t b.pflData = {PortfolioHeader.readBytes old.data with
        matcherCtx := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero} ∧
      StructMemWrites b.pflData [⟨PortfolioHeader.matcherCtxOff, 32⟩] b.tx.sPre t by
    obtain ⟨readPost, writes⟩ := result
    have frame := fieldFrame b.tx (b.allNonDup f) hold size hv
      (dirty := [0]) (by decide) (by decide) writes
    obtain ⟨a, ha, hOwn, hSz, _, ar, _, legs⟩ :=
      portfolioLayout.readBytes_commitTx b.tx rfl frame (b.allNonDup f) hold
        (by rw [size]; decide) writable
    obtain ⟨_, _, before⟩ := portfolioLayout.readBytes_pre b.tx (b.allNonDup f) sz
    rw [oldEq] at before
    refine ⟨b, old, hold, hAuth, b.owner_signer, a, ha, hOwn.trans hProg,
      hSz.trans (size.trans (congrArg UInt64.toNat portfolioLayout_totalSize.symm)),
      ar.trans readPost, ?_, ?_⟩
    · rw [legs, before]
      exact portfolioLayout.slotList_after_header_write arr
        (fun g hg => by cases List.mem_singleton.mp hg; decide) writes
    · intro key hne hNew
      exact b.commit_untouched rfl frame
        (fun i he hm => hne (he.symm.trans
          (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hm))))) hNew
  have countLen : count.toNat = metas.length := by
    rw [countPre, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := bounds.1; omega)]
  split at run
  · rename_i bindMatcher
    have h3 : 3 ≤ metas.length := by
      have hc := UInt64.le_iff_toNat_le.mp bindMatcher
      rw [countLen] at hc
      exact hc
    let bx := mkCanonBundle (progId := p) bounds h3
    let f' : Fin 3 := 0
    let j : Fin 3 := 2
    step run into _, _, cursor
    change AccountView.nextCursor (bx.slotPtr 1) bx.sPre = .ok _ _ at cursor
    rw [bx.nextCursor_at (i := 1) (by omega)] at cursor
    cases cursor
    step run into nd, _, chk
    obtain ⟨rfl, rfl⟩ := (isNonDupAcc_ok_iff ..).mp chk
    obtain ⟨nonDup, run⟩ := bind_require_ok run
    have ndj : bx.nonDup j = true := (lift_requireNonDup_canon bounds h3 j
      (progId := p) ((requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mpr
        ⟨beq_iff_eq.mp nonDup, rfl⟩)).2
    have ndf : bx.nonDup f' = true := by
      have hn := b.tx.hNonDup f (b.allNonDup f)
      exact congrArg (!·) hn
    obtain ⟨disj, nw⟩ := bx.data_disj_keyPtr ndf ndj
      (off := PortfolioHeader.matcherCtxOff) (Nat.le_trans (by decide) sz)
    obtain ⟨readPost, writes⟩ := PortfolioHeader.read_after_copy_matcherCtx _ _ _ _ hh disj nw run
    refine ⟨?_, writes⟩
    change PortfolioHeader.read t (b.tx.dataPtr f.val) = _
    have rp := readPre
    change PortfolioHeader.readBytes old.data = PortfolioHeader.read bx.sPre (b.tx.dataPtr f.val) at rp
    rw [readPost, ← rp, bx.lift_read_keyPtr ndj]
    simp [TxSlotBundle.key, TxSlotBundle.accMeta, List.getElem?_eq_getElem (show 2 < metas.length by omega), j]
  · rename_i clearMatcher
    have h2 : metas.length ≤ 2 := by
      have hc := UInt64.lt_iff_toNat_lt.mp ((show count < 3 from UInt64.not_le.mp clearMatcher))
      rw [countLen] at hc
      exact Nat.le_of_lt_succ hc
    have hz := hh.subspan (off := PortfolioHeader.matcherCtxOff) (subSz := 32) (by decide)
    obtain ⟨w, _, _, _, _, _, _, _, z⟩ :=
      zeroInit_all_zero_fields _ 32 hz (by decide) run
    have writes : StructMemWrites (b.tx.dataPtr f.val) [⟨PortfolioHeader.matcherCtxOff, 32⟩] b.tx.sPre t :=
      MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
        cases List.mem_singleton.mp hg
        exact ⟨⟨PortfolioHeader.matcherCtxOff, 32⟩, List.mem_singleton.mpr rfl,
          by simpa only [inFieldSpan, u64_add_0] using hx⟩) w
    refine ⟨?_, writes⟩
    have zk := z 0 (by decide)
    rw [u64_add_0] at zk
    have hnone : metas[2]? = none := List.getElem?_eq_none (by omega)
    change PortfolioHeader.read t (b.tx.dataPtr f.val) = _
    change readPubkey t (b.tx.dataPtr f.val + PortfolioHeader.matcherCtxOff) = _ at zk
    rw [hnone, readPre]
    exact readMatcherClear hh writes zk


private theorem slotDirty {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k)
    {i : Fin k} (nd : b.nonDup i = true) {sz : UInt64} {dirty : List Nat} (hi : i.val ∈ dirty)
    (hs : sz.toNat ≤ (b.acct i).data.size) {x : UInt64}
    (hx : inSpan (b.dataPtr i.val) sz x) : b.inDirtyDataSlots dirty x := by
  refine ⟨i, hi, nd, ?_⟩
  unfold inSpan at hx
  unfold inSpanNat
  omega

private theorem accountEq {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k)
    {i : Fin k} {a : ChainAcct} (ha : c.accts (b.key i) = some a) : b.acct i = a := by
  change c.acctOrEmpty (b.key i) = a
  rw [Chain.acctOrEmpty, ha]

local macro "getField " h:ident " via " spec:ident : tactic =>
  `(tactic| (step $h:ident into val, st, readField
             obtain ⟨eqVal, eqState⟩ := ($spec:ident _ _ _ _).mp readField
             subst val
             subst st))

private theorem sweep_inactive {d m : Ptr} {s t : SvmState}
    (h : (Market.read s m).totalPosPnl ≠ 0)
    (run : Percolator.Core.Kernels.sweepResolvedDust d m s = .ok () t) : t = s := by
  have eq : Percolator.Core.Kernels.sweepResolvedDust d m s = .ok () t := run
  -- The first branch reads only totalPosPnl.
  have hg : Market.get_totalPosPnl m s = .ok (Market.read s m).totalPosPnl s :=
    (Market.get_totalPosPnl_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩
  change ((Market.get_totalPosPnl m >>= _) s = .ok () t) at eq
  change SolanaM.bind (Market.get_totalPosPnl m) _ s = .ok () t at eq
  unfold SolanaM.bind at eq
  rw [hg] at eq
  simpa only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, pure_ok_iff, true_and] using eq

private theorem min_lt (a b : UInt64) : (if a < b then a else b) = min a b := by
  by_cases h : a < b
  · simp only [h, ↓reduceIte, UInt64.min_def, UInt64.le_of_lt h]
  · by_cases e : a = b
    · subst b; simp [UInt64.min_def]
    · have hn : ¬ a ≤ b := fun he => h (UInt64.lt_of_le_of_ne he e)
      simp only [h, hn, ↓reduceIte, UInt64.min_def]

/-- Op 16 requires a wind-down market with no OI, raw basis or active legs.
When positive PnL remains, resolution records the payout ratio and preserves the DEX. -/
theorem handleResolveMarket_spec {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix p,
      ∃ d m, c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧
        let before := Market.readBytes m.data
        before.dex = b.dexKey ∧ before.status = STATUS_WINDDOWN ∧
        before.oiLong = 0 ∧ before.oiShort = 0 ∧ before.rawBasisLong = 0 ∧
        before.rawBasisShort = 0 ∧ before.activeLegs = 0 ∧
        (before.totalPosPnl ≠ 0 →
          ∃ d' m', (commitTx c metas signers t).accts b.dexKey = some d' ∧
            (commitTx c metas signers t).accts b.mktKey = some m' ∧
            Dex.readBytes d'.data = Dex.readBytes d.data ∧
            Market.readBytes m'.data = { before with
              status := STATUS_RESOLVED
              resolvedNum := min before.realizedPool before.totalPosPnl
              resolvedDen := before.totalPosPnl
              insFronted := 0 }) := by
  unfold handleResolveMarket at run
  step run into ⟨_, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.ResolveMarketAccs.unpack_sound bounds unpack
  let i : Fin 2 := 0
  let j : Fin 2 := 1
  have ni := b.allNonDup i
  have nj := b.allNonDup j
  step run into ⟨⟩, _, chkD
  obtain ⟨rfl, d, hd, _, sd, _, vd⟩ := b.tx.lift_checkOwnedMagic ni (by decide) chkD
  step run into ⟨⟩, _, chkM
  obtain ⟨rfl, m, hm, _, sm, _, vm⟩ := b.tx.lift_checkOwnedMagic nj (by decide) chkM
  have ds : Dex.size.toNat ≤ (b.tx.acct i).data.size := by
    simp only [accountEq b.tx hd, sd, Nat.le_refl]
  have ms : Market.size.toNat ≤ (b.tx.acct j).data.size := by
    simp only [accountEq b.tx hm, sm, Nat.le_refl]
  have dp := Dex.readBytes_eq_read_pre b.tx ni ds
  have mp := Market.readBytes_eq_read_pre b.tx nj ms
  rw [accountEq b.tx hd] at dp
  rw [accountEq b.tx hm] at mp
  have disj := b.tx.lift_disj_data (by decide : i ≠ j) ni nj ds ms
  step run into ⟨⟩, _, chkKey
  obtain ⟨mdl, rfl⟩ := (Market.require_dex_ok_iff _ _ _ _ _).mp chkKey
  getField run via Market.get_status_ok_iff
  obtain ⟨wind, run⟩ := bind_require_ok run
  getField run via Market.get_oiLong_ok_iff
  getField run via Market.get_oiShort_ok_iff
  getField run via Market.get_rawBasisLong_ok_iff
  getField run via Market.get_rawBasisShort_ok_iff
  getField run via Market.get_activeLegs_ok_iff
  obtain ⟨flat, run⟩ := bind_require_ok run
  getField run via Market.get_realizedPool_ok_iff
  getField run via Market.get_totalPosPnl_ok_iff
  step run into ⟨⟩, s1, setNum
  step run into ⟨⟩, s2, setDen
  step run into ⟨⟩, s3, setStatus
  step run into ⟨⟩, s4, clearFront
  obtain ⟨rf1, w1⟩ := Market.read_after_set_resolvedNum _ _ _ _ vm setNum
  obtain ⟨rf2, w2⟩ := Market.read_after_set_resolvedDen _ _ _ _ vm setDen
  obtain ⟨rf3, w3⟩ := Market.read_after_set_status _ _ _ _ vm setStatus
  obtain ⟨rf4, w4⟩ := Market.read_after_set_insFronted _ _ _ _ vm clearFront
  have beforeSweep := (fieldWithin vm (by decide) w1).trans_same
    ((fieldWithin vm (by decide) w2).trans_same
      ((fieldWithin vm (by decide) w3).trans_same (fieldWithin vm (by decide) w4)))
  have dexSame := Dex.read_eq_of_memStackOr vd beforeSweep
    (fun _ hdx hmx => not_inSpan_of_spansDisjoint disj hmx hdx)
  have market4 : Market.read s4 (b.tx.dataPtr j.val) =
      { Market.readBytes m.data with
        status := STATUS_RESOLVED
        insFronted := 0
        resolvedNum := min (Market.readBytes m.data).realizedPool (Market.readBytes m.data).totalPosPnl
        resolvedDen := (Market.readBytes m.data).totalPosPnl } := by
    simp only [rf4, rf3, rf2, rf1, mp, min_lt]
    rfl
  have authEq : (Market.readBytes m.data).dex = b.dexKey := by
    rw [mp]
    change readPubkey b.tx.sPre (b.tx.dataPtr j.val + Market.dexOff) = b.tx.key i
    have h : readPubkey b.tx.sPre (b.tx.dataPtr j.val + Market.dexOff) =
        readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr i.val)) := mdl
    rw [h]
    exact b.tx.lift_read_keyPtr ni
  have windEq : (Market.readBytes m.data).status = STATUS_WINDDOWN := by
    rw [mp]; exact beq_iff_eq.mp wind
  have flatEq : let old := Market.readBytes m.data
      old.oiLong = 0 ∧ old.oiShort = 0 ∧ old.rawBasisLong = 0 ∧ old.rawBasisShort = 0 ∧
        old.activeLegs = 0 := by
    dsimp only
    rw [mp]
    rw [show b.tx.dataPtr j.val = AccountView.dataPtr (b.tx.slotPtr 1) from rfl]
    simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using flat
  refine ⟨b, d, m, hd, hm, authEq, windEq, flatEq.1, flatEq.2.1, flatEq.2.2.1,
    flatEq.2.2.2.1, flatEq.2.2.2.2, ?_⟩
  intro hPnl
  have eq := sweep_inactive (m := b.tx.dataPtr j.val) (by rwa [market4]) run
  subst t
  have frame := beforeSweep.weaken fun _ h => slotDirty b.tx nj (dirty := [1]) (by decide) ms h
  obtain ⟨d', hd', _, _, _, dRead⟩ := Dex.readBytes_commitTx b.tx rfl frame ni hd
    (by simp only [sd, Nat.le_refl]) b.dex_writable
  obtain ⟨m', hm', _, _, _, mRead⟩ := Market.readBytes_commitTx b.tx rfl frame nj hm
    (by simp only [sm, Nat.le_refl]) b.mkt_writable
  exact ⟨d', m', hd', hm', dRead.trans (dexSame.trans dp.symm), mRead.trans market4⟩


/-- Op 4 accepts updates only from the market's stored oracle signer and requires
a strictly newer slot. The stored price bounds apply to the requested price. -/
theorem handleUpdateOracle_spec {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p,
      ∃ old, c.accts b.mktKey = some old ∧
        let before := Market.readBytes old.data
        before.oracleAuth = b.oracleAuthKey ∧ b.oracleAuthKey ∈ signers ∧
        before.status = STATUS_ACTIVE ∧ before.lastOracleSlot < c.slot ∧
        ∃ clockState, MemStackOr b.tx.sPre clockState (fun _ => False) ∧
          let price := clockState.readU64 (afterAccsPtr ACC_MEM_LO b.tx.specs + 8 + 1)
          let oldPrice := before.markPrice
          let distance := if price ≥ oldPrice then price - oldPrice else oldPrice - price
          let limit := if c.slot == before.lastOracleSlot + 1 && before.maxMoveBps > 1
            then before.maxMoveBps >>> 1 else before.maxMoveBps
          0 < price ∧ price ≤ MAX_PRICE ∧
          (¬ (before.oiLong = 0 ∧ before.oiShort = 0 ∧
              before.rawBasisLong = 0 ∧ before.rawBasisShort = 0) →
            distance.toNat ≤ oldPrice.toNat * limit.toNat / BPS_DEN.toNat) := by
  unfold handleUpdateOracle at run
  step run into ⟨_, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.UpdateOracleAccs.unpack_sound bounds unpack
  obtain ⟨_, run⟩ := bind_require_ok run
  let i : Fin 2 := 0
  let j : Fin 2 := 1
  step run into ⟨⟩, _, sig
  obtain ⟨signer, rfl⟩ := b.tx.lift_checkSigner (b.allNonDup j) sig
  step run into ⟨⟩, _, wrt
  obtain ⟨_, rfl⟩ := b.tx.lift_checkWritable (b.allNonDup i) wrt
  step run into ⟨⟩, _, owned
  obtain ⟨rfl, old, hOld, _, size, _, hv⟩ :=
    b.tx.lift_checkOwnedMagic (b.allNonDup i) (by decide) owned
  have pre := Market.readBytes_eq_read_pre b.tx (b.allNonDup i)
    (by simp only [accountEq b.tx hOld, size, Nat.le_refl])
  rw [accountEq b.tx hOld] at pre
  getField run via Market.get_status_ok_iff
  obtain ⟨active, run⟩ := bind_require_ok run
  step run into ⟨⟩, _, req
  obtain ⟨auth, rfl⟩ := (Market.require_oracleAuth_ok_iff _ _ _ _ _).mp req
  step run into _, s, getSlot
  obtain ⟨rfl, fr, room⟩ := clock b.tx getSlot
  getField run via Market.get_lastOracleSlot_ok_iff
  obtain ⟨freshSlot, run⟩ := bind_require_ok run
  have same := Market.read_eq_of_memStackOr hv fr (by simp)
  refine ⟨b, old, hOld, ?_, signer, ?_, ?_, s, fr, ?_⟩
  · rw [pre]
    change readPubkey b.tx.sPre (b.tx.dataPtr i.val + Market.oracleAuthOff) = b.tx.key j
    have h : readPubkey b.tx.sPre (b.tx.dataPtr i.val + Market.oracleAuthOff) =
        readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr j.val)) := auth
    rw [h]
    exact b.tx.lift_read_keyPtr (b.allNonDup j)
  · rw [pre]
    exact beq_iff_eq.mp active
  · rw [pre, ← same]
    change (Market.read s (AccountView.dataPtr (b.tx.slotPtr 0))).lastOracleSlot < b.tx.sPre.slot
    exact of_decide_eq_true freshSlot

  · step run into newPrice, _, loadPrice
    obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp loadPrice
    step run into _, _, loadSign
    obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp loadSign
    step run into _, _, loadFund
    obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp loadFund
    obtain ⟨priceBounds, run⟩ := bind_require_ok run
    obtain ⟨pos, capped⟩ := (Bool.and_eq_true _ _).mp priceBounds
    refine ⟨of_decide_eq_true pos, of_decide_eq_true capped, ?_⟩
    getField run via Market.get_markPrice_ok_iff
    getField run via Market.get_oiLong_ok_iff
    getField run via Market.get_oiShort_ok_iff
    getField run via Market.get_rawBasisLong_ok_iff
    getField run via Market.get_rawBasisShort_ok_iff
    rw [pre, ← same]
    rw [show b.tx.dataPtr i.val = AccountView.dataPtr (b.tx.slotPtr 0) from rfl]
    intro loaded
    have hF : ∀ (a b c d : UInt64), ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) →
        (a == 0 && b == 0 && c == 0 && d == 0) = false := by
      intro a b c d hne
      cases hc : (a == 0 && b == 0 && c == 0 && d == 0)
      · rfl
      · exact False.elim (hne (by simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using hc))
    rw [ite_eq_right (fun hc => False.elim (by rw [hF _ _ _ _ loaded] at hc; cases hc))] at run
    getField run via Market.get_maxMoveBps_ok_iff
    step run into q, mState, computed
    obtain ⟨priceGuard, _⟩ := bind_require_ok run
    have qValue := (MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ (room.mono (by decide)) computed).2.1
    have le := UInt64.le_iff_toNat_le.mp (of_decide_eq_true priceGuard)
    rw [qValue] at le
    exact le

private theorem headerSpan {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k)
    {i : Fin k} (nd : b.nonDup i = true) : SpanValid (b.slotPtr i.val) 88 := by
  obtain ⟨lo, hi, _⟩ := b.slot_info nd
  have h : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by change (b.slotPtr i.val).toNat + 88 < 2 ^ 64; omega⟩

private theorem lamportsSlot {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k)
    {i : Fin k} (nd : b.nonDup i = true) {s t : SvmState} {amount : UInt64}
    (h : AccountView.setLamports (b.slotPtr i.val) amount s = .ok () t) :
    t.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) = amount ∧
      MemStackOr s t (inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8) := by
  change storeU64 (b.slotPtr i.val) ABI.accLamportsOffset amount s = .ok () t at h
  obtain ⟨read, writes⟩ := storeU64_at_spec (headerSpan b nd) (by decide) h
  exact ⟨read, MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
    cases List.mem_singleton.mp hg
    exact hx) writes⟩

private theorem committedLamports {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k)
    {i : Fin k} (nd : b.nonDup i = true) (writable : metaIsWritable metas (b.key i) = true)
    (t : SvmState) :
    ∃ a, (commitTx c metas sg t).accts (b.key i) = some a ∧
      a.lamports = t.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) := by
  have h := commitTx_writable_at_slot c metas sg t writable
    (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i nd)
  exact ⟨_, h, rfl⟩

private theorem flatPres (base idx : UInt64) {s t : SvmState}
    (h : Percolator.Core.Kernels.checkAllLegsFlatLoop base idx s = .ok () t) : t = s := by
  suffices aux : ∀ n i, (MAX_LEGS - i).toNat = n →
      Percolator.Core.Kernels.checkAllLegsFlatLoop base i s = .ok () t → t = s from
    aux (MAX_LEGS - idx).toNat idx rfl h
  intro n
  induction n with
  | zero =>
    intro i hn h
    unfold Percolator.Core.Kernels.checkAllLegsFlatLoop at h
    split at h
    · exact ((pure_ok_iff _ _ _ _).mp h).2
    · rename_i hlt
      have hltN : i.toNat < MAX_LEGS.toNat :=
        Nat.lt_of_not_ge (fun hc => hlt (UInt64.le_iff_toNat_le.mpr hc))
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hltN))] at hn
      omega
  | succ k ih =>
    intro i hn h
    unfold Percolator.Core.Kernels.checkAllLegsFlatLoop at h
    split at h
    · exact ((pure_ok_iff _ _ _ _).mp h).2
    · rename_i hlt
      dsimp only at h
      getField h via Leg.get_active_ok_iff
      getField h via Leg.get_side_ok_iff
      obtain ⟨_, h⟩ := bind_require_ok h
      refine ih (i + 1) ?_ h
      have hltN : i.toNat < MAX_LEGS.toNat :=
        Nat.lt_of_not_ge (fun hc => hlt (UInt64.le_iff_toNat_le.mpr hc))
      have hmax : MAX_LEGS.toNat = 8 := rfl
      have hadd : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hle : i + 1 ≤ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by rw [hadd, hmax]; omega)
      have hlei : i ≤ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by rw [hmax]; omega)
      rw [UInt64.toNat_sub_of_le MAX_LEGS i hlei] at hn
      rw [UInt64.toNat_sub_of_le MAX_LEGS (i + 1) hle, hadd]
      omega

private theorem closeTail {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k)
    {i j : Fin k} (ni : b.nonDup i = true) (nj : b.nonDup j = true) (hne : i ≠ j)
    (wi : metaIsWritable metas (b.key i) = true) (wj : metaIsWritable metas (b.key j) = true)
    {size : UInt64} (hv : SpanValid (b.dataPtr i.val) size) (halign : size.toNat % 8 = 0)
    (hsize : size.toNat ≤ (b.acct i).data.size) (fit : 4 ≤ size.toNat)
    {t : SvmState}
    (run : (do
      zeroWordsRun (b.dataPtr i.val) (size >>> 3)
      PortfolioHeader.set_magic (b.dataPtr i.val) MAGIC_CLOSED
      let funds ← AccountView.lamports (b.slotPtr i.val)
      let destFunds ← AccountView.lamports (b.slotPtr j.val)
      AccountView.setLamports (b.slotPtr j.val) (← checkedAdd64 destFunds funds)
      AccountView.setLamports (b.slotPtr i.val) 0) b.sPre = .ok () t) :
    ∃ src dst, (commitTx c metas sg t).accts (b.key i) = some src ∧
      (commitTx c metas sg t).accts (b.key j) = some dst ∧ src.lamports = 0 ∧
      dst.lamports.toNat = (b.acct i).lamports.toNat + (b.acct j).lamports.toNat := by
  step run into ⟨⟩, s0, zero
  step run into ⟨⟩, s1, magic
  have ⟨w0, _, _, _, _, _, _, _, _⟩ := zeroInit_all_zero_fields _ _ hv halign zero
  obtain ⟨_, w1⟩ := storeU32_at_spec hv (by exact fit) magic
  have frame : MemStackOr b.sPre s1 (b.inDirtyDataSlots [i.val]) :=
    ((fullFrame w0).trans_same (fieldWithin hv (by exact fit) w1)).weaken
      (fun _ hx => slotDirty b ni (by simp) hsize hx)
  have readLam {n : Fin k} (nd : b.nonDup n = true) :
      s1.readU64 (b.slotPtr n.val + ABI.accLamportsOffset) = (b.acct n).lamports :=
    ((b.hdr_unchanged_of_inDirtyDataSlots frame nd).readU64 (headerSpan b nd) (by decide)).symm.trans
      (b.slot_info nd).2.2.2.2.2.1
  step run into x, xNext, srcRead
  change rawLoadU64 (b.slotPtr i.val + ABI.accLamportsOffset) s1 = .ok x _ at srcRead
  obtain ⟨xEq, xState⟩ := (rawLoadU64_ok_iff _ _ _ _).mp srcRead
  subst x
  subst xNext
  step run into y, yNext, dstRead
  change rawLoadU64 (b.slotPtr j.val + ABI.accLamportsOffset) s1 = .ok y _ at dstRead
  obtain ⟨yEq, yState⟩ := (rawLoadU64_ok_iff _ _ _ _).mp dstRead
  subst y
  subst yNext
  obtain ⟨⟨_, sum⟩, run⟩ := bind_checkedAdd64_ok run
  step run into ⟨⟩, s2, destWrite
  obtain ⟨srcZero, sourceFrame⟩ := lamportsSlot b ni run
  obtain ⟨dstSum, _⟩ := lamportsSlot b nj destWrite
  have disj := (b.disj_hdr hne ni nj).1
  have dstSame : t.readU64 (b.slotPtr j.val + ABI.accLamportsOffset) =
      s2.readU64 (b.slotPtr j.val + ABI.accLamportsOffset) :=
    sourceFrame.readU64_outside (headerSpan b nj) (by decide) fun x hx hsrc =>
      not_inSpan_of_spansDisjoint disj ((headerSpan b nj).inSpan_sub (by decide) hx)
        ((headerSpan b ni).inSpan_sub (by decide) hsrc)
  obtain ⟨src, hsrc, hsl⟩ := committedLamports b ni wi t
  obtain ⟨dst, hdst, hdl⟩ := committedLamports b nj wj t
  refine ⟨src, dst, hsrc, hdst, hsl.trans srcZero, ?_⟩
  rw [hdl, dstSame, dstSum, sum, readLam ni, readLam nj, Nat.add_comm]

private theorem peelPflToTail {base : Ptr} {s t : SvmState} {tail : UInt64 → SolanaM Unit}
    (run : (do
      SolanaM.require ((← PortfolioHeader.get_capital base) == 0 &&
        (← PortfolioHeader.get_totalLockedMm base) == 0 &&
        (← PortfolioHeader.get_totalMm base) == 0 &&
        (← PortfolioHeader.get_totalIm base) == 0) PErr.nonzeroState
      Percolator.Core.Kernels.checkAllLegsFlatLoop base 0
      let closeWords ← pure (PflOff.size >>> 3)
      tail closeWords) s = .ok () t) : tail (PflOff.size >>> 3) s = .ok () t := by
  getField run via PortfolioHeader.get_capital_ok_iff
  getField run via PortfolioHeader.get_totalLockedMm_ok_iff
  getField run via PortfolioHeader.get_totalMm_ok_iff
  getField run via PortfolioHeader.get_totalIm_ok_iff
  obtain ⟨_, run⟩ := bind_require_ok run
  step run into ⟨⟩, u, fl
  have hu := flatPres base 0 fl
  subst u
  obtain ⟨_, s1, hp, ht⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hp
  exact ht

private theorem peelMktToTail {base : Ptr} {s t : SvmState} {tail : UInt64 → SolanaM Unit}
    (run : (do
      SolanaM.require ((← Market.get_oiLong base) == 0 && (← Market.get_oiShort base) == 0 &&
        (← Market.get_rawBasisLong base) == 0 && (← Market.get_rawBasisShort base) == 0 &&
        (← Market.get_insurance base) == 0 && (← Market.get_insFronted base) == 0 &&
        (← Market.get_buffer base) == 0 && (← Market.get_realizedPool base) == 0 &&
        (← Market.get_rewardAccrued base) == 0 && (← Market.get_activeLegs base) == 0 &&
        (← Market.get_totalPosPnl base) == 0) PErr.nonzeroState
      let closeWords ← pure (Market.size >>> 3)
      tail closeWords) s = .ok () t) : tail (Market.size >>> 3) s = .ok () t := by
  getField run via Market.get_oiLong_ok_iff
  getField run via Market.get_oiShort_ok_iff
  getField run via Market.get_rawBasisLong_ok_iff
  getField run via Market.get_rawBasisShort_ok_iff
  getField run via Market.get_insurance_ok_iff
  getField run via Market.get_insFronted_ok_iff
  getField run via Market.get_buffer_ok_iff
  getField run via Market.get_realizedPool_ok_iff
  getField run via Market.get_rewardAccrued_ok_iff
  getField run via Market.get_activeLegs_ok_iff
  getField run via Market.get_totalPosPnl_ok_iff
  obtain ⟨_, run⟩ := bind_require_ok run
  obtain ⟨_, s1, hp, ht⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hp
  exact ht

/-- Op 19 requires a signing authority and a distinct writable destination.
A portfolio additionally requires its recorded owner. Closing a market requires
resolved status. The committed destination receives the closing account's lamports. -/
theorem handleCloseAccount_spec {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p,
      b.authorityKey ∈ signers ∧ b.accKey ≠ b.destKey ∧
      (∃ src dst, (commitTx c metas signers t).accts b.accKey = some src ∧
        (commitTx c metas signers t).accts b.destKey = some dst ∧ src.lamports = 0 ∧
        dst.lamports.toNat = (c.acctOrEmpty b.accKey).lamports.toNat +
          (c.acctOrEmpty b.destKey).lamports.toNat) ∧
      (let old := c.acctOrEmpty b.accKey
       ((PortfolioHeader.readBytes old.data).magic = MAGIC_PORTFOLIO ∧
        (PortfolioHeader.readBytes old.data).owner = b.authorityKey) ∨
       ((Market.readBytes old.data).magic = MAGIC_MARKET ∧
        (Market.readBytes old.data).status = STATUS_RESOLVED)) := by
  unfold handleCloseAccount at run
  step run into ⟨_, _, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl⟩ :=
    Percolator.Core.SimpleOps.CloseAccountAccs.unpack_sound bounds unpack
  let i : Fin 3 := 0
  let a : Fin 3 := 1
  have ni : b.tx.nonDup i = true := b.acc_nonDup
  have na : b.tx.nonDup a = true := b.authority_nonDup
  have nj := b.dest_canon_nonDup
  step run into ⟨⟩, _, sig
  obtain ⟨signer, rfl⟩ := b.tx.lift_checkSigner na sig
  step run into ⟨⟩, _, wrtA
  obtain ⟨wi, rfl⟩ := b.tx.lift_checkWritable ni wrtA
  step run into ⟨⟩, _, wrtD
  obtain ⟨wj, rfl⟩ := b.tx.lift_checkWritable nj wrtD
  step run into ⟨⟩, _, neq
  obtain ⟨distinct, rfl⟩ := (requireKeyNe_ok_iff _ _ _ _ _).mp neq
  change readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr i.val)) ≠
    readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr b.destCanon.val)) at distinct
  rw [b.tx.lift_read_keyPtr ni, b.tx.lift_read_keyPtr nj, b.dest_canon_key] at distinct
  step run into ⟨⟩, _, own
  obtain ⟨_, rfl⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp own
  step run into size, _, len
  change rawLoadU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) b.tx.sPre = .ok size _ at len
  obtain ⟨rfl, rfl⟩ := (rawLoadU64_ok_iff _ _ _ _).mp len
  getField run via PortfolioHeader.get_magic_ok_iff
  have info : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) =
      UInt64.ofNat (b.tx.acct i).data.size := (b.tx.slot_info ni).2.2.2.2.2.2.1
  have hSz := bounds.2.1 (b.tx.accMeta i)
    (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.tx.hLen))
  change (b.tx.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at hSz
  have lenNat : (UInt64.ofNat (b.tx.acct i).data.size).toNat = (b.tx.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hne : i ≠ b.destCanon := by
    intro h
    apply distinct
    exact (congrArg b.tx.key h).trans b.dest_canon_key
  have drain {size : UInt64}
      (sz : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = size)
      (fit : 4 ≤ size.toNat) (align : size.toNat % 8 = 0)
      (tail : (do
        zeroWordsRun (AccountView.dataPtr (b.tx.slotPtr 0)) (size >>> 3)
        PortfolioHeader.set_magic (AccountView.dataPtr (b.tx.slotPtr 0)) MAGIC_CLOSED
        let accLam ← AccountView.lamports (b.tx.slotPtr 0)
        let destLam ← AccountView.lamports b.destPtr
        AccountView.setLamports b.destPtr (← checkedAdd64 destLam accLam)
        AccountView.setLamports (b.tx.slotPtr 0) 0) b.tx.sPre = .ok () t) :
      ∃ src dst, (commitTx c metas signers t).accts b.accKey = some src ∧
        (commitTx c metas signers t).accts b.destKey = some dst ∧ src.lamports = 0 ∧
        dst.lamports.toNat = (c.acctOrEmpty b.accKey).lamports.toNat +
          (c.acctOrEmpty b.destKey).lamports.toNat := by
    have hv := b.tx.slot_dataSpanValid_of_eq ni sz
    have hs : size.toNat ≤ (b.tx.acct i).data.size := by simp only [← sz, info, lenNat, Nat.le_refl]
    have tail' : (do
        zeroWordsRun (b.tx.dataPtr i.val) (size >>> 3)
        PortfolioHeader.set_magic (b.tx.dataPtr i.val) MAGIC_CLOSED
        let funds ← AccountView.lamports (b.tx.slotPtr i.val)
        let destFunds ← AccountView.lamports (b.tx.slotPtr b.destCanon.val)
        AccountView.setLamports (b.tx.slotPtr b.destCanon.val) (← checkedAdd64 destFunds funds)
        AccountView.setLamports (b.tx.slotPtr i.val) 0) b.tx.sPre = .ok () t := by
      have h0 : i.val = 0 := rfl
      rw [h0]
      unfold TxSlotBundle.dataPtr
      exact tail
    obtain ⟨src, dst, hsrc, hdst, zero, sum⟩ := closeTail b.tx ni nj hne wi wj hv align hs fit tail'
    rw [b.dest_canon_key] at hdst
    change dst.lamports.toNat = (c.acctOrEmpty b.accKey).lamports.toNat +
      (c.acctOrEmpty (b.tx.key b.destCanon)).lamports.toNat at sum
    rw [b.dest_canon_key] at sum
    exact ⟨src, dst, hsrc, hdst, zero, sum⟩
  refine ⟨b, signer, distinct, ?_⟩
  split at run
  · rename_i isPfl
    obtain ⟨sizeB, run⟩ := bind_require_ok run
    have sz := beq_iff_eq.mp sizeB
    have hs := congrArg UInt64.toNat sz
    rw [info, lenNat] at hs
    step run into ⟨⟩, _, auth
    obtain ⟨owner, rfl⟩ := (PortfolioHeader.require_owner_ok_iff _ _ _ _ _).mp auth
    have tail := peelPflToTail run
    refine ⟨drain sz (by decide) (by decide) tail, ?_⟩
    have fit : PortfolioHeader.size.toNat ≤ (b.tx.acct i).data.size := hs.symm ▸ (by decide)
    have readPre := PortfolioHeader.readBytes_eq_read_pre b.tx ni fit
    change _ ∨ _
    left
    change (PortfolioHeader.readBytes (b.tx.acct i).data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes (b.tx.acct i).data).owner = b.tx.key a
    rw [readPre]
    refine ⟨beq_iff_eq.mp isPfl, ?_⟩
    rw [show b.tx.dataPtr i.val = AccountView.dataPtr (b.tx.slotPtr 0) from rfl, owner]
    have key := b.tx.lift_read_keyPtr na
    change readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr 1)) = b.tx.key a at key
    rw [key]
  · split at run
    · rename_i isMkt
      obtain ⟨sizeB, run⟩ := bind_require_ok run
      have sz := beq_iff_eq.mp sizeB
      have hs := congrArg UInt64.toNat sz
      rw [info, lenNat] at hs
      getField run via Market.get_status_ok_iff
      obtain ⟨status, run⟩ := bind_require_ok run
      have tail := peelMktToTail run
      refine ⟨drain sz (by decide) (by decide) tail, ?_⟩
      have fit : Market.size.toNat ≤ (b.tx.acct i).data.size := hs.symm ▸ (by decide)
      have readPre := Market.readBytes_eq_read_pre b.tx ni fit
      change _ ∨ _
      right
      change (Market.readBytes (b.tx.acct i).data).magic = MAGIC_MARKET ∧
        (Market.readBytes (b.tx.acct i).data).status = STATUS_RESOLVED
      rw [readPre]
      exact ⟨beq_iff_eq.mp isMkt, beq_iff_eq.mp status⟩
    · simp only [Bind.bind, SolanaM.bind, SolanaM.fail] at run
      cases run

private theorem pureTokenCheck (a : AccountView) : PureM (Core.Kernels.checkTokenProg a) := by
  unfold Core.Kernels.checkTokenProg
  exact PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.require _ _

private theorem pureZeroKey (p : Ptr) : PureM (Core.Kernels.pubkeyIsZero p) := by
  unfold Core.Kernels.pubkeyIsZero
  exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.pure _

private theorem pureSystemCheck (a : AccountView) : PureM (Core.Kernels.checkSysProg a) := by
  unfold Core.Kernels.checkSysProg
  exact PureM.bind (pureZeroKey _) fun _ => PureM.require _ _

local macro "peelPure " h:ident " using " pf:term : tactic =>
  `(tactic| (obtain ⟨_, _, $h:ident⟩ := bind_pureM_ok $pf $h:ident))

local macro "peelGuard " h:ident : tactic =>
  `(tactic| (obtain ⟨_, $h:ident⟩ := bind_require_ok $h:ident))

private theorem dexZero {base : Ptr} {s t : SvmState} (hv : SpanValid base Dex.size)
    (h : zeroWordsRun base (Dex.size >>> 3) s = .ok () t) :
    Dex.read t base = zeroDex ∧ MemStackOr s t (inSpan base Dex.size) := by
  obtain ⟨w, _, _, _, h8, _, h32, h64, hKey⟩ := zeroInit_all_zero_fields _ _ hv (by decide) h
  refine ⟨?_, fullFrame w⟩
  unfold Dex.read zeroDex Dex.readBytes
  simp (discharger := decide) only [h8, h32, h64, hKey]
  rfl

local macro "writeField " run:ident " with " spec:ident ", " span:ident ", "
    record:ident ", " frame:ident : tactic =>
  `(tactic| (step $run:ident into ⟨⟩, _, setField
             obtain ⟨rd, wr⟩ := $spec:ident _ _ _ _ $span:ident setField
             rw [$record:ident] at rd
             have $record:ident := rd
             have $frame:ident := ($frame:ident).trans_same (fieldWithin $span:ident (by decide) wr)))

private theorem genesisRecord {base mint vault : Ptr} {bump decimals freeze : UInt8}
    {s t : SvmState} (hv : SpanValid base Dex.size)
    (hm : SpanValid mint 32) (hvault : SpanValid vault 32)
    (dm : spansDisjoint base Dex.size mint 32) (dv : spansDisjoint base Dex.size vault 32)
    (run : (do
      zeroWordsRun base (Dex.size >>> 3)
      Dex.set_magic base MAGIC_DEX
      Dex.set_vaultBump base bump
      Dex.set_decimals base decimals
      Dex.set_allowFreeze base freeze
      Dex.copy_quoteMint base mint
      Dex.copy_vaultPda base vault
      Dex.set_nextMarketId base 1) s = .ok () t) :
    Dex.read t base = { zeroDex with
      magic := MAGIC_DEX
      vaultBump := bump
      decimals := decimals
      allowFreeze := freeze
      quoteMint := readPubkey s mint
      vaultPda := readPubkey s vault
      nextMarketId := 1 } ∧
      MemStackOr s t (inSpan base Dex.size) := by
  step run into ⟨⟩, _, zero
  obtain ⟨record, frame⟩ := dexZero hv zero
  writeField run with Dex.read_after_set_magic, hv, record, frame
  writeField run with Dex.read_after_set_vaultBump, hv, record, frame
  writeField run with Dex.read_after_set_decimals, hv, record, frame
  writeField run with Dex.read_after_set_allowFreeze, hv, record, frame
  step run into ⟨⟩, _, copyMint
  obtain ⟨rm, wm⟩ := Dex.read_after_copy_quoteMint _ _ _ _ hv
    (spansDisjoint_sub_left hv (by decide) dm) (Nat.le_of_lt hm.2) copyMint
  rw [record, readPubkey_eq_of_memStackOr_span hm (spansDisjoint_symm dm) frame] at rm
  have frame := frame.trans_same (fieldWithin hv (by decide) wm)
  step run into ⟨⟩, _, copyVault
  obtain ⟨rv, wv⟩ := Dex.read_after_copy_vaultPda _ _ _ _ hv
    (spansDisjoint_sub_left hv (by decide) dv) (Nat.le_of_lt hvault.2) copyVault
  rw [rm, readPubkey_eq_of_memStackOr_span hvault (spansDisjoint_symm dv) frame] at rv
  have frame := frame.trans_same (fieldWithin hv (by decide) wv)
  have record := rv
  obtain ⟨rd, wr⟩ := Dex.read_after_set_nextMarketId _ _ _ _ hv run
  rw [record] at rd
  exact ⟨rd, frame.trans_same (fieldWithin hv (by decide) wr)⟩

private theorem dataKeyDisj {c m sg ix p k} (b : TxSlotBundle c m sg ix p k)
    {i j : Fin k} (hne : j ≠ i) (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    {sz : Ptr} (fit : sz.toNat ≤ (b.acct i).data.size) :
    spansDisjoint (b.dataPtr i.val) sz (AccountView.keyPtr (b.slotPtr j.val)) 32 := by
  have hv := headerSpan b nj
  have larger := (b.disj_hdr hne nj ni).2
  have h := spansDisjoint_sub_left hv (o1 := ABI.accKeyOffset) (w1 := 32) (by decide) larger
  apply spansDisjoint_symm
  have hs := b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  change (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at hs
  have hr : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hm : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold spansDisjoint at h ⊢
  have hB : (UInt64.ofNat (b.acct i).data.size + ABI.maxPermittedDataIncrease).toNat =
      (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [hB] at h
  change (b.slotPtr j.val + ABI.accKeyOffset).toNat + (32 : UInt64).toNat ≤ _ ∨
    _ ≤ (b.slotPtr j.val + ABI.accKeyOffset).toNat
  exact h.elim Or.inl (fun hh => Or.inr (by omega))

/-- A successful initialization installs the full genesis record after the vault CPIs.
This statement includes the path that starts with a zero-lamport vault. -/
theorem handleInitDex_spec {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p,
      b.adminKey ∈ signers ∧
      ((c.acctOrEmpty b.vaultPdaKey).lamports = 0 →
        ∃ rent sTop, (2_039_280 : UInt64) ≤ rent ∧
          CPI.systemTransfer b.sysProgPtr b.adminPtr b.vaultPdaPtr rent b.tx.sPre = .ok () sTop) ∧
      ∃ start bump decimals freeze,
        Dex.read t b.dexData = { zeroDex with
          magic := MAGIC_DEX
          vaultBump := bump
          decimals := decimals
          allowFreeze := freeze
          nextMarketId := 1
          quoteMint := readPubkey start (AccountView.keyPtr b.mintPtr)
          vaultPda := readPubkey start (AccountView.keyPtr b.vaultPdaPtr) } ∧
        Conserved (Dex.read t b.dexData) := by
  unfold handleInitDex at run
  step run into ⟨_, _, _, _, _, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitDexAccs.unpack_sound bounds unpack
  let d : Fin 6 := 0
  let a : Fin 6 := 1
  let m : Fin 6 := 2
  let v : Fin 6 := 3
  have nd := b.allNonDup
  peelGuard run
  step run into ⟨⟩, _, sign
  obtain ⟨signer, rfl⟩ := b.tx.lift_checkSigner (nd a) sign
  peelPure run using (PureM.requireWritable _ _)
  peelPure run using (PureM.isSigner _)
  peelGuard run
  step run into ⟨⟩, _, check
  obtain ⟨rfl, _, old, hOld, _, size, hv⟩ := fresh b.tx (nd d) (by decide) check
  peelPure run using (pureTokenCheck _)
  peelPure run using (pureSystemCheck _)
  peelPure run using (PureM.loadU8 _ _)
  peelPure run using (PureM.loadU8 _ _)
  peelPure run using (PureM.loadU8 _ _)
  step run into rent, sRent, rentLoad
  have rentState := PureM.loadU64 _ _ _ _ _ rentLoad
  subst sRent
  obtain ⟨rentGuard, run⟩ := bind_require_ok run
  have rentMin : (2_039_280 : UInt64) ≤ rent :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp rentGuard).2
  peelPure run using (PureM.requireKeyEq _ _ _)
  peelPure run using (PureM.dataLen _)
  peelGuard run
  peelPure run using (PureM.loadU8 _ _)
  peelGuard run
  peelPure run using (PureM.loadU8 _ _)
  peelGuard run
  obtain ⟨sf, freezeCheck, run⟩ := Percolator.Verify.KernelSpecs.do_if_jp_ok run
  have freezeState : sf = b.tx.sPre := by
    split at freezeCheck
    · exact ((require_ok_iff _ _ _ _ _).mp freezeCheck).2
    · exact ((pure_ok_iff _ _ _ _).mp freezeCheck).2
  subst sf
  step run into beforeLamports, sLam, lam
  change rawLoadU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) b.tx.sPre =
    .ok beforeLamports sLam at lam
  obtain ⟨lamEq, lamState⟩ := (rawLoadU64_ok_iff _ _ _ _).mp lam
  subst sLam
  obtain ⟨sTop, topup, run⟩ := Percolator.Verify.KernelSpecs.do_if_jp_ok run
  have zeroTopup (hz : (c.acctOrEmpty b.vaultPdaKey).lamports = 0) :
      CPI.systemTransfer b.sysProgPtr b.adminPtr b.vaultPdaPtr rent b.tx.sPre = .ok () sTop := by
    have bal := (b.tx.slot_info (nd v)).2.2.2.2.2.1
    change b.tx.sPre.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) =
      (c.acctOrEmpty b.vaultPdaKey).lamports at bal
    have beforeEq := lamEq.trans (bal.trans hz)
    rw [beforeEq] at topup
    have pos : 0 < rent := UInt64.lt_of_lt_of_le (by decide : (0 : UInt64) < 2_039_280) rentMin
    change CPI.systemTransfer (b.tx.slotPtr 5) (b.tx.slotPtr 1) (b.tx.slotPtr 3)
      rent b.tx.sPre = .ok () sTop
    simpa only [pos, ↓reduceIte, UInt64.sub_zero] using topup
  step run into ⟨⟩, _, _
  step run into ⟨⟩, _, _
  step run into ⟨⟩, _, _
  have fit : Dex.size.toNat ≤ (b.tx.acct d).data.size := by
    simp only [accountEq b.tx hOld, size, Nat.le_refl]
  obtain ⟨readback, _⟩ := genesisRecord hv (b.tx.keyPtr_spanValid (nd m))
    (b.tx.keyPtr_spanValid (nd v)) (dataKeyDisj b.tx (by decide) (nd d) (nd m) fit)
    (dataKeyDisj b.tx (by decide) (nd d) (nd v) fit) run
  refine ⟨b, signer, fun hz => ⟨rent, sTop, rentMin, zeroTopup hz⟩, _, _, _, _, readback, ?_⟩
  change Conserved (Dex.read t (b.tx.dataPtr d.val))
  rw [readback]
  change 0 = (0 : Nat)
  rfl

private theorem pureFunding (cfg : UInt64) : PureM (Core.Kernels.checkFundingCfg cfg) := by
  unfold Core.Kernels.checkFundingCfg
  apply PureM.ite
  · intro _
    exact PureM.require _ _
  · intro _
    exact PureM.pure _

private theorem splitWhenTwo {α : Type} {c : Prop} [Decidable c]
    {m n : SolanaM Unit} {k : Unit → SolanaM α} {s t : SvmState} {r : α}
    (h : (if c then (do m; n >>= k) else k ()) s = .ok r t) :
    ∃ u, (if c then (do m; n) else pure ()) s = .ok () u ∧ k () u = .ok r t := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    obtain ⟨⟨⟩, u, hm, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨⟨⟩, v, hn, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    exact ⟨v, (bind_ok_iff _ _ _ _ _).mpr ⟨(), u, hm, hn⟩, h⟩
  · simp only [hc, ↓reduceIte] at h ⊢
    exact ⟨s, rfl, h⟩

private theorem marketZero {base : Ptr} {s t : SvmState} (hv : SpanValid base Market.size)
    (h : zeroWordsRun base (Market.size >>> 3) s = .ok () t) : Market.read t base = zeroMarket := by
  obtain ⟨_, _, _, _, h8, h16, h32, h64, hKey⟩ := zeroInit_all_zero_fields _ _ hv (by decide) h
  unfold Market.read zeroMarket Market.readBytes
  simp (discharger := decide) only [h8, h16, h32, h64, hKey]
  rfl

/-- Op 2 stages an overflow-checked DEX ID increment and initializes the market
from a zero record before writing the configured parameters. -/
theorem handleCreateMarket_spec {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p,
      ∃ old u m, c.accts b.dexKey = some old ∧
        let d := Dex.readBytes old.data
        (Dex.read u b.dexData) = {d with nextMarketId := d.nextMarketId + 1} ∧
        (Dex.read u b.dexData).nextMarketId.toNat = d.nextMarketId.toNat + 1 ∧
        (Conserved (Dex.read u b.dexData) ↔ Conserved d) ∧
        Market.read m b.mktData = {zeroMarket with magic := MAGIC_MARKET, status := STATUS_ACTIVE} := by
  unfold handleCreateMarket at run
  step run into ⟨_, _, _, _, _, _⟩, _, unpack
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound bounds unpack
  let d : Fin 4 := 0
  let m : Fin 4 := 1
  have nd := b.allNonDup
  peelGuard run
  peelPure run using (PureM.requireWritable _ _)
  step run into ⟨⟩, _, checkD
  obtain ⟨rfl, oldD, hD, _, szD, _, vd⟩ := b.tx.lift_checkOwnedMagic (nd d) (by decide) checkD
  step run into ⟨⟩, _, checkM
  obtain ⟨rfl, _, _, _, _, _, vm⟩ := fresh b.tx (nd m) (by decide) checkM
  step run into ⟨⟩, _, matchMint
  obtain ⟨_, rfl⟩ := (Dex.require_quoteMint_ok_iff _ _ _ _ _).mp matchMint
  repeat (peelPure run using (PureM.loadU64 _ _))
  obtain ⟨_, f, cfg, run⟩ := Percolator.Verify.KernelSpecs.do_if_val_jp_ok run
  have hf : f = b.tx.sPre := by
    split at cfg
    · exact (loadU64_ok_iff _ _ _ _ _).mp cfg |>.2
    · exact (pure_ok_iff _ _ _ _).mp cfg |>.2
  subst f
  obtain ⟨_, bps, front, run⟩ := Percolator.Verify.KernelSpecs.do_if_val_jp_ok run
  have hbps : bps = b.tx.sPre := by
    split at front
    · exact (loadU16_ok_iff _ _ _ _ _).mp front |>.2
    · exact (pure_ok_iff _ _ _ _).mp front |>.2
  subst bps
  peelGuard run
  peelGuard run
  obtain ⟨sFee, fees, run⟩ := splitWhenTwo run
  have feeState : sFee = b.tx.sPre := by
    split at fees
    · obtain ⟨_, fees⟩ := bind_require_ok fees
      exact (require_ok_iff _ _ _ _ _).mp fees |>.2
    · exact (pure_ok_iff _ _ _ _).mp fees |>.2
  subst sFee
  repeat (peelGuard run)
  peelPure run using (PureM.checkedAdd64 _ _)
  peelPure run using (PureM.checkedAdd64 _ _)
  repeat (peelGuard run)
  peelPure run using (pureFunding _)
  step run into _, mid, mul
  peelGuard run
  getField run via Dex.get_nextMarketId_ok_iff
  obtain ⟨⟨_, inc⟩, run⟩ := bind_checkedAdd64_ok run
  step run into ⟨⟩, u, setId
  have stackOnly := WritesWithin.mulDiv64Ceil_stack_frame _ _ _ _ _ _
    (by change 8 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) mul
  have mem : MemStackOr b.tx.sPre mid (fun _ => False) :=
    fun x h => stackOnly x (fun hx => h (Or.inl hx))
  have readStable := Dex.read_eq_of_memStackOr vd mem (by simp)
  have pre := Dex.readBytes_eq_read_pre b.tx (nd d)
    (by simp only [accountEq b.tx hD, szD, Nat.le_refl])
  rw [accountEq b.tx hD] at pre
  obtain ⟨wrote, _⟩ := Dex.read_after_set_nextMarketId _ _ _ _ vd setId
  have stable : Dex.read mid (AccountView.dataPtr (b.tx.slotPtr 0)) = Dex.readBytes oldD.data :=
    readStable.trans pre.symm
  rw [stable] at inc
  have updated : Dex.read u b.dexData = {Dex.readBytes oldD.data with
      nextMarketId := (Dex.readBytes oldD.data).nextMarketId + 1} := by
    change Dex.read u (b.tx.dataPtr d.val) = _
    rw [wrote, stable, readStable, ← pre]
  step run into ⟨⟩, _, zero
  step run into ⟨⟩, _, magic
  step run into ⟨⟩, mOut, status
  obtain ⟨marked, _⟩ := Market.read_after_set_magic _ _ _ _ vm magic
  obtain ⟨active, _⟩ := Market.read_after_set_status _ _ _ _ vm status
  have z := marketZero vm zero
  change Market.read _ (b.tx.dataPtr m.val) = _ at z
  rw [marked, z] at active
  exact ⟨b, oldD, u, mOut, hD, updated, by rw [updated]; exact inc,
    by rw [updated]; rfl, active⟩

#print axioms handleInitDex_spec
#print axioms handleCreateMarket_spec
#print axioms handleUpdateOracle_spec
#print axioms handleInitPortfolio_spec
#print axioms handleStartWindDown_spec
#print axioms handleResolveMarket_spec
#print axioms handleCloseAccount_spec
#print axioms handleSetPortfolioMatcher_spec

end Percolator.Verify.TypedSimpleSpecs
