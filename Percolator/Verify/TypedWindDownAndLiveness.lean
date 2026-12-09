import LeanSVM.Verify.ChainLiveness
import LeanSVM.Verify.TypedCpiExt
import Percolator.Verify.TypedSimpleSpecs
import Percolator.Verify.TypedTradeAndLiqSpecs
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedChainComposition

namespace Percolator.Verify.TypedWindDownAndLiveness

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.ChainLiveness (txAccSpecs_all_nonDup_of_nodup serializeTx_slot_accIsWritable)
open Percolator.TypedAccounts

/-- Serialization resets the stack pointer independently of the persistent chain. -/
theorem serializeTx_stack_aligned (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (pid : Pubkey) :
    (serializeTx c metas signers ix pid).stackSp = 0x300000000 ∧
      (serializeTx c metas signers ix pid).stackSp.toNat % 8 = 0 :=
  ⟨rfl, by change (0x300000000 : UInt64).toNat % 8 = 0; decide⟩

theorem bind_step {α β : Type} {f : SolanaM α} {k : α → SolanaM β}
    {s t u : SvmState} {a : α} {b : β}
    (first : f s = .ok a t) (next : k a t = .ok b u) :
    (f >>= k) s = .ok b u :=
  (bind_ok_iff ..).mpr ⟨a, t, first, next⟩

theorem guard {p : Bool} {err : UInt64} {s : SvmState} (h : p = true) :
    SolanaM.require p err s = .ok () s :=
  (require_ok_iff ..).mpr ⟨h, rfl⟩

theorem slot_acct {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} {a : ChainAcct} (h : c.accts (b.key i) = some a) : b.acct i = a := by
  change c.acctOrEmpty (b.key i) = a
  rw [Chain.acctOrEmpty, h]

theorem writable {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) (hw : metaIsWritable metas (b.key i) = true) :
    AccountView.requireWritable (b.slotPtr i.val) Err.invalidAccountData b.sPre = .ok () b.sPre := by
  have h := (serializeTx_slot_accIsWritable c metas sg ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd)).mpr hw
  unfold AccountView.requireWritable AccountView.isWritable
  rw [bind_ok_iff]
  refine ⟨_, _, rfl, guard ?_⟩
  exact bne_iff_ne.mpr h

theorem owned_magic {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) {a : ChainAcct} {size : UInt64} {magic : UInt32}
    (ha : c.accts (b.key i) = some a) (ho : a.owner = pid) (hs : a.data.size = size.toNat)
    (fit : 4 ≤ size.toNat) (hm : byteArrayReadU32 a.data 0 = magic) {err : UInt64} :
    checkOwnedMagic (b.slotPtr i.val) b.progIdPtr size magic err b.sPre = .ok () b.sPre := by
  have owner := (b.slot_info (i := i) nd).2.2.2.2.1
  rw [slot_acct b ha, ho] at owner
  have len := (b.slot_info (i := i) nd).2.2.2.2.2.2.1
  rw [slot_acct b ha, hs, UInt64.ofNat_toNat] at len
  have mag := serializeTx_slot_readU32 c metas sg ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) 0
    (show 0 + 4 ≤ (b.acct i).data.size by rw [slot_acct b ha, hs]; exact fit)
  change b.sPre.readU32 (b.dataPtr i.val + 0) = byteArrayReadU32 (b.acct i).data 0 at mag
  rw [slot_acct b ha, hm] at mag
  unfold checkOwnedMagic checkOwned checkMagic AccountView.dataLen AccountView.readDataU32
  refine bind_step (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨owner.trans b.lift_progId.symm, rfl⟩)
    (bind_step ((rawLoadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) (guard (beq_iff_eq.mpr len)))) ?_
  have read : rawLoadU32 (b.slotPtr i.val + (ABI.accDataOffset + 0)) b.sPre =
      .ok magic b.sPre := by
    apply (rawLoadU32_ok_iff ..).mpr
    exact ⟨by simpa only [u64_add_0, TxSlotBundle.dataPtr, AccountView.dataPtr] using mag.symm, rfl⟩
  exact bind_step read (guard (beq_iff_eq.mpr rfl))

theorem clock_sample {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) :
    ∃ t, Core.Kernels.getClockSlot b.sPre = .ok c.slot t ∧
      MemStackOr b.sPre t (fun _ => False) ∧ t.stackSp = STACK_MEM_HI - 40 := by
  have hlo : 41 ≤ b.sPre.stackSp.toNat := by change 41 ≤ STACK_MEM_HI.toNat; decide
  have hhi : b.sPre.stackSp.toNat < ACC_MEM_LO.toNat := by change STACK_MEM_HI.toNat < ACC_MEM_LO.toNat; decide
  have ha : b.sPre.stackSp.toNat % 8 = 0 := by change STACK_MEM_HI.toNat % 8 = 0; decide
  obtain ⟨t, hr⟩ : ∃ t, getClockSlotWithErr Err.invalidAccountData b.sPre = .ok c.slot t :=
    ⟨_, (getClockSlotWithErr_ok_iff _ _ _ _ hlo hhi ha).mpr ⟨rfl, rfl⟩⟩
  have frame := getClockSlotWithErr_preserves_bundle b (dirty := [])
    (MemStackOr.refl b.sPre _) hlo (Nat.le_refl _) ha hr
  exact ⟨t, by simpa only [Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64,
    u64_add_0] using hr, frame.2.2.2.2.2.1, frame.2.2.1⟩

theorem route_serialized {c metas sg ix pid}
    (bounds : AgaveTxBounds c metas sg ix) (hlen : 0 < ix.size) :
    Core.dispatch ACC_MEM_LO (serializeTx c metas sg ix pid) =
      TypedChainComposition.route (byteArrayRead ix 0) ACC_MEM_LO
        (serializeTx c metas sg ix pid) := by
  have parse := (serializeTx_valid_input_of_bounds c metas sg ix pid bounds).parseIxOnly_valid
  have len : 1 ≤ (UInt64.ofNat ix.size).toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := bounds.2.2; omega)]
    exact hlen
  rw [TypedChainComposition.dispatch_eq_route parse len]
  have byte := LeanSVM.Verify.ChainLiveness.serializeTx_ix_readU8 c metas sg ix pid bounds 0 hlen
  rw [show (UInt64.ofNat 0) = 0 from rfl, u64_add_0] at byte
  rw [byte]

def windDownMetas (mktKey : Pubkey) : List TxAccMeta := [⟨mktKey, true⟩]

def windDownIx : ByteArray := ⟨#[IxOp.startWindDown]⟩

/-- A permissionless Op 14 commits the complete market record with only its
status changed, and preserves the rest of the account database. -/
theorem op14_startWindDown_constructive
    (c : Chain) (pid mktKey : Pubkey) (a : ChainAcct)
    (ha : c.accts mktKey = some a) (ho : a.owner = pid)
    (hs : a.data.size = Market.size.toNat)
    (hm : (Market.readBytes a.data).magic = MAGIC_MARKET)
    (active : (Market.readBytes a.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes a.data).lastOracleSlot.toNat +
      (Market.readBytes a.data).maxStaleness.toNat < c.slot.toNat)
    (bounds : AgaveTxBounds c (windDownMetas mktKey) [] windDownIx) :
    ∃ t,
      Core.dispatch ACC_MEM_LO (serializeTx c (windDownMetas mktKey) [] windDownIx pid) =
        .ok () t ∧
      let post := commitTx c (windDownMetas mktKey) [] t
      (∃ a', post.accts mktKey = some a' ∧ a'.owner = pid ∧
        a'.data.size = Market.size.toNat ∧
        Market.readBytes a'.data = { Market.readBytes a.data with status := STATUS_WINDDOWN }) ∧
      ∀ key, key ≠ mktKey → post.accts key = c.accts key := by
  let metas := windDownMetas mktKey
  let b : TxSlotBundle c metas [] windDownIx pid 1 :=
    mkStrictBundle bounds (by simp [metas, windDownMetas]) (fun i =>
      txAccSpecs_all_nonDup_of_nodup c metas [] (by simp [metas, windDownMetas]) i.val i.isLt)
  let i : Fin 1 := 0
  have nd : b.nonDup i = true := rfl
  have wr : metaIsWritable metas (b.key i) = true := by simp [metaIsWritable, metas, windDownMetas, i, TxSlotBundle.key, TxSlotBundle.accMeta]
  have ha' : c.accts (b.key i) = some a := ha
  have sz : Market.size.toNat ≤ (b.acct i).data.size := by simp only [slot_acct b ha', hs, Nat.le_refl]
  have pre := Market.readBytes_eq_read_pre b nd sz
  rw [slot_acct b ha'] at pre
  have unpack : StartWindDownAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat windDownIx.size⟩,
        b.progIdPtr) b.sPre := by
    unfold StartWindDownAccs.unpack unpack1
    have count : 1 ≤ b.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      exact b.hLen
    have mark : b.sPre.mem (b.slotPtr 0) = ABI.nonDupMarker := (b.slot_info (i := i) nd).2.2.1
    have parse : Input.parseStrict1 ACC_MEM_LO PErr.aliasedAccounts b.sPre = .ok
        (b.slotPtr 0, ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat windDownIx.size⟩,
          b.progIdPtr) b.sPre :=
      bind_step (b.validInput.parse1_valid count)
        (bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨mark, rfl⟩) rfl)
    refine bind_step parse ?_
    dsimp only
    have own : checkOwnedMagic (b.slotPtr 0) b.progIdPtr MktOff.size MAGIC_MARKET
        PErr.invalidMagic b.sPre = .ok () b.sPre :=
      owned_magic b (i := i) nd ha' ho hs (by decide) hm
    have wrRun : checkWritable (b.slotPtr 0) Err.invalidAccountData b.sPre = .ok () b.sPre :=
      writable b (i := i) nd wr
    rw [bind_ok_iff]
    refine ⟨(), b.sPre, wrRun, ?_⟩
    rw [bind_ok_iff]
    exact ⟨(), b.sPre, own, rfl⟩
  obtain ⟨clk, hclk, hframe, _⟩ := clock_sample b
  have len := (b.slot_info (i := i) nd).2.2.2.2.2.2.1
  rw [slot_acct b ha', hs, UInt64.ofNat_toNat] at len
  have span := b.slot_dataSpanValid_of_eq (i := i) nd len
  have clkRead := Market.read_eq_of_memStackOr span hframe (by simp)
  rw [← pre] at clkRead
  have le : (Market.readBytes a.data).lastOracleSlot ≤ c.slot :=
    UInt64.le_iff_toNat_le.mpr (by omega)
  have age : (Market.readBytes a.data).maxStaleness <
      c.slot - (Market.readBytes a.data).lastOracleSlot := by
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [UInt64.toNat_sub_of_le _ _ le]
    omega
  obtain ⟨t, hRun⟩ : ∃ t, Core.SimpleOps.handleStartWindDown ACC_MEM_LO b.sPre = .ok () t := by
    unfold Core.SimpleOps.handleStartWindDown
    refine ⟨clk.writeU8 (b.dataPtr 0 + Market.statusOff) STATUS_WINDDOWN, bind_step unpack ?_⟩
    dsimp only
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    refine bind_step (guard (beq_iff_eq.mpr (congrArg Market.status pre.symm |>.trans active))) ?_
    refine bind_step hclk ?_
    refine bind_step ((Market.get_lastOracleSlot_ok_iff ..).mpr
      ⟨congrArg Market.lastOracleSlot clkRead.symm, rfl⟩) ?_
    refine bind_step ((Market.get_maxStaleness_ok_iff ..).mpr
      ⟨congrArg Market.maxStaleness clkRead.symm, rfl⟩) ?_
    refine bind_step (guard (decide_eq_true (by rw [ite_eq_left le]; exact age))) ?_
    exact rfl
  have dispatch : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    change Core.dispatch ACC_MEM_LO (serializeTx c metas [] windDownIx pid) = _
    rw [route_serialized bounds (by decide)]
    exact hRun
  obtain ⟨checked, _, _, ⟨a', found, newOwner, newSize, read⟩, _⟩ :=
    TypedSimpleSpecs.handleStartWindDown_spec bounds hRun
  have old : checked.mktAcct = a := by
    have key : checked.mktKey = mktKey := rfl
    have some : c.accts checked.mktKey = Option.some checked.mktAcct := checked.mkt_some
    rw [key, ha] at some
    exact (Option.some.inj some).symm
  refine ⟨t, dispatch,
    ⟨a', found, newOwner, newSize, by rw [← old]; exact read⟩, ?_⟩
  intro key hne
  apply commitTx_not_writable_eq
  simp [windDownMetas, metaIsWritable, beq_false_of_ne hne.symm]

def resolveMetas (dexKey mktKey : Pubkey) : List TxAccMeta :=
  [⟨dexKey, true⟩, ⟨mktKey, true⟩]

def resolveIx : ByteArray := ⟨#[IxOp.resolveMarket]⟩

theorem resolve_writes {d m : Ptr} {s : SvmState} (span : SpanValid m Market.size)
    (pnl : (Market.read s m).totalPosPnl ≠ 0) :
    ∃ t, (do
      let pool ← Market.get_realizedPool m
      let total ← Market.get_totalPosPnl m
      Market.set_resolvedNum m (if pool < total then pool else total)
      Market.set_resolvedDen m total
      Market.set_status m STATUS_RESOLVED
      Market.set_insFronted m 0
      Core.Kernels.sweepResolvedDust d m) s = .ok () t ∧
      MemStackOr s t (inSpan m Market.size) := by
  let pre := Market.read s m
  let num := if pre.realizedPool < pre.totalPosPnl then pre.realizedPool else pre.totalPosPnl
  let s1 := s.writeU64 (m + Market.resolvedNumOff) num
  let s2 := s1.writeU64 (m + Market.resolvedDenOff) pre.totalPosPnl
  let s3 := s2.writeU8 (m + Market.statusOff) STATUS_RESOLVED
  let s4 := s3.writeU64 (m + Market.insFrontedOff) 0
  have step1 : Market.set_resolvedNum m num s = .ok () s1 := rfl
  have step2 : Market.set_resolvedDen m pre.totalPosPnl s1 = .ok () s2 := rfl
  have step3 : Market.set_status m STATUS_RESOLVED s2 = .ok () s3 := rfl
  have step4 : Market.set_insFronted m 0 s3 = .ok () s4 := rfl
  have read1 := (Market.read_after_set_resolvedNum _ _ _ _ span step1).1
  have read2 := (Market.read_after_set_resolvedDen _ _ _ _ span step2).1
  have read3 := (Market.read_after_set_status _ _ _ _ span step3).1
  have read4 := (Market.read_after_set_insFronted _ _ _ _ span step4).1
  have unchanged : (Market.read s4 m).totalPosPnl = pre.totalPosPnl := by
    rw [read4, read3, read2, read1]
  have sweep : Core.Kernels.sweepResolvedDust d m s4 = .ok () s4 := by
    unfold Core.Kernels.sweepResolvedDust
    refine bind_step ((Market.get_totalPosPnl_ok_iff ..).mpr ⟨unchanged.symm, rfl⟩) ?_
    have hne : ¬ (pre.totalPosPnl == 0) = true := fun h => pnl (beq_iff_eq.mp h)
    rw [ite_eq_right hne]
    rfl
  have w1 := MemStackOr.of_acc_writesWithin (Market.set_resolvedNum_writesWithin m num span) step1
  have w2 := MemStackOr.of_acc_writesWithin (Market.set_resolvedDen_writesWithin m pre.totalPosPnl span) step2
  have w3 := MemStackOr.of_acc_writesWithin (Market.set_status_writesWithin m STATUS_RESOLVED span) step3
  have w4 := MemStackOr.of_acc_writesWithin (Market.set_insFronted_writesWithin m 0 span) step4
  exact ⟨s4, bind_step ((Market.get_realizedPool_ok_iff ..).mpr ⟨rfl, rfl⟩)
    (bind_step ((Market.get_totalPosPnl_ok_iff ..).mpr ⟨rfl, rfl⟩)
      (bind_step step1 (bind_step step2 (bind_step step3 (bind_step step4 sweep))))),
    ((w1.trans_same w2).trans_same w3).trans_same w4⟩

/-- An empty wind-down market with outstanding positive PnL can resolve in one
transaction. Positive PnL leaves the dust sweep inactive during resolution. -/
theorem op16_resolveMarket_constructive
    (c : Chain) (pid dexKey mktKey : Pubkey) (d m : ChainAcct)
    (distinct : dexKey ≠ mktKey)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (do' : d.owner = pid) (mo : m.owner = pid)
    (ds : d.data.size = Dex.size.toNat) (ms : m.data.size = Market.size.toNat)
    (dm : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (mm : (Market.readBytes m.data).magic = MAGIC_MARKET)
    (linked : (Market.readBytes m.data).dex = dexKey)
    (wind : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (ol : (Market.readBytes m.data).oiLong = 0)
    (os : (Market.readBytes m.data).oiShort = 0)
    (rl : (Market.readBytes m.data).rawBasisLong = 0)
    (rs : (Market.readBytes m.data).rawBasisShort = 0)
    (flat : (Market.readBytes m.data).activeLegs = 0)
    (pnl : (Market.readBytes m.data).totalPosPnl ≠ 0)
    (bounds : AgaveTxBounds c (resolveMetas dexKey mktKey) [] resolveIx) :
    ∃ t,
      Core.dispatch ACC_MEM_LO (serializeTx c (resolveMetas dexKey mktKey) [] resolveIx pid) =
        .ok () t ∧
      let post := commitTx c (resolveMetas dexKey mktKey) [] t
      ∃ d' m', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        d'.owner = pid ∧ m'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data = { Market.readBytes m.data with
          status := STATUS_RESOLVED
          resolvedNum := min (Market.readBytes m.data).realizedPool (Market.readBytes m.data).totalPosPnl
          resolvedDen := (Market.readBytes m.data).totalPosPnl
          insFronted := 0 } := by
  let metas := resolveMetas dexKey mktKey
  let b : TxSlotBundle c metas [] resolveIx pid 2 :=
    mkStrictBundle bounds (by simp [metas, resolveMetas]) (fun i =>
      txAccSpecs_all_nonDup_of_nodup c metas [] (by simp [metas, resolveMetas, distinct]) i.val i.isLt)
  let i : Fin 2 := 0
  let j : Fin 2 := 1
  have ni : b.nonDup i = true := rfl
  have nj : b.nonDup j = true := rfl
  have hi : c.accts (b.key i) = some d := hd
  have hj : c.accts (b.key j) = some m := hm
  have wi : metaIsWritable metas (b.key i) = true := by
    simp [metaIsWritable, metas, resolveMetas, i, TxSlotBundle.key, TxSlotBundle.accMeta]
  have wj : metaIsWritable metas (b.key j) = true := by
    simp [metaIsWritable, metas, resolveMetas, j, TxSlotBundle.key, TxSlotBundle.accMeta]
  let slice : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat resolveIx.size⟩
  have unpack : Lifecycle.ResolveMarketAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, slice, b.progIdPtr) b.sPre := by
    unfold Lifecycle.ResolveMarketAccs.unpack unpack2 Input.parseStrict2
    have count : 2 ≤ b.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      exact b.hLen
    have ndi := (AccountView.requireNonDup_ok_iff (b.slotPtr 0) PErr.aliasedAccounts b.sPre b.sPre).mpr
      ⟨(b.slot_info (i := i) ni).2.2.1, rfl⟩
    have ndj := (AccountView.requireNonDup_ok_iff (b.slotPtr 1) PErr.aliasedAccounts b.sPre b.sPre).mpr
      ⟨(b.slot_info (i := j) nj).2.2.1, rfl⟩
    have parse : Input.parse2 ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 0, b.slotPtr 1, slice, b.progIdPtr) b.sPre :=
      b.validInput.parse2_valid count
    refine bind_step (bind_step parse (bind_step ndi (bind_step ndj rfl))) ?_
    dsimp only
    have writeI : checkWritable (b.slotPtr 0) Err.invalidAccountData b.sPre = .ok () b.sPre :=
      writable b (i := i) ni wi
    have writeJ : checkWritable (b.slotPtr 1) Err.invalidAccountData b.sPre = .ok () b.sPre :=
      writable b (i := j) nj wj
    exact bind_step writeI (bind_step writeJ rfl)
  have ownD := owned_magic b (i := i) ni hi do' ds (by decide) dm (err := PErr.invalidMagic)
  have ownM := owned_magic b (i := j) nj hj mo ms (by decide) mm (err := PErr.invalidMagic)
  have sz : Market.size.toNat ≤ (b.acct j).data.size :=
    by simp only [slot_acct b hj, ms, Nat.le_refl]
  have pre := Market.readBytes_eq_read_pre b nj sz
  rw [slot_acct b hj] at pre
  have len := (b.slot_info (i := j) nj).2.2.2.2.2.2.1
  rw [slot_acct b hj, ms, UInt64.ofNat_toNat] at len
  have span := b.slot_dataSpanValid_of_eq (i := j) nj len
  have assoc : Market.require_dex (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 0))
      PErr.dexMismatch b.sPre = .ok () b.sPre := by
    apply (Market.require_dex_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (Market.read b.sPre (b.dataPtr j.val)).dex = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i.val))
    rw [← pre, linked, b.lift_read_keyPtr (i := i) ni]
    rfl
  obtain ⟨t, finish, tW⟩ := resolve_writes (d := b.dataPtr 0) span (pre ▸ pnl)
  have hRun : Core.SimpleOps.handleResolveMarket ACC_MEM_LO b.sPre = .ok () t := by
    unfold Core.SimpleOps.handleResolveMarket
    refine bind_step unpack ?_
    dsimp only
    refine bind_step ownD (bind_step ownM (bind_step assoc ?_))
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨rfl, rfl⟩)
      (bind_step (guard (beq_iff_eq.mpr ((congrArg Market.status pre).symm.trans wind))) ?_)
    refine bind_step ((Market.get_oiLong_ok_iff ..).mpr ⟨(ol).symm.trans (congrArg Market.oiLong pre), rfl⟩) ?_
    refine bind_step ((Market.get_oiShort_ok_iff ..).mpr ⟨(os).symm.trans (congrArg Market.oiShort pre), rfl⟩) ?_
    refine bind_step ((Market.get_rawBasisLong_ok_iff ..).mpr ⟨(rl).symm.trans (congrArg Market.rawBasisLong pre), rfl⟩) ?_
    refine bind_step ((Market.get_rawBasisShort_ok_iff ..).mpr ⟨(rs).symm.trans (congrArg Market.rawBasisShort pre), rfl⟩) ?_
    refine bind_step ((Market.get_activeLegs_ok_iff ..).mpr ⟨(flat).symm.trans (congrArg Market.activeLegs pre), rfl⟩) ?_
    exact bind_step (guard rfl) finish
  have dispatch : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    change Core.dispatch ACC_MEM_LO (serializeTx c metas [] resolveIx pid) = _
    rw [route_serialized bounds (by decide)]
    exact hRun
  obtain ⟨_, dx, mx, hdx, hmx, _, _, _, _, _, _, readback⟩ :=
    TypedSimpleSpecs.handleResolveMarket_spec bounds hRun
  change c.accts dexKey = some dx at hdx
  change c.accts mktKey = some mx at hmx
  rw [hd] at hdx
  rw [hm] at hmx
  cases hdx
  cases hmx
  have dirty : MemStackOr b.sPre t (b.inDirtyDataSlots [1]) :=
    tW.weaken fun x hx => by
      have h2 : inSpan (b.dataPtr j.val) Market.size x := hx
      exact ⟨j, by decide, nj, by unfold inSpan at h2; unfold inSpanNat; omega⟩
  obtain ⟨d', hd', dOwn, dSz, _⟩ := Dex.readBytes_commitTx b rfl dirty ni hi
    (by rw [ds]; exact Nat.le_refl _) wi
  obtain ⟨m', hm', mOwn, mSz, _⟩ := Market.readBytes_commitTx b rfl dirty nj hj
    (by rw [ms]; exact Nat.le_refl _) wj
  obtain ⟨dx', mx', hdx', hmx', rd, rm⟩ := readback.2 pnl
  change (commitTx c metas [] t).accts dexKey = some d' at hd'
  change (commitTx c metas [] t).accts mktKey = some m' at hm'
  change (commitTx c metas [] t).accts dexKey = some dx' at hdx'
  change (commitTx c metas [] t).accts mktKey = some mx' at hmx'
  rw [hd'] at hdx'
  rw [hm'] at hmx'
  cases hdx'
  cases hmx'
  exact ⟨t, dispatch, d', m', hd', hm', dOwn.trans do', mOwn.trans mo, dSz, mSz, rd, rm⟩

theorem ceil_sat_run {a b d : UInt64} {s : SvmState}
    (den : d ≠ 0) (room : MathSpecs.StackRoom s 8) :
    ∃ q t, Core.Kernels.mulDiv64CeilSat a b d s = .ok q t ∧
      q.toNat = min (2 ^ 64 - 1) ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) ∧
      MemStackOr s t (fun _ => False) := by
  have execution : ∃ q t, Core.Kernels.mulDiv64CeilSat a b d s = .ok q t := by
    unfold Core.Kernels.mulDiv64CeilSat
    by_cases h : d ≤ Core.Kernels.mulHi64 a b
    · rw [ite_eq_left h]
      exact ⟨_, s, rfl⟩
    · rw [ite_eq_right h]
      obtain ⟨q, t, run, _⟩ :=
        MathSpecs.mulDiv64_succeeds_full a b d s den
          (Core.Kernels.Specs.mulHi_lt (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge (fun le => h (UInt64.le_iff_toNat_le.mpr le))))) room
      have tail : ∃ out, (if (q == 0xFFFFFFFFFFFFFFFF) = true then pure (0xFFFFFFFFFFFFFFFF : UInt64)
          else if (a ||| b) ≤ 0xFFFFFFFF then
            if ((a * b) % d == 0) = true then pure q else pure (q + 1)
          else if (q * d == a * b) = true then pure q else pure (q + 1) : SolanaM UInt64) t =
            .ok out t := by
        split
        · exact ⟨_, rfl⟩
        · split <;> split <;> exact ⟨_, rfl⟩
      obtain ⟨out, hOut⟩ := tail
      exact ⟨out, t, bind_step run hOut⟩
  obtain ⟨q, t, run⟩ := execution
  have dpos : 0 < d.toNat := by
    have : d.toNat ≠ 0 := fun he => den (UInt64.toNat_inj.mp he)
    omega
  obtain ⟨value, step⟩ := Core.Kernels.Specs.mulDiv64CeilSat_spec dpos room run
  exact ⟨q, t, run, value, step.2.1⟩

theorem find_leg {s : SvmState} {base mid target start : UInt64}
    (targetLt : target.toNat < 8) (startLe : start.toNat ≤ target.toNat)
    (matchTarget : Core.Kernels.Specs.LegMatch s base mid target)
    (skip : ∀ j : UInt64, start.toNat ≤ j.toNat → j.toNat < target.toNat →
      ¬ Core.Kernels.Specs.LegMatch s base mid j) :
    Core.Kernels.findLegLoop base mid start s = .ok target s := by
  generalize hFuel : target.toNat - start.toNat = fuel
  induction fuel generalizing start with
  | zero =>
    have eq : start = target := UInt64.toNat_inj.mp (by omega)
    subst start
    rw [Core.Kernels.findLegLoop]
    have live : ¬ MAX_LEGS ≤ target := fun h => by
      have hn := UInt64.le_iff_toNat_le.mp h
      change 8 ≤ target.toNat at hn
      omega
    simp only [live, ↓reduceDIte]
    refine bind_step ((Leg.get_active_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rw [ite_eq_left (bne_iff_ne.mpr matchTarget.1)]
    refine bind_step ((Leg.get_marketId_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rw [ite_eq_left (beq_iff_eq.mpr matchTarget.2)]
    rfl
  | succ fuel ih =>
    have lt : start.toNat < target.toNat := by omega
    have live : ¬ MAX_LEGS ≤ start := fun h => by
      have hn := UInt64.le_iff_toNat_le.mp h
      change 8 ≤ start.toNat at hn
      omega
    have add : (start + 1).toNat = start.toNat + 1 :=
      u64_add_toNat_noWrap (by change start.toNat + 1 < 2 ^ 64; omega)
    have next := ih (start := start + 1) (by omega)
      (fun j hlow hhigh => skip j (by omega) hhigh) (by omega)
    have no := skip start (Nat.le_refl _) lt
    rw [Core.Kernels.findLegLoop]
    simp only [live, ↓reduceDIte]
    refine bind_step ((Leg.get_active_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    split
    · rename_i active
      refine bind_step ((Leg.get_marketId_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      have other : ¬ ((Leg.read s (Core.Kernels.legPtrAt base start)).marketId == mid) = true :=
        fun h => no ⟨bne_iff_ne.mp active, beq_iff_eq.mp h⟩
      rw [ite_eq_right other]
      exact next
    · exact next

theorem leg_read_of_frame {s t : SvmState} {f idx : Ptr}
    (span : SpanValid f portfolioLayout.totalSize) (hi : idx.toNat < 8)
    (frame : MemStackOr s t (fun _ => False)) :
    portfolioLayout.readSlot t f idx = portfolioLayout.readSlot s f idx :=
  Leg.read_eq_of_memStackOr
    (portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid span) hi) frame (by simp)

theorem probe_tail {s : SvmState} {f m i slot : Ptr}
    (fspan : SpanValid f portfolioLayout.totalSize)
    (hi : i.toNat < 8) (room : MathSpecs.StackRoom s 8)
    (opened : (portfolioLayout.readSlot s f i).side ≠ SIDE_FLAT)
    (raw : 0 < (portfolioLayout.readSlot s f i).rawBasis)
    (entry : let l := portfolioLayout.readSlot s f i; let r := Market.read s m
      (if l.side == SIDE_LONG then r.kLong else r.kShort) < l.entryK)
    (bankrupt : let l := portfolioLayout.readSlot s f i; let r := Market.read s m
      let k := if l.side == SIDE_LONG then r.kLong else r.kShort
      l.posPnl.toNat + (PortfolioHeader.read s f).capital.toNat + l.lockedMm.toNat <
        min (2 ^ 64 - 1) ((l.rawBasis.toNat * (l.entryK - k).toNat +
          (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat)) :
    ∃ lossState marked post,
      (do
        let lp := Core.Kernels.legPtrAt f i
        let side ← Leg.get_side lp
        let rawB ← Leg.get_rawBasis lp
        SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.positionHealthy
        let k ← if side == SIDE_LONG then Market.get_kLong m else Market.get_kShort m
        let entryK ← Leg.get_entryK lp
        SolanaM.require (entryK > k) PErr.positionHealthy
        let loss ← Core.Kernels.mulDiv64CeilSat rawB (entryK - k) (POS_SCALE * K_SCALE)
        let avail1 ← checkedAdd64 (← Leg.get_posPnl lp)
          (← PortfolioHeader.get_capital f)
        let availTot ← checkedAdd64 avail1 (← Leg.get_lockedMm lp)
        SolanaM.require (loss > availTot) PErr.positionHealthy
        Leg.set_bankruptMark lp 1
        Leg.set_lastRefreshSlot lp slot) s = .ok () post ∧
      MemStackOr s lossState (fun _ => False) ∧
      Leg.set_bankruptMark (Core.Kernels.legPtrAt f i) 1 lossState = .ok () marked ∧
      Leg.set_lastRefreshSlot (Core.Kernels.legPtrAt f i) slot marked = .ok () post := by
  let l := portfolioLayout.readSlot s f i
  let r := Market.read s m
  let k := if l.side == SIDE_LONG then r.kLong else r.kShort
  let lp := Core.Kernels.legPtrAt f i
  let cap := (PortfolioHeader.read s f).capital
  obtain ⟨loss, t, runLoss, hLoss, frame⟩ := ceil_sat_run (a := l.rawBasis) (b := l.entryK - k)
    (d := POS_SCALE * K_SCALE) (by decide) room
  have available : l.posPnl.toNat + cap.toNat + l.lockedMm.toNat < loss.toNat := hLoss.symm ▸ bankrupt
  have enough1 : l.posPnl.toNat + cap.toNat < 2 ^ 64 := by have := loss.toNat_lt; omega
  have sum1 : (l.posPnl + cap).toNat = l.posPnl.toNat + cap.toNat := u64_add_toNat_noWrap enough1
  have enough2 : (l.posPnl + cap).toNat + l.lockedMm.toNat < 2 ^ 64 := by
    rw [sum1]
    have := loss.toNat_lt
    omega
  have greater : l.posPnl + cap + l.lockedMm < loss := by
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [u64_add_toNat_noWrap enough2, sum1]
    exact available
  have leg := leg_read_of_frame fspan hi frame
  have hdr := PortfolioHeader.read_eq_of_memStackOr
    (portfolioLayout.frame_of_spanValid fspan).hdr_spanValid frame (by simp)
  let u := t.writeU8 (lp + Leg.bankruptMarkOff) 1
  let v := u.writeU64 (lp + Leg.lastRefreshSlotOff) slot
  have mark : Leg.set_bankruptMark lp 1 t = .ok () u := rfl
  have stamp : Leg.set_lastRefreshSlot lp slot u = .ok () v := rfl
  refine ⟨t, u, v, ?_, frame, mark, stamp⟩
  refine bind_step ((Leg.get_side_ok_iff lp l.side s s).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step ((Leg.get_rawBasis_ok_iff lp l.rawBasis s s).mpr ⟨rfl, rfl⟩) ?_
  refine bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr opened, decide_eq_true raw⟩)) ?_
  by_cases side : (l.side == SIDE_LONG) = true
  all_goals first | rw [ite_eq_left side] | rw [ite_eq_right side]
  all_goals first
    | refine bind_step ((Market.get_kLong_ok_iff m k s s).mpr ⟨by simp [k, side, r], rfl⟩) ?_
    | refine bind_step ((Market.get_kShort_ok_iff m k s s).mpr ⟨by simp [k, side, r], rfl⟩) ?_
  all_goals
    refine bind_step ((Leg.get_entryK_ok_iff lp l.entryK s s).mpr ⟨rfl, rfl⟩) ?_
    refine bind_step (guard (decide_eq_true entry)) ?_
    refine bind_step runLoss ?_
    refine bind_step ((Leg.get_posPnl_ok_iff lp l.posPnl t t).mpr
      ⟨congrArg Leg.posPnl leg.symm, rfl⟩) ?_
    refine bind_step ((PortfolioHeader.get_capital_ok_iff f cap t t).mpr
      ⟨congrArg PortfolioHeader.capital hdr.symm, rfl⟩) ?_
    refine bind_step (checkedAdd64_succeeds l.posPnl cap t enough1) ?_
    refine bind_step ((Leg.get_lockedMm_ok_iff lp l.lockedMm t t).mpr
      ⟨congrArg Leg.lockedMm leg.symm, rfl⟩) ?_
    exact bind_step (checkedAdd64_succeeds _ _ t enough2)
      (bind_step (guard (decide_eq_true greater)) (bind_step mark stamp))

def probeMetas (dexKey mktKey pflKey : Pubkey) : List TxAccMeta :=
  [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pflKey, true⟩]

def probeIx : ByteArray := ⟨#[IxOp.refreshLeg, 2]⟩

/-- A loss greater than PnL, free capital and isolated margin stamps an open
leg's bankruptcy mark and refresh slot. The checked sums fit by the loss bound. -/
theorem op10_probeBankrupt_constructive
    (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (probeMetas dexKey mktKey pflKey) [] probeIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (live : (Market.readBytes m.data).status = STATUS_ACTIVE ∨
      (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis)
    (loss : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let r := Market.readBytes m.data
      let k := if l.side == SIDE_LONG then r.kLong else r.kShort
      k < l.entryK ∧
        l.posPnl.toNat + (PortfolioHeader.readBytes f.data).capital.toNat + l.lockedMm.toNat <
          min (2 ^ 64 - 1) ((l.rawBasis.toNat * (l.entryK - k).toNat +
            (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat)) :
    ∃ t f',
      Core.dispatch ACC_MEM_LO (serializeTx c (probeMetas dexKey mktKey pflKey) [] probeIx pid) =
        .ok () t ∧
      (commitTx c (probeMetas dexKey mktKey pflKey) [] t).accts pflKey = some f' ∧
      portfolioLayout.readSlotBytes f'.data idx.toNat =
        { portfolioLayout.readSlotBytes f.data idx.toNat with
          bankruptMark := 1, lastRefreshSlot := c.slot } := by
  let metas := probeMetas dexKey mktKey pflKey
  let b : TxSlotBundle c metas [] probeIx pid 3 :=
    mkStrictBundle bounds (by simp [metas, probeMetas]) (fun j =>
      txAccSpecs_all_nonDup_of_nodup c metas [] (by simpa only [metas, probeMetas, List.map_cons,
        List.map_nil] using distinct) j.val j.isLt)
  let di : Fin 3 := 0
  let mi : Fin 3 := 1
  let fi : Fin 3 := 2
  let dp := b.dataPtr di.val
  let mp := b.dataPtr mi.val
  let fp := b.dataPtr fi.val
  have ndD : b.nonDup di = true := rfl
  have ndM : b.nonDup mi = true := rfl
  have ndF : b.nonDup fi = true := rfl
  have getD : c.accts (b.key di) = some d := hd
  have getM : c.accts (b.key mi) = some m := hm
  have getF : c.accts (b.key fi) = some f := hf
  have wD : metaIsWritable metas (b.key di) = true := by
    simp [metas, probeMetas, di, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have wM : metaIsWritable metas (b.key mi) = true := by
    simp [metas, probeMetas, mi, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have wF : metaIsWritable metas (b.key fi) = true := by
    simp [metas, probeMetas, fi, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have ownD := owned_magic b (i := di) ndD getD owner.1 size.1 (by decide) magic.1 (err := PErr.invalidMagic)
  have ownM := owned_magic b (i := mi) ndM getM owner.2.1 size.2.1 (by decide) magic.2.1 (err := PErr.invalidMagic)
  have ownF := owned_magic b (i := fi) ndF getF owner.2.2 size.2.2 (by decide) magic.2.2 (err := PErr.invalidMagic)
  obtain ⟨_, _, _, _, _, _, mspan⟩ := b.lift_checkOwnedMagic ndM (by decide) ownM
  obtain ⟨_, _, _, _, _, _, fspan⟩ := b.lift_checkOwnedMagic ndF (by decide) ownF
  have ms : Market.size.toNat ≤ (b.acct mi).data.size :=
    by simp only [slot_acct b getM, size.2.1, Nat.le_refl]
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct fi).data.size :=
    by simp only [slot_acct b getF, size.2.2, Nat.le_refl]
  have preM := Market.readBytes_eq_read_pre b ndM ms
  rw [slot_acct b getM] at preM
  obtain ⟨preF, preLeg, _⟩ := portfolioLayout.readBytes_pre b (i := fi) ndF fs
  rw [slot_acct b getF] at preF preLeg
  change PortfolioHeader.readBytes f.data = PortfolioHeader.read b.sPre (b.dataPtr fi.val) at preF
  obtain ⟨clk, clock, clockFrame, sp⟩ := clock_sample b
  have market : Market.read clk mp = Market.readBytes m.data :=
    (Market.read_eq_of_memStackOr mspan clockFrame (by simp)).trans preM.symm
  have port : PortfolioHeader.read clk fp = PortfolioHeader.readBytes f.data :=
    (PortfolioHeader.read_eq_of_memStackOr (portfolioLayout.frame_of_spanValid fspan).hdr_spanValid
      clockFrame (by simp)).trans preF.symm
  have leg (j : UInt64) (hj : j.toNat < 8) :
      portfolioLayout.readSlot clk fp j = portfolioLayout.readSlotBytes f.data j.toNat := by
    rw [leg_read_of_frame fspan hj clockFrame]
    simpa only [UInt64.ofNat_toNat] using (preLeg j.toNat hj).symm
  have find : Core.Kernels.findLegLoop fp (Market.readBytes m.data).marketId 0 clk = .ok idx clk := by
    apply find_leg idxLt (Nat.zero_le _)
    · unfold Core.Kernels.Specs.LegMatch
      change (portfolioLayout.readSlot clk fp idx).active ≠ 0 ∧
        (portfolioLayout.readSlot clk fp idx).marketId = (Market.readBytes m.data).marketId
      rw [leg idx idxLt]
      exact ⟨target.1, target.2.1⟩
    · intro j _ hj matchFound
      have hlt : j.toNat < 8 := by omega
      rcases first j.toNat hj with h | h
      · exact matchFound.1 ((congrArg Leg.active (leg j hlt)).trans h)
      · exact h ((congrArg Leg.marketId (leg j hlt)).symm.trans matchFound.2)
  have room : MathSpecs.StackRoom clk 8 := by
    unfold MathSpecs.StackRoom
    rw [sp]
    decide
  have openAt : (portfolioLayout.readSlot clk fp idx).side ≠ SIDE_FLAT := by
    rw [leg idx idxLt]; exact target.2.2.2.1
  have rawAt : 0 < (portfolioLayout.readSlot clk fp idx).rawBasis := by
    rw [leg idx idxLt]; exact target.2.2.2.2
  obtain ⟨lossState, marked, t, tail, lossFrame, mark, stamp⟩ :=
    probe_tail (m := mp) (slot := c.slot) fspan idxLt room openAt rawAt
      (by dsimp only; rw [leg idx idxLt, market]; exact loss.1)
      (by dsimp only; rw [leg idx idxLt, port, market]; exact loss.2)
  let slice : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, 2⟩
  have unpack : Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, slice, b.progIdPtr) b.sPre := by
    unfold Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack unpack3 Input.parseStrict3
    have count : 3 ≤ b.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]; exact b.hLen
    have parse : Input.parse3 ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, slice, b.progIdPtr) b.sPre :=
      b.validInput.parse3_valid count
    have a := (AccountView.requireNonDup_ok_iff (b.slotPtr 0) PErr.aliasedAccounts b.sPre b.sPre).mpr
      ⟨(b.slot_info (i := di) ndD).2.2.1, rfl⟩
    have m := (AccountView.requireNonDup_ok_iff (b.slotPtr 1) PErr.aliasedAccounts b.sPre b.sPre).mpr
      ⟨(b.slot_info (i := mi) ndM).2.2.1, rfl⟩
    have f := (AccountView.requireNonDup_ok_iff (b.slotPtr 2) PErr.aliasedAccounts b.sPre b.sPre).mpr
      ⟨(b.slot_info (i := fi) ndF).2.2.1, rfl⟩
    exact bind_step (bind_step parse (bind_step a (bind_step m (bind_step f rfl)))) rfl
  have hMarket : Market.require_dex mp (AccountView.keyPtr (b.slotPtr di.val))
      PErr.dexMismatch b.sPre = .ok () b.sPre := by
    apply (Market.require_dex_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (Market.read b.sPre (b.dataPtr mi.val)).dex =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr di.val))
    rw [← preM, linked.1, b.lift_read_keyPtr (i := di) ndD]
    rfl
  have hPortfolio : PortfolioHeader.require_dex fp (AccountView.keyPtr (b.slotPtr di.val))
      PErr.dexMismatch b.sPre = .ok () b.sPre := by
    apply (PortfolioHeader.require_dex_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (PortfolioHeader.read b.sPre (b.dataPtr fi.val)).dex =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr di.val))
    rw [← preF, linked.2, b.lift_read_keyPtr (i := di) ndD]
    rfl
  have mkey := b.lift_read_keyPtr (i := mi) ndM
  have mkeyClock : readPubkey clk (AccountView.keyPtr (b.slotPtr mi.val)) = mktKey := by
    have span := b.keyPtr_spanValid (i := mi) ndM
    have eq := clockFrame.readPubkey_outside span (off := 0) (by decide) (by simp)
    rw [u64_add_0] at eq
    exact eq.trans mkey
  have linkLeg : Leg.require_market (Core.Kernels.legPtrAt fp idx)
      (AccountView.keyPtr (b.slotPtr mi.val)) PErr.marketMismatch clk = .ok () clk := by
    apply (Leg.require_market_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (portfolioLayout.readSlot clk fp idx).market = _
    rw [leg idx idxLt, target.2.2.1, mkeyClock]
  have opt : loadU8 slice.ptr 1 clk = .ok 2 clk := by
    apply (loadU8_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    have byte := LeanSVM.Verify.ChainLiveness.serializeTx_ix_readU8 c metas [] probeIx pid bounds 1 (by decide)
    have ptr := b.validInput.accPtr_toNat (Nat.le_refl b.specs.length)
    change (afterAccsPtr ACC_MEM_LO b.specs).toNat = _ at ptr
    have fit := b.validInput.noWrap
    have total : accOffsetNat b.specs b.specs.length = totalAccsBytes b.specs := rfl
    rw [total] at ptr
    have pos : STACK_MEM_HI.toNat ≤ (slice.ptr + 1).toNat := by
      change STACK_MEM_HI.toNat ≤ (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1).toNat
      have plus8 := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO b.specs) (b := 8) (by
        change (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 < 2 ^ 64; omega)
      rw [u64_add_toNat_noWrap (by rw [plus8]; change (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 + 1 < 2 ^ 64; omega),
        plus8, ptr]
      have fixed : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    have eq := clockFrame (slice.ptr + 1) (by exact fun h => h.elim (Nat.not_lt.mpr pos) id)
    exact (eq.trans byte).symm
  have hrun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO b.sPre = .ok () t := by
    unfold Core.TradeAndLiqOps.handleRefreshLeg
    refine bind_step unpack ?_
    dsimp only
    refine bind_step (bind_step (writable b (i := di) ndD wD)
      (bind_step (writable b (i := mi) ndM wM) (bind_step (writable b (i := fi) ndF wF)
        (bind_step ownD (bind_step ownM ownF))))) ?_
    refine bind_step hMarket (bind_step hPortfolio ?_)
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status preM, rfl⟩) ?_
    have status : ((Market.readBytes m.data).status == STATUS_ACTIVE ||
      (Market.readBytes m.data).status == STATUS_WINDDOWN) = true :=
      (Bool.or_eq_true _ _).mpr (live.imp beq_iff_eq.mpr beq_iff_eq.mpr)
    refine bind_step (guard status) (bind_step clock ?_)
    refine bind_step ((Market.get_marketId_ok_iff ..).mpr ⟨congrArg Market.marketId market.symm, rfl⟩)
      (bind_step find (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt))) ?_))
    refine bind_step linkLeg ?_
    have longEnough : slice.len ≥ 2 := by change (2 : UInt64) ≤ 2; decide
    rw [ite_eq_left longEnough]
    exact bind_step opt tail
  have dispatch : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    change Core.dispatch ACC_MEM_LO (serializeTx c metas [] probeIx pid) = _
    rw [route_serialized bounds (by decide)]
    exact hrun
  have frame := portfolioLayout.frame_of_spanValid fspan
  have span := portfolioLayout.slot_spanValid frame idxLt
  obtain ⟨readMark, writeMark⟩ := Leg.read_after_set_bankruptMark _ _ _ _ span mark
  obtain ⟨readStamp, writeStamp⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ span stamp
  have markWithin := portfolioLayout.memStackOr_of_slotWrite frame idxLt
    (by intro g hg; cases List.mem_singleton.mp hg; decide) writeMark
  have stampWithin := portfolioLayout.memStackOr_of_slotWrite frame idxLt
    (by intro g hg; cases List.mem_singleton.mp hg; decide) writeStamp
  have writeFrame : MemStackOr b.sPre t (b.inDirtyDataSlots [2]) := by
    have updates := markWithin.trans_same stampWithin
    exact ((clockFrame.trans_same lossFrame).weaken (fun _ h => h.elim)).trans_same
      (updates.weaken fun x hx => ⟨fi, by decide, ndF, by
        unfold inSpan at hx
        unfold inSpanNat
        omega⟩)
  obtain ⟨f', found, _, _, _, _, read, _⟩ :=
    portfolioLayout.readBytes_commitTx b rfl writeFrame (i := fi) ndF getF
      (by rw [size.2.2]; exact Nat.le_refl _) wF
  refine ⟨t, f', dispatch, found, ?_⟩
  rw [read idx.toNat idxLt, UInt64.ofNat_toNat]
  change Leg.read t (portfolioLayout.slotPtr (b.dataPtr fi.val) idx) = _
  rw [readStamp, readMark]
  change { portfolioLayout.readSlot lossState fp idx with
    bankruptMark := 1, lastRefreshSlot := c.slot } = _
  rw [leg_read_of_frame fspan idxLt lossFrame, leg idx idxLt]

/-- The active-market leg-close kernel requires zero side OI. Op 13 passes the
market's entry status to this kernel, independently of the bankruptcy mark. -/
theorem clearDeadLeg_active_side_requires_zero_oi
    (s t : SvmState) (m oiOff rawOff adlOff raw : UInt64)
    (run : Core.Kernels.closeSingleLegSide m oiOff rawOff adlOff raw false s = .ok () t) :
    s.readU64 (m + oiOff) = 0 := by
  unfold Core.Kernels.closeSingleLegSide at run
  obtain ⟨oi, s1, readOI, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp readOI
  obtain ⟨_, s1, readRaw, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := (loadU64_ok_iff ..).mp readRaw
  exact beq_iff_eq.mp (bind_require_ok run).1

open Lean in
local elab "initFreshAccount" : term =>
  pure (mkConst (mkPrivateNameCore `Percolator.Core.SimpleOps
    `Percolator.Core.SimpleOps.checkFreshAccount))

/-- A successful Op 0 requires a preallocated DEX account. In particular an
account database with every account absent cannot take a successful first
InitDex step in an Op 0 → Op 2 → tick → Op 14 trace. -/
theorem initDex_requires_preallocated_account
    {c : Chain} {pid : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (hlen : 0 < ix.size) (opcode : byteArrayRead ix 0 = IxOp.initDex)
    (run : Core.dispatch ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () t) :
    ∃ key a, c.accts key = some a ∧ a.owner = pid ∧ a.data.size = Dex.size.toNat := by
  rw [route_serialized bounds hlen, opcode] at run
  change Core.SimpleOps.handleInitDex ACC_MEM_LO (serializeTx c metas signers ix pid) =
    .ok () t at run
  unfold Core.SimpleOps.handleInitDex at run
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    Lifecycle.InitDexAccs.unpack_sound bounds parse
  have run := (bind_require_ok run).2
  obtain ⟨⟨⟩, _, signer, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := b.tx.lift_checkSigner (b.allNonDup ⟨1, by decide⟩) signer
  obtain ⟨_, run⟩ := bind_pureM_unit_ok (PureM.requireWritable _ _) run
  obtain ⟨_, _, run⟩ := bind_pureM_ok (PureM.isSigner _) run
  have run := (bind_require_ok run).2
  obtain ⟨⟨⟩, checked, check, _⟩ := (bind_ok_iff ..).mp run
  change initFreshAccount b.dexPtr b.tx.progIdPtr Dex.size b.tx.sPre = .ok () checked at check
  change (do
    AccountView.requireWritable b.dexPtr
    checkOwned b.dexPtr b.tx.progIdPtr Dex.size
    checkUninitErr b.dexPtr) b.tx.sPre = .ok () checked at check
  obtain ⟨_, check⟩ := bind_pureM_unit_ok (PureM.requireWritable _ _) check
  obtain ⟨⟨⟩, _, owned, _⟩ := (bind_ok_iff ..).mp check
  let i : Fin 6 := 0
  have nd := b.allNonDup i
  obtain ⟨_, a, hget, owner, size, _⟩ := b.tx.lift_checkOwned (i := i) nd (by decide) owned
  exact ⟨b.dexKey, a, hget, owner, size⟩

theorem op17_zeroWords_total :
    ∀ (n : Nat) (base off nWords : UInt64) (s : SvmState), nWords.toNat = n →
      ∃ s', Core.Kernels.zeroWordsLoop base off nWords s = .ok () s' := by
  intro n
  induction n with
  | zero =>
    intro base off nWords s hn
    have hz : nWords = 0 := UInt64.toNat_inj.mp (by rw [hn]; rfl)
    subst hz
    unfold Core.Kernels.zeroWordsLoop
    simp only [beq_self_eq_true, ↓reduceDIte]
    exact ⟨s, rfl⟩
  | succ k ih =>
    intro base off nWords s hn
    have hne : (nWords == 0) = false :=
      beq_eq_false_iff_ne.mpr (fun hz => by subst hz; simp at hn)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hSub : (nWords - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hn, h1]
      omega
    obtain ⟨s2, hRec⟩ := ih base (off + 8) (nWords - 1) (s.writeU64 (base + off) 0) hSub
    refine ⟨s2, ?_⟩
    unfold Core.Kernels.zeroWordsLoop
    simp only [hne, Bool.false_eq_true, ↓reduceDIte]
    exact bind_step (a := ()) ((storeU64_ok_iff base off 0 () s _).mpr rfl) hRec

theorem op17_freeLeg_total (p i : UInt64) (s : SvmState) :
    ∃ s', Core.Kernels.freeLegIfEmpty p i s = .ok () s' := by
  unfold Core.Kernels.freeLegIfEmpty
  by_cases hA : ((Leg.read s (Core.Kernels.legPtrAt p i)).active != 0) = true
  · by_cases hE : ((Leg.read s (Core.Kernels.legPtrAt p i)).side == SIDE_FLAT &&
        (Leg.read s (Core.Kernels.legPtrAt p i)).rawBasis == 0 &&
        (Leg.read s (Core.Kernels.legPtrAt p i)).posPnl == 0 &&
        (Leg.read s (Core.Kernels.legPtrAt p i)).lockedMm == 0) = true
    · obtain ⟨s1, hz⟩ := op17_zeroWords_total _ (Core.Kernels.legPtrAt p i) 0 (Leg.size >>> 3) s rfl
      refine ⟨s1, bind_step ((Leg.get_active_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_⟩
      rw [ite_eq_left hA]
      refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      refine bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      refine bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      refine bind_step ((Leg.get_lockedMm_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      rw [ite_eq_left hE]
      exact hz
    · refine ⟨s, bind_step ((Leg.get_active_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_⟩
      rw [ite_eq_left hA]
      refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      refine bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      refine bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      refine bind_step ((Leg.get_lockedMm_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      rw [ite_eq_right hE]
      rfl
  · refine ⟨s, bind_step ((Leg.get_active_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_⟩
    rw [ite_eq_right hA]
    rfl


theorem op17_sub_ok {ptr off delta err : UInt64} {s : SvmState}
    (h : delta.toNat ≤ (s.readU64 (ptr + off)).toNat) :
    ∃ r s', subU64At ptr off delta err s = .ok r s' :=
  ⟨_, _, (subU64At_ok_iff ptr off delta err _ s _).mpr
    ⟨h, rfl, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h), rfl⟩⟩

theorem op17_add_ok {ptr off delta err : UInt64} {s : SvmState}
    (h : (s.readU64 (ptr + off)).toNat + delta.toNat < 2 ^ 64) :
    ∃ r s', addU64AtErr ptr off delta err s = .ok r s' :=
  ⟨_, _, (addU64AtErr_ok_iff ptr off delta err _ s _).mpr
    ⟨h, rfl, by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h, rfl⟩⟩

open Core.Kernels.Specs in
theorem op17_pay_ctx {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (pay : UInt64)
    (hRP : pay.toNat ≤ M.realizedPool.toNat) (hRes : pay.toNat ≤ D.totalResidual.toNat)
    (hCap : H.capital.toNat + pay.toNat < 2 ^ 64)
    (hTC : D.totalCapital.toNat + pay.toNat < 2 ^ 64) :
    ∃ (s4 : SvmState) (D' : Dex) (M' : Market) (H' : PortfolioHeader),
      Ctx s0 s4 d m p lp D' M' H' L ∧
      D' = { D with totalResidual := D.totalResidual - pay, totalCapital := D.totalCapital + pay } ∧
      M' = { M with realizedPool := M.realizedPool - pay } ∧
      H' = { H with capital := H.capital + pay } ∧
      ∀ {β : Type} (k : SolanaM β) {r : β} {s' : SvmState},
        k s4 = .ok r s' → (do
          let _ ← Market.sub_realizedPool m pay
          let _ ← Dex.sub_totalResidual d pay
          let _ ← PortfolioHeader.add_capital p pay
          let _ ← Dex.add_totalCapital d pay
          k) s = .ok r s' := by
  have hM : (s.readU64 (m + Market.realizedPoolOff)).toNat = M.realizedPool.toNat := by
    rw [← c.rm]; rfl
  obtain ⟨r1, s1, h1⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.realizedPoolOff) (delta := pay) (s := s) (by rw [hM]; exact hRP)
  obtain ⟨rd1, rv1, rn1, ro1, w1⟩ := Market.read_after_sub_realizedPool _ _ _ _ _ _ f.vm h1
  rw [c.rm] at rd1 rv1 rn1 ro1
  have c1 := c.wM f (by decide) (by decide) rd1 w1
  have hD : (s1.readU64 (d + Dex.totalResidualOff)).toNat = D.totalResidual.toNat := by
    have : Dex.read s1 d = Dex.read s d := by
      rw [Dex.read_eq_of_structMemWrites f.vd f.vm (fit1 (by decide)) f.dm w1]
    rw [show (s1.readU64 (d + Dex.totalResidualOff)) = (Dex.read s1 d).totalResidual from rfl, this, c.rd]
  obtain ⟨r2, s2, h2⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalResidualOff) (delta := pay) (s := s1) (by rw [hD]; exact hRes)
  obtain ⟨rd2, rv2, rn2, ro2, w2⟩ := Dex.read_after_sub_totalResidual _ _ _ _ _ _ f.vd h2
  rw [c1.rd] at rd2 rv2 rn2 ro2
  have c2 := c1.wD f (by decide) (by decide) rd2 w2
  have hH : (s2.readU64 (p + PortfolioHeader.capitalOff)).toNat = H.capital.toNat := by
    rw [show (s2.readU64 (p + PortfolioHeader.capitalOff)) = (PortfolioHeader.read s2 p).capital from rfl, c2.rh]
  obtain ⟨r3, s3, h3⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := p)
    (off := PortfolioHeader.capitalOff) (delta := pay) (s := s2) (by rw [hH]; exact hCap)
  obtain ⟨rd3, rv3, rn3, ro3, w3⟩ := PortfolioHeader.read_after_add_capital _ _ _ _ _ f.vp h3
  rw [c2.rh] at rd3 rv3 rn3 ro3
  have c3 := c2.wH f (by decide) (by decide) rd3 w3
  have hD2 : (s3.readU64 (d + Dex.totalCapitalOff)).toNat = D.totalCapital.toNat := by
    rw [show (s3.readU64 (d + Dex.totalCapitalOff)) = (Dex.read s3 d).totalCapital from rfl, c3.rd]
  obtain ⟨r4, s4, h4⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalCapitalOff) (delta := pay) (s := s3) (by rw [hD2]; exact hTC)
  obtain ⟨rd4, rv4, rn4, ro4, w4⟩ := Dex.read_after_add_totalCapital _ _ _ _ _ f.vd h4
  rw [c3.rd] at rd4 rv4 rn4 ro4
  have c4 := c3.wD f (by decide) (by decide) rd4 w4
  exact ⟨s4, _, _, _, c4, rfl, rfl, rfl, @fun _ k _ _ hk =>
    bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 hk)))⟩


open Core.Kernels.Specs in
theorem op17_pay_if {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (pay : UInt64)
    (hRP : pay.toNat ≤ M.realizedPool.toNat) (hRes : pay.toNat ≤ D.totalResidual.toNat)
    (hCap : H.capital.toNat + pay.toNat < 2 ^ 64)
    (hTC : D.totalCapital.toNat + pay.toNat < 2 ^ 64) :
    ∃ (s4 : SvmState) (D' : Dex) (M' : Market) (H' : PortfolioHeader),
      Ctx s0 s4 d m p lp D' M' H' L ∧
      D' = { D with totalResidual := D.totalResidual - pay, totalCapital := D.totalCapital + pay } ∧
      M' = { M with realizedPool := M.realizedPool - pay } ∧
      H' = { H with capital := H.capital + pay } ∧
      ∀ {β : Type} (k : SolanaM β) {r : β} {s' : SvmState},
        k s4 = .ok r s' → (if pay > 0 then (do
          let _ ← Market.sub_realizedPool m pay
          let _ ← Dex.sub_totalResidual d pay
          let _ ← PortfolioHeader.add_capital p pay
          let _ ← Dex.add_totalCapital d pay
          k) else k) s = .ok r s' := by
  by_cases hp : pay > 0
  · obtain ⟨s4, D', M', H', c4, hD, hM, hH, run⟩ := op17_pay_ctx f c pay hRP hRes hCap hTC
    exact ⟨s4, D', M', H', c4, hD, hM, hH, @fun _ k _ _ hk => by
      rw [ite_eq_left hp]; exact run k hk⟩
  · have hz : pay = 0 := u64_eq_zero_of_not_pos hp
    subst hz
    refine ⟨s, D, M, H, c, ?_, ?_, ?_, @fun _ k _ _ hk => by rw [ite_eq_right hp]; exact hk⟩
    · cases D; simp
    · cases M; simp
    · cases H; simp


open Core.Kernels.Specs in
def Op17Wall (d m p lp : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PortfolioHeader.size x ∨
    inSpan lp Leg.size x

open Core.Kernels.Specs in
theorem op17_wall_of_ctx {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) : MemStackOr s0 s (Op17Wall d m p lp) :=
  c.w.weaken fun _ h => by
    rcases h with h | h | h | h
    · exact Or.inl (inFieldSpans_inSpan f.vd (by decide) h)
    · exact Or.inr (Or.inl (inFieldSpans_inSpan f.vm (by decide) h))
    · exact Or.inr (Or.inr (Or.inl (inFieldSpans_inSpan f.vp (by decide) h)))
    · exact Or.inr (Or.inr (Or.inr (inFieldSpans_inSpan f.vl (by decide) h)))

open Core.Kernels.Specs in
theorem op17_tail {d m p : Ptr} {i : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s : SvmState} (pay posPnl : UInt64) (hpos : 0 < posPnl.toNat)
    (hRP : pay.toNat ≤ (Market.read s m).realizedPool.toNat)
    (hRes : pay.toNat ≤ (Dex.read s d).totalResidual.toNat)
    (hCap : (PortfolioHeader.read s p).capital.toNat + pay.toNat < 2 ^ 64)
    (hTC : (Dex.read s d).totalCapital.toNat + pay.toNat < 2 ^ 64)
    (hPP : posPnl.toNat < (Market.read s m).totalPosPnl.toNat)
    (act : (Leg.read s (Core.Kernels.legPtrAt p i)).active ≠ 0)
    (flat : (Leg.read s (Core.Kernels.legPtrAt p i)).side = SIDE_FLAT)
    (raw : (Leg.read s (Core.Kernels.legPtrAt p i)).rawBasis = 0) :
    ∃ post, (do
        if pay > 0 then
          let _ ← Market.sub_realizedPool m pay
          let _ ← Dex.sub_totalResidual d pay
          let _ ← PortfolioHeader.add_capital p pay
          let _ ← Dex.add_totalCapital d pay
        if posPnl > 0 then
          let _ ← Market.sub_totalPosPnl m posPnl
        Leg.set_posPnl (Core.Kernels.legPtrAt p i) 0
        Core.Kernels.freeLegIfEmpty p i
        Core.Kernels.sweepResolvedDust d m : SolanaM Unit) s = .ok () post ∧
      Dex.read post d = { Dex.read s d with
        totalResidual := (Dex.read s d).totalResidual - pay
        totalCapital := (Dex.read s d).totalCapital + pay } ∧
      Market.read post m = { Market.read s m with
        realizedPool := (Market.read s m).realizedPool - pay
        totalPosPnl := (Market.read s m).totalPosPnl - posPnl } ∧
      PortfolioHeader.read post p = { PortfolioHeader.read s p with
        capital := (PortfolioHeader.read s p).capital + pay } ∧
      Leg.read post (Core.Kernels.legPtrAt p i) =
        (if (Leg.read s (Core.Kernels.legPtrAt p i)).lockedMm = 0 then Core.Kernels.Specs.zeroLeg
          else { Leg.read s (Core.Kernels.legPtrAt p i) with posPnl := 0 }) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i →
        Leg.read post (Core.Kernels.legPtrAt p j) = Leg.read s (Core.Kernels.legPtrAt p j)) ∧
      MemStackOr s post (Op17Wall d m p (Core.Kernels.legPtrAt p i)) := by
  have f := pf.leg hi
  have c0 : Ctx s s d m p (Core.Kernels.legPtrAt p i) (Dex.read s d) (Market.read s m)
      (PortfolioHeader.read s p) (Leg.read s (Core.Kernels.legPtrAt p i)) := Ctx.init
  obtain ⟨s4, D', M', H', c4, hD', hM', hH', hk⟩ := op17_pay_if f c0 pay hRP hRes hCap hTC
  have hT : (s4.readU64 (m + Market.totalPosPnlOff)).toNat = (Market.read s m).totalPosPnl.toNat := by
    rw [show (s4.readU64 (m + Market.totalPosPnlOff)) = (Market.read s4 m).totalPosPnl from rfl,
      c4.rm, hM']
  obtain ⟨r5, s5, h5⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.totalPosPnlOff) (delta := posPnl) (s := s4) (by rw [hT]; omega)
  obtain ⟨rd5, rv5, rn5, ro5, w5⟩ := Market.read_after_sub_totalPosPnl _ _ _ _ _ _ f.vm h5
  rw [c4.rm] at rd5 rv5 rn5 ro5
  have c5 := c4.wM f (by decide) (by decide) rd5 w5
  have h6 : Leg.set_posPnl (Core.Kernels.legPtrAt p i) 0 s5 = .ok ()
      (s5.writeU64 (Core.Kernels.legPtrAt p i + Leg.posPnlOff) 0) :=
    (storeU64_ok_iff _ _ _ () _ _).mpr rfl
  obtain ⟨hr6, w6⟩ := Leg.read_after_set_posPnl _ _ _ _ f.vl h6
  rw [c5.rl] at hr6
  have c6 := c5.wL f (by decide) (by decide) hr6 w6
  obtain ⟨s7, h7⟩ := op17_freeLeg_total p i (s5.writeU64 (Core.Kernels.legPtrAt p i + Leg.posPnlOff) 0)
  obtain ⟨w7, z7, nz7, o7, hh7, dd7, mm7⟩ :=
    Core.Kernels.Specs.freeLegIfEmpty_spec pf i hi _ s7 h7
  have L6 : Leg.read (s5.writeU64 (Core.Kernels.legPtrAt p i + Leg.posPnlOff) 0)
      (Core.Kernels.legPtrAt p i) = { Leg.read s (Core.Kernels.legPtrAt p i) with posPnl := 0 } := c6.rl
  have M6 : Market.read (s5.writeU64 (Core.Kernels.legPtrAt p i + Leg.posPnlOff) 0) m =
      { Market.read s m with
        realizedPool := (Market.read s m).realizedPool - pay
        totalPosPnl := (Market.read s m).totalPosPnl - posPnl } := by
    rw [c6.rm, hM']
  have hMne : (Market.read s7 m).totalPosPnl ≠ 0 := by
    rw [mm7, M6]
    intro hz
    have := congrArg UInt64.toNat hz
    change ((Market.read s m).totalPosPnl - posPnl).toNat = 0 at this
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))] at this
    omega
  have sweep : Core.Kernels.sweepResolvedDust d m s7 = .ok () s7 := by
    unfold Core.Kernels.sweepResolvedDust
    refine bind_step ((Market.get_totalPosPnl_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    have hne : ¬ ((Market.read s7 m).totalPosPnl == 0) = true := fun h => hMne (beq_iff_eq.mp h)
    rw [ite_eq_right hne]
    rfl
  have hposU : posPnl > 0 := Core.Kernels.Specs.u64_pos_iff.mpr hpos
  have wall6 := op17_wall_of_ctx f c6
  have full7 : MemStackOr _ s7 (Op17Wall d m p (Core.Kernels.legPtrAt p i)) :=
    MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) w7
  have wall7 := MemStackOr.trans_same wall6 full7
  refine ⟨s7, hk _ ?_, ?_, ?_, ?_, ?_, ?_, wall7⟩
  · rw [ite_eq_left hposU]
    exact bind_step h5 (bind_step h6 (bind_step h7 sweep))
  · rw [dd7, c6.rd, hD']
  · rw [mm7, M6]
  · rw [hh7, c6.rh, hH']
  · by_cases hl : (Leg.read s (Core.Kernels.legPtrAt p i)).lockedMm = 0
    · rw [ite_eq_left hl]
      refine z7 ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [L6] <;> first | assumption | done
    · rw [ite_eq_right hl]
      have : s7 = _ := nz7 (fun h => hl (by rw [L6] at h; exact h.2.2.2.2))
      rw [this, L6]
  · intro j hj hne
    rw [o7 j hj hne]
    refine Leg.read_eq_of_memStackOr (pf.leg hj).vl wall6 (fun x hx hW => ?_)
    rcases hW with h | h | h | h
    · exact not_inSpan_of_spansDisjoint (pf.leg hj).dl hx h
    · exact not_inSpan_of_spansDisjoint (pf.leg hj).ml hx h
    · exact not_inSpan_of_spansDisjoint (pf.leg hj).pl hx h
    · exact not_inSpan_of_spansDisjoint (Core.Kernels.Specs.legs_disj pf hi hj (Ne.symm hne)) hx h


def op17Metas (dexKey mktKey pflKey : Pubkey) : List TxAccMeta :=
  [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pflKey, true⟩]

def op17Ix : ByteArray := ⟨#[IxOp.claimResolved]⟩

theorem op17_leg_in_total {fp : Ptr} {idx x : UInt64} (hf : portfolioLayout.frame fp)
    (hi : idx.toNat < 8)
    (hx : inSpan (Core.Kernels.legPtrAt fp idx) Leg.size x) :
    inSpan fp portfolioLayout.totalSize x := by
  have hBH : (portfolioLayout.arrBase fp).toNat = fp.toNat + portfolioLayout.hdr.size.toNat := by
    have := hf.noWrap
    unfold TypedStructArray.arrBase
    exact u64_add_toNat_noWrap (by omega)
  have hTot := portfolioLayout.totalSize_toNat
  have hMul : (portfolioLayout.count * portfolioLayout.stride).toNat =
      portfolioLayout.count.toNat * portfolioLayout.stride.toNat :=
    (portfolioLayout.tailFrame hf).totalBytes_toNat
  have hxA := (portfolioLayout.tailFrame hf).inSpan_slotAddr_sub hi (by
    change inSpan (portfolioLayout.slotPtr fp idx) portfolioLayout.stride x at hx
    rwa [portfolioLayout.slotPtr_eq_slotAddr] at hx)
  unfold inSpan at hxA ⊢
  rw [hBH, hMul] at hxA
  rw [hTot]
  exact ⟨by omega, by omega⟩


/-- A resolved-market claim for a flat leg with positive PnL pays
`posPnl * resolvedNum / resolvedDen` into portfolio capital. -/
theorem op17_claimResolved_constructive
    (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] op17Ix)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (resolved : (Market.readBytes m.data).status = STATUS_RESOLVED)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (den : (Market.readBytes m.data).resolvedDen ≠ 0)
    (payFits : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (payPool : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat ≤ (Market.readBytes m.data).realizedPool.toNat)
    (payResidual : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat ≤ (Dex.readBytes d.data).totalResidual.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (totalCapFits : (Dex.readBytes d.data).totalCapital.toNat +
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat /
        (Market.readBytes m.data).resolvedDen.toNat < 2 ^ 64)
    (pnlRemains : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat <
      (Market.readBytes m.data).totalPosPnl.toNat) :
    ∃ t,
      Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] op17Ix pid) =
        .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      let pay : UInt64 := UInt64.ofNat ((portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
        (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat)
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = { Dex.readBytes d.data with
          totalResidual := (Dex.readBytes d.data).totalResidual - pay
          totalCapital := (Dex.readBytes d.data).totalCapital + pay } ∧
        Market.readBytes m'.data = { Market.readBytes m.data with
          realizedPool := (Market.readBytes m.data).realizedPool - pay
          totalPosPnl := (Market.readBytes m.data).totalPosPnl -
            (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl } ∧
        PortfolioHeader.readBytes f'.data = { PortfolioHeader.readBytes f.data with
          capital := (PortfolioHeader.readBytes f.data).capital + pay } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          (if (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm = 0
            then Core.Kernels.Specs.zeroLeg
            else { portfolioLayout.readSlotBytes f.data idx.toNat with posPnl := 0 }) ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  let metas := op17Metas dexKey mktKey pflKey
  let b : TxSlotBundle c metas [] op17Ix pid 3 :=
    mkStrictBundle bounds (by simp [metas, op17Metas]) (fun j =>
      txAccSpecs_all_nonDup_of_nodup c metas [] (by simpa only [metas, op17Metas, List.map_cons,
        List.map_nil] using distinct) j.val j.isLt)
  let di : Fin 3 := 0
  let mi : Fin 3 := 1
  let fi : Fin 3 := 2
  let dp := b.dataPtr di.val
  let mp := b.dataPtr mi.val
  let fp := b.dataPtr fi.val
  have ndD : b.nonDup di = true := rfl
  have ndM : b.nonDup mi = true := rfl
  have ndF : b.nonDup fi = true := rfl
  have getD : c.accts (b.key di) = some d := hd
  have getM : c.accts (b.key mi) = some m := hm
  have getF : c.accts (b.key fi) = some f := hf
  have wD : metaIsWritable metas (b.key di) = true := by
    simp [metas, op17Metas, di, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have wM : metaIsWritable metas (b.key mi) = true := by
    simp [metas, op17Metas, mi, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have wF : metaIsWritable metas (b.key fi) = true := by
    simp [metas, op17Metas, fi, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have ownD := owned_magic b (i := di) ndD getD owner.1 size.1 (by decide) magic.1 (err := PErr.invalidMagic)
  have ownM := owned_magic b (i := mi) ndM getM owner.2.1 size.2.1 (by decide) magic.2.1 (err := PErr.invalidMagic)
  have ownF := owned_magic b (i := fi) ndF getF owner.2.2 size.2.2 (by decide) magic.2.2 (err := PErr.invalidMagic)
  obtain ⟨_, _, _, _, _, _, dspan⟩ := b.lift_checkOwnedMagic ndD (by decide) ownD
  obtain ⟨_, _, _, _, _, _, mspan⟩ := b.lift_checkOwnedMagic ndM (by decide) ownM
  obtain ⟨_, _, _, _, _, _, fspan⟩ := b.lift_checkOwnedMagic ndF (by decide) ownF
  have ds : Dex.size.toNat ≤ (b.acct di).data.size :=
    by simp only [slot_acct b getD, size.1, Nat.le_refl]
  have ms : Market.size.toNat ≤ (b.acct mi).data.size :=
    by simp only [slot_acct b getM, size.2.1, Nat.le_refl]
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct fi).data.size :=
    by simp only [slot_acct b getF, size.2.2, Nat.le_refl]
  have preD := Dex.readBytes_eq_read_pre b ndD ds
  rw [slot_acct b getD] at preD
  have preM := Market.readBytes_eq_read_pre b ndM ms
  rw [slot_acct b getM] at preM
  obtain ⟨preF, preLeg, _⟩ := portfolioLayout.readBytes_pre b (i := fi) ndF fs
  rw [slot_acct b getF] at preF preLeg
  change PortfolioHeader.readBytes f.data = PortfolioHeader.read b.sPre (b.dataPtr fi.val) at preF
  have leg (j : UInt64) (hj : j.toNat < 8) :
      portfolioLayout.readSlot b.sPre fp j = portfolioLayout.readSlotBytes f.data j.toNat := by
    simpa only [UInt64.ofNat_toNat] using (preLeg j.toNat hj).symm
  have find : Core.Kernels.findLegLoop fp (Market.readBytes m.data).marketId 0 b.sPre = .ok idx b.sPre := by
    apply find_leg idxLt (Nat.zero_le _)
    · unfold Core.Kernels.Specs.LegMatch
      change (portfolioLayout.readSlot b.sPre fp idx).active ≠ 0 ∧
        (portfolioLayout.readSlot b.sPre fp idx).marketId = (Market.readBytes m.data).marketId
      rw [leg idx idxLt]
      exact ⟨target.1, target.2.1⟩
    · intro j _ hj matchFound
      have hlt : j.toNat < 8 := by omega
      rcases first j.toNat hj with h | h
      · exact matchFound.1 ((congrArg Leg.active (leg j hlt)).trans h)
      · exact h ((congrArg Leg.marketId (leg j hlt)).symm.trans matchFound.2)
  let slice : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat op17Ix.size⟩
  have unpack : Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, slice, b.progIdPtr) b.sPre := by
    unfold Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack unpack3 Input.parseStrict3
    have count : 3 ≤ b.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]; exact b.hLen
    have parse : Input.parse3 ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, slice, b.progIdPtr) b.sPre :=
      b.validInput.parse3_valid count
    have a := (AccountView.requireNonDup_ok_iff (b.slotPtr 0) PErr.aliasedAccounts b.sPre b.sPre).mpr
      ⟨(b.slot_info (i := di) ndD).2.2.1, rfl⟩
    have m := (AccountView.requireNonDup_ok_iff (b.slotPtr 1) PErr.aliasedAccounts b.sPre b.sPre).mpr
      ⟨(b.slot_info (i := mi) ndM).2.2.1, rfl⟩
    have f := (AccountView.requireNonDup_ok_iff (b.slotPtr 2) PErr.aliasedAccounts b.sPre b.sPre).mpr
      ⟨(b.slot_info (i := fi) ndF).2.2.1, rfl⟩
    exact bind_step (bind_step parse (bind_step a (bind_step m (bind_step f rfl)))) rfl
  have hMarket : Market.require_dex mp (AccountView.keyPtr (b.slotPtr di.val))
      PErr.dexMismatch b.sPre = .ok () b.sPre := by
    apply (Market.require_dex_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (Market.read b.sPre (b.dataPtr mi.val)).dex =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr di.val))
    rw [← preM, linked.1, b.lift_read_keyPtr (i := di) ndD]
    rfl
  have hPortfolio : PortfolioHeader.require_dex fp (AccountView.keyPtr (b.slotPtr di.val))
      PErr.dexMismatch b.sPre = .ok () b.sPre := by
    apply (PortfolioHeader.require_dex_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (PortfolioHeader.read b.sPre (b.dataPtr fi.val)).dex =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr di.val))
    rw [← preF, linked.2, b.lift_read_keyPtr (i := di) ndD]
    rfl
  have mkey := b.lift_read_keyPtr (i := mi) ndM
  have linkLeg : Leg.require_market (Core.Kernels.legPtrAt fp idx)
      (AccountView.keyPtr (b.slotPtr mi.val)) PErr.marketMismatch b.sPre = .ok () b.sPre := by
    apply (Leg.require_market_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    change (portfolioLayout.readSlot b.sPre fp idx).market = _
    rw [leg idx idxLt, target.2.2.1, mkey]
    rfl
  have pf : Core.Kernels.Specs.PFrame dp mp fp :=
    ⟨dspan, mspan, fspan,
      b.lift_disj_data (i := di) (j := mi) (by decide) ndD ndM ds ms,
      b.lift_disj_data (i := di) (j := fi) (by decide) ndD ndF ds fs,
      b.lift_disj_data (i := mi) (j := fi) (by decide) ndM ndF ms fs⟩
  have lpf := pf.leg idxLt
  have room : MathSpecs.StackRoom b.sPre 8 := by
    unfold MathSpecs.StackRoom
    change 8 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨q, s1, runQ, hq, _, _, hstk, _⟩ :=
    MathSpecs.mulDiv64_succeeds_full (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl
      (Market.readBytes m.data).resolvedNum (Market.readBytes m.data).resolvedDen b.sPre den
      payFits room
  have hqv : q.toNat = (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat := hq
  have hqpay : q = UInt64.ofNat ((portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat *
      (Market.readBytes m.data).resolvedNum.toNat / (Market.readBytes m.data).resolvedDen.toNat) := by
    rw [← hqv]; exact (UInt64.ofNat_toNat).symm
  have frame1 : MemStackOr b.sPre s1 (fun _ => False) :=
    Core.Kernels.Specs.memStackOr_false_of_stack hstk
  have c1 : Core.Kernels.Specs.Ctx b.sPre s1 dp mp fp (Core.Kernels.legPtrAt fp idx)
      (Dex.read b.sPre dp) (Market.read b.sPre mp) (PortfolioHeader.read b.sPre fp)
      (Leg.read b.sPre (Core.Kernels.legPtrAt fp idx)) :=
    Core.Kernels.Specs.Ctx.stackOnly Core.Kernels.Specs.Ctx.init lpf frame1
  have rD : Dex.read s1 dp = Dex.readBytes d.data := c1.rd.trans preD.symm
  have rM : Market.read s1 mp = Market.readBytes m.data := c1.rm.trans preM.symm
  have rH : PortfolioHeader.read s1 fp = PortfolioHeader.readBytes f.data := c1.rh.trans preF.symm
  have rL : Leg.read s1 (Core.Kernels.legPtrAt fp idx) =
      portfolioLayout.readSlotBytes f.data idx.toNat := c1.rl.trans (leg idx idxLt)
  obtain ⟨t, tailRun, tD, tM, tH, tL, tO, tW⟩ := op17_tail pf idxLt (s := s1) q
    (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl target.2.2.2.2.2
    (by rw [rM, hqv]; exact payPool) (by rw [rD, hqv]; exact payResidual)
    (by rw [rH, hqv]; exact capFits) (by rw [rD, hqv]; exact totalCapFits)
    (by rw [rM]; exact pnlRemains)
    (by rw [rL]; exact target.1) (by rw [rL]; exact target.2.2.2.1)
    (by rw [rL]; exact target.2.2.2.2.1)
  have hcond : ¬ (((Market.readBytes m.data).resolvedDen == 0 ||
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl == 0) = true) := by
    intro h
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · exact den (beq_iff_eq.mp h)
    · have := congrArg UInt64.toNat (beq_iff_eq.mp h)
      have h2 := target.2.2.2.2.2
      change 0 < (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat at h2
      rw [this] at h2
      exact absurd h2 (by decide)
  have flatCheck : ((portfolioLayout.readSlotBytes f.data idx.toNat).side == SIDE_FLAT &&
      (portfolioLayout.readSlotBytes f.data idx.toNat).rawBasis == 0) = true :=
    (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr target.2.2.2.1, beq_iff_eq.mpr target.2.2.2.2.1⟩
  have hrun : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO b.sPre = .ok () t := by
    unfold Core.TradeAndLiqOps.handleClaimResolved
    refine bind_step unpack ?_
    dsimp only
    refine bind_step (bind_step (writable b (i := di) ndD wD)
      (bind_step (writable b (i := mi) ndM wM) (bind_step (writable b (i := fi) ndF wF)
        (bind_step ownD (bind_step ownM ownF))))) ?_
    refine bind_step hMarket (bind_step hPortfolio ?_)
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status preM, rfl⟩)
      (bind_step (guard (beq_iff_eq.mpr resolved)) ?_)
    refine bind_step ((Market.get_marketId_ok_iff ..).mpr ⟨congrArg Market.marketId preM, rfl⟩)
      (bind_step find (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt))) ?_))
    refine bind_step linkLeg ?_
    refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side (leg idx idxLt).symm, rfl⟩)
      (bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis (leg idx idxLt).symm, rfl⟩)
        (bind_step (guard flatCheck) ?_))
    refine bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl (leg idx idxLt).symm, rfl⟩) ?_
    refine bind_step ((Market.get_resolvedNum_ok_iff ..).mpr ⟨congrArg Market.resolvedNum preM, rfl⟩) ?_
    refine bind_step ((Market.get_resolvedDen_ok_iff ..).mpr ⟨congrArg Market.resolvedDen preM, rfl⟩) ?_
    rw [ite_eq_right hcond]
    exact bind_step runQ tailRun
  have dispatch : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    change Core.dispatch ACC_MEM_LO (serializeTx c metas [] op17Ix pid) = _
    rw [route_serialized bounds (by decide)]
    exact hrun
  have hfarr := portfolioLayout.frame_of_spanValid fspan
  have dirty : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]) :=
    (frame1.weaken (fun _ h => h.elim)).trans_same (tW.weaken fun x hx => by
      rcases hx with h | h | h | h
      · have h2 : inSpan (b.dataPtr di.val) Dex.size x := h
        exact ⟨di, by decide, ndD, by unfold inSpan at h2; unfold inSpanNat; omega⟩
      · have h2 : inSpan (b.dataPtr mi.val) Market.size x := h
        exact ⟨mi, by decide, ndM, by unfold inSpan at h2; unfold inSpanNat; omega⟩
      · have h' : inSpan fp portfolioLayout.totalSize x :=
          inSpan_mono (Nat.le_refl _) (by
            have : PortfolioHeader.size.toNat ≤ portfolioLayout.totalSize.toNat := by decide
            omega) h
        have h2 : inSpan (b.dataPtr fi.val) portfolioLayout.totalSize x := h'
        exact ⟨fi, by decide, ndF, by unfold inSpan at h2; unfold inSpanNat; omega⟩
      · have h' := op17_leg_in_total hfarr idxLt h
        have h2 : inSpan (b.dataPtr fi.val) portfolioLayout.totalSize x := h'
        exact ⟨fi, by decide, ndF, by unfold inSpan at h2; unfold inSpanNat; omega⟩)
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ := Dex.readBytes_commitTx b rfl dirty ndD getD
    (by rw [size.1]; exact Nat.le_refl _) wD
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ := Market.readBytes_commitTx b rfl dirty ndM getM
    (by rw [size.2.1]; exact Nat.le_refl _) wM
  obtain ⟨f', hf', fOwn, fSz, _, fHdr, fSlots, _⟩ := portfolioLayout.readBytes_commitTx b rfl dirty
    ndF getF (by rw [size.2.2]; exact Nat.le_refl _) wF
  refine ⟨t, dispatch, ?_⟩
  intro post pay
  refine ⟨⟨d', m', f', hd', hm', hf', dOwn.trans owner.1, mOwn.trans owner.2.1,
    fOwn.trans owner.2.2, dSz, mSz, fSz, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [dRead, tD, rD, hqpay]
  · rw [mRead, tM, rM, hqpay]
  · have fHdr' : PortfolioHeader.readBytes f'.data = PortfolioHeader.read t fp := fHdr
    rw [fHdr', tH, rH, hqpay]
  · rw [fSlots idx.toNat idxLt, UInt64.ofNat_toNat]
    change Leg.read t (Core.Kernels.legPtrAt fp idx) = _
    rw [tL, rL]
  · intro j hj hne
    have hjn : (UInt64.ofNat j).toNat = j := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hjne : UInt64.ofNat j ≠ idx := fun h => hne (by
      have := congrArg UInt64.toNat h
      rw [hjn] at this
      exact this)
    rw [fSlots j hj]
    change Leg.read t (Core.Kernels.legPtrAt fp (UInt64.ofNat j)) = _
    rw [tO _ (by omega) hjne,
      Leg.read_eq_of_memStackOr (pf.leg (by omega : (UInt64.ofNat j).toNat < 8)).vl frame1
        (fun _ _ h => h)]
    have := leg (UInt64.ofNat j) (by omega)
    rw [hjn] at this
    exact this
  · intro key h1 h2 h3
    apply commitTx_not_writable_eq
    simp [op17Metas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2),
      beq_false_of_ne (Ne.symm h3)]

#print axioms serializeTx_stack_aligned
#print axioms op14_startWindDown_constructive
#print axioms op16_resolveMarket_constructive
#print axioms op10_probeBankrupt_constructive
#print axioms clearDeadLeg_active_side_requires_zero_oi
#print axioms initDex_requires_preallocated_account
#print axioms op17_claimResolved_constructive

end Percolator.Verify.TypedWindDownAndLiveness
