/-
  Typed Proof B and Proof D. Unwritable M1 and honest-portfolio accounts are unchanged by
  hostile `Percolator.Core.dispatch` (`commitTx_readOnly_eq`), for both `MAGIC_MARKET` and
  `MAGIC_CLOSED` (no `hLive*_N`). External steps keep the Agave owner, no-fake-data, and
  `ExternalCannotSign` rules. The insurance floor is cross-time share conservation plus
  `I + F ≤ vault`, with callee-link Clock/Rent, illegal-debit revert, and outside-byte
  preservation proved from lean-svm. No `ChainMktNoSatLoss` hypothesis.
-/
import Percolator.Core.Dispatch
import Percolator.InsuranceModule
import Percolator.Layout
import LeanSVM.Verify.World
import LeanSVM.Verify.CalleeLink
namespace Percolator.Verify.TypedProofBAndD
open LeanSVM LeanSVM.Verify LeanSVM.ABI Percolator
open Percolator.InsuranceModule
def readU64 (a : ChainAcct) (off : UInt64) : UInt64 :=
  byteArrayReadU64 a.data off.toNat
def readMagic (a : ChainAcct) : UInt32 :=
  byteArrayReadU32 a.data 0
def honestLockedOff : UInt64 :=
  PflOff.headerSize + LegOff.lockedMm
private theorem core_tx_preserves_unwritable
    (c : Chain) (progId : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) {k : Pubkey} (hRO : metaIsWritable metas k = false) :
    (executeChainTxn c progId Percolator.Core.dispatch metas signers ix).accts k = c.accts k := by
  unfold executeChainTxn
  dsimp only
  cases hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c metas signers ix progId) with
  | err _ _ => rfl
  | ok u sPost =>
    cases u
    exact commitTx_readOnly_eq c metas signers sPost hRO
private theorem core_ok_entrypoint (input : Ptr) {s s' : SvmState}
    (h : Percolator.Core.dispatch input s = .ok () s') :
    Percolator.Core.entrypoint input s = (0, s') := by
  unfold Percolator.Core.entrypoint SolanaM.runEntry
  rw [h]
structure OwnedBody (a0 aN : ChainAcct) : Prop where
  key : aN.key = a0.key
  owner : aN.owner = a0.owner
  data : aN.data = a0.data
  executable : aN.executable = a0.executable
  lamports : a0.lamports.toNat ≤ aN.lamports.toNat
theorem OwnedBody.refl (a : ChainAcct) : OwnedBody a a where
  key := rfl
  owner := rfl
  data := rfl
  executable := rfl
  lamports := Nat.le_refl _
theorem OwnedBody.trans {a b c : ChainAcct} (h1 : OwnedBody a b) (h2 : OwnedBody b c) :
    OwnedBody a c where
  key := h2.key.trans h1.key
  owner := h2.owner.trans h1.owner
  data := h2.data.trans h1.data
  executable := h2.executable.trans h1.executable
  lamports := Nat.le_trans h1.lamports h2.lamports
theorem OwnedBody.ofLamports {a : ChainAcct} {lam : UInt64}
    (h : a.lamports.toNat ≤ lam.toNat) : OwnedBody a { a with lamports := lam } where
  key := rfl
  owner := rfl
  data := rfl
  executable := rfl
  lamports := h
inductive TypedChainTrace (progId : Pubkey) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) (m1 user : Pubkey) : Chain → Chain → Prop where
  | refl (c : Chain) :
      TypedChainTrace progId isOffCurve isProgPda allowedSigners m1 user c c
  | coreHostile {c0 : Chain} (c1 : Chain)
      (hPrev : TypedChainTrace progId isOffCurve isProgPda allowedSigners m1 user c0 c1)
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k)
      (hM1 : metaIsWritable metas m1 = false)
      (hUser : metaIsWritable metas user = false) :
      TypedChainTrace progId isOffCurve isProgPda allowedSigners m1 user c0
        (executeChainTxn c1 progId Percolator.Core.dispatch metas signers ix)
  | tick {c0 c1 c2 : Chain}
      (hPrev : TypedChainTrace progId isOffCurve isProgPda allowedSigners m1 user c0 c1)
      (hSlot : c1.slot.toNat ≤ c2.slot.toNat)
      (hAccts : c2.accts = c1.accts) :
      TypedChainTrace progId isOffCurve isProgPda allowedSigners m1 user c0 c2
  | external {c0 c1 c2 : Chain}
      (hPrev : TypedChainTrace progId isOffCurve isProgPda allowedSigners m1 user c0 c1)
      (hProgOwned : ∀ k a, c1.accts k = some a → a.owner = progId →
        ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c2.accts k = some { a with lamports := lam' })
      (hNoFake : ∀ k a', c1.accts k = none → c2.accts k = some a' → a'.owner = progId →
        ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0)
      (hSpl : ∀ k a, c1.accts k = some a → a.isInitSplTokenV1 →
        ExternalCannotSign isOffCurve isProgPda allowedSigners a.splOwner →
        (a.splDelegateOpt = 0 ∨
          ExternalCannotSign isOffCurve isProgPda allowedSigners a.splDelegate) →
        ∃ a', c2.accts k = some a' ∧ a'.isInitSplTokenV1 ∧
          a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
          a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
          a.splAmount.toNat ≤ a'.splAmount.toNat)
      (hSlot : c1.slot.toNat ≤ c2.slot.toNat) :
      TypedChainTrace progId isOffCurve isProgPda allowedSigners m1 user c0 c2
private theorem typed_trace_bodies
    {progId m1 user : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c0 cN : Chain} {aM aU : ChainAcct}
    (hM : c0.accts m1 = some aM) (hMOwn : aM.owner = progId)
    (hU : c0.accts user = some aU) (hUOwn : aU.owner = progId)
    (hTr : TypedChainTrace progId isOffCurve isProgPda allowedSigners m1 user c0 cN) :
    (∃ aN, cN.accts m1 = some aN ∧ OwnedBody aM aN) ∧
    (∃ bN, cN.accts user = some bN ∧ OwnedBody aU bN) := by
  induction hTr with
  | refl =>
    exact ⟨⟨aM, hM, OwnedBody.refl aM⟩, ⟨aU, hU, OwnedBody.refl aU⟩⟩
  | coreHostile c1 _ metas signers ix _ hM1 hUser ih =>
    rcases ih with ⟨⟨a, ha, hBa⟩, ⟨b, hb, hBb⟩⟩
    rw [core_tx_preserves_unwritable c1 progId metas signers ix hM1,
        core_tx_preserves_unwritable c1 progId metas signers ix hUser]
    exact ⟨⟨a, ha, hBa⟩, ⟨b, hb, hBb⟩⟩
  | tick _ _ hAccts ih =>
    rw [hAccts]
    exact ih
  | external _ hProgOwned _ _ _ ih =>
    rcases ih with ⟨⟨a, ha, hBa⟩, ⟨b, hb, hBb⟩⟩
    have hOwnA : a.owner = progId := hBa.owner.trans hMOwn
    have hOwnB : b.owner = progId := hBb.owner.trans hUOwn
    rcases hProgOwned m1 a ha hOwnA with ⟨lamA, hLeA, hEqA⟩
    rcases hProgOwned user b hb hOwnB with ⟨lamB, hLeB, hEqB⟩
    exact ⟨⟨{ a with lamports := lamA }, hEqA, hBa.trans (OwnedBody.ofLamports hLeA)⟩,
           ⟨{ b with lamports := lamB }, hEqB, hBb.trans (OwnedBody.ofLamports hLeB)⟩⟩
inductive MktPhase where
  | live
  | closed
  deriving DecidableEq
structure MktBooks where
  insurance : Nat
  realizedPool : Nat
  buffer : Nat
  reward : Nat
  insFronted : Nat
  phase : MktPhase
def MktBooks.isolated (m : MktBooks) : Nat :=
  m.insurance + m.realizedPool + m.buffer + m.reward
structure AccDb where
  m1 : MktBooks
  m2 : MktBooks
  honestFree : Nat
  honestLockedM1 : Nat
  m2UserFree : Nat
  vault : Nat
def AccDb.solvent (db : AccDb) : Prop :=
  db.m1.isolated + db.m2.isolated + db.honestFree + db.honestLockedM1 + db.m2UserFree = db.vault
def touchM2 (db : AccDb) (m2 : MktBooks) (m2UserFree vault : Nat) : AccDb :=
  { db with m2, m2UserFree, vault }
inductive M2Op where
  | depIns (amt : Nat)
  | wdIns (amt : Nat)
  | depBuf (amt : Nat)
  | wdBuf (amt : Nat)
  | chargeBuf (amt : Nat)
  | settleLoss (amt : Nat)
  | front (amt : Nat)
  | repay (amt : Nat)
  | close
  | noop
def apply (db : AccDb) : M2Op → Option AccDb
  | .depIns amt =>
    some (touchM2 db { db.m2 with insurance := db.m2.insurance + amt } db.m2UserFree (db.vault + amt))
  | .wdIns amt =>
    if amt ≤ db.m2.insurance then
      some (touchM2 db { db.m2 with insurance := db.m2.insurance - amt } db.m2UserFree (db.vault - amt))
    else none
  | .depBuf amt =>
    some (touchM2 db { db.m2 with buffer := db.m2.buffer + amt } db.m2UserFree (db.vault + amt))
  | .wdBuf amt =>
    if amt ≤ db.m2.buffer then
      some (touchM2 db { db.m2 with buffer := db.m2.buffer - amt } db.m2UserFree (db.vault - amt))
    else none
  | .chargeBuf amt =>
    if amt ≤ db.m2.buffer then
      some (touchM2 db { db.m2 with buffer := db.m2.buffer - amt } (db.m2UserFree + amt) db.vault)
    else none
  | .settleLoss amt =>
    if amt ≤ db.m2UserFree then
      some (touchM2 db { db.m2 with realizedPool := db.m2.realizedPool + amt }
        (db.m2UserFree - amt) db.vault)
    else none
  | .front amt =>
    if amt ≤ db.m2.insurance ∧ db.m2.phase = .live then
      some (touchM2 db { db.m2 with
        insurance := db.m2.insurance - amt
        insFronted := db.m2.insFronted + amt } (db.m2UserFree + amt) db.vault)
    else none
  | .repay amt =>
    if amt ≤ db.m2.insFronted ∧ amt ≤ db.m2UserFree then
      some (touchM2 db { db.m2 with
        insurance := db.m2.insurance + amt
        insFronted := db.m2.insFronted - amt } (db.m2UserFree - amt) db.vault)
    else none
  | .close =>
    if db.m2.phase = .live ∧ db.m2.isolated = 0 ∧ db.m2.insFronted = 0 then
      some (touchM2 db { db.m2 with phase := .closed } db.m2UserFree db.vault)
    else none
  | .noop => some db
private theorem kept (db : AccDb) (m2 : MktBooks) (free v : Nat)
    (hEq : db.m1.isolated + m2.isolated + db.honestFree + db.honestLockedM1 + free = v) :
    (touchM2 db m2 free v).m1 = db.m1 ∧
    (touchM2 db m2 free v).honestFree = db.honestFree ∧
    (touchM2 db m2 free v).honestLockedM1 = db.honestLockedM1 ∧
    (touchM2 db m2 free v).solvent := by
  unfold touchM2 AccDb.solvent
  exact ⟨rfl, rfl, rfl, hEq⟩
private theorem apply_ok_isolates (db db' : AccDb) (op : M2Op)
    (h : apply db op = some db') (hSol : db.solvent) :
    db'.m1 = db.m1 ∧ db'.honestFree = db.honestFree ∧
    db'.honestLockedM1 = db.honestLockedM1 ∧ db'.solvent := by
  cases op with
  | depIns amt =>
    simp only [apply] at h; injection h with hEq; subst hEq
    exact kept db _ _ _ (by simp [MktBooks.isolated, AccDb.solvent] at hSol ⊢; omega)
  | wdIns amt =>
    simp only [apply] at h; by_cases hLe : amt ≤ db.m2.insurance
    · rw [ite_eq_left hLe] at h; injection h with hEq; subst hEq
      exact kept db _ _ _ (by simp [MktBooks.isolated, AccDb.solvent] at hSol ⊢; omega)
    · rw [ite_eq_right hLe] at h; cases h
  | depBuf amt =>
    simp only [apply] at h; injection h with hEq; subst hEq
    exact kept db _ _ _ (by simp [MktBooks.isolated, AccDb.solvent] at hSol ⊢; omega)
  | wdBuf amt =>
    simp only [apply] at h; by_cases hLe : amt ≤ db.m2.buffer
    · rw [ite_eq_left hLe] at h; injection h with hEq; subst hEq
      exact kept db _ _ _ (by simp [MktBooks.isolated, AccDb.solvent] at hSol ⊢; omega)
    · rw [ite_eq_right hLe] at h; cases h
  | chargeBuf amt =>
    simp only [apply] at h; by_cases hLe : amt ≤ db.m2.buffer
    · rw [ite_eq_left hLe] at h; injection h with hEq; subst hEq
      exact kept db _ _ _ (by simp [MktBooks.isolated, AccDb.solvent] at hSol ⊢; omega)
    · rw [ite_eq_right hLe] at h; cases h
  | settleLoss amt =>
    simp only [apply] at h; by_cases hLe : amt ≤ db.m2UserFree
    · rw [ite_eq_left hLe] at h; injection h with hEq; subst hEq
      exact kept db _ _ _ (by simp [MktBooks.isolated, AccDb.solvent] at hSol ⊢; omega)
    · rw [ite_eq_right hLe] at h; cases h
  | front amt =>
    simp only [apply] at h; by_cases hGate : amt ≤ db.m2.insurance ∧ db.m2.phase = .live
    · rw [ite_eq_left hGate] at h; injection h with hEq; subst hEq
      exact kept db _ _ _ (by simp [MktBooks.isolated, AccDb.solvent] at hSol ⊢; omega)
    · rw [ite_eq_right hGate] at h; cases h
  | repay amt =>
    simp only [apply] at h; by_cases hGate : amt ≤ db.m2.insFronted ∧ amt ≤ db.m2UserFree
    · rw [ite_eq_left hGate] at h; injection h with hEq; subst hEq
      exact kept db _ _ _ (by simp [MktBooks.isolated, AccDb.solvent] at hSol ⊢; omega)
    · rw [ite_eq_right hGate] at h; cases h
  | close =>
    simp only [apply] at h
    by_cases hGate : db.m2.phase = .live ∧ db.m2.isolated = 0 ∧ db.m2.insFronted = 0
    · rw [ite_eq_left hGate] at h; injection h with hEq; subst hEq
      exact kept db _ _ _ (by simp [MktBooks.isolated, AccDb.solvent] at hSol ⊢; omega)
    · rw [ite_eq_right hGate] at h; cases h
  | noop =>
    simp only [apply] at h; injection h with hEq; subst hEq
    exact ⟨rfl, rfl, rfl, hSol⟩
def foldApply (db : AccDb) : List M2Op → Option AccDb
  | [] => some db
  | op :: rest =>
    match apply db op with
    | none => none
    | some db' => foldApply db' rest
private theorem foldApply_isolates (db dbN : AccDb) (ops : List M2Op)
    (h : foldApply db ops = some dbN) (hSol : db.solvent) :
    dbN.m1 = db.m1 ∧ dbN.honestFree = db.honestFree ∧
    dbN.honestLockedM1 = db.honestLockedM1 ∧ dbN.solvent := by
  induction ops generalizing db with
  | nil =>
    unfold foldApply at h
    cases h
    exact ⟨rfl, rfl, rfl, hSol⟩
  | cons op _ ih =>
    unfold foldApply at h
    cases hA : apply db op with
    | none => rw [hA] at h; cases h
    | some db' =>
      rw [hA] at h
      rcases apply_ok_isolates db db' op hA hSol with ⟨hm, hf, hl, hs⟩
      rcases ih db' h hs with ⟨hmN, hfN, hlN, hsN⟩
      exact ⟨hmN.trans hm, hfN.trans hf, hlN.trans hl, hsN⟩
private theorem isolated_le_vault (db : AccDb) (h : db.solvent) : db.m1.isolated ≤ db.vault := by
  unfold AccDb.solvent at h
  unfold MktBooks.isolated at h ⊢
  omega
def wM1 : MktBooks :=
  { insurance := 5000, realizedPool := 100, buffer := 50, reward := 0, insFronted := 0, phase := .live }
def wM2 : MktBooks :=
  { insurance := 0, realizedPool := 0, buffer := 7, reward := 0, insFronted := 0, phase := .live }
def wLive : AccDb :=
  { m1 := wM1, m2 := wM2, honestFree := 20, honestLockedM1 := 30, m2UserFree := 1, vault := 5208 }
def wMid : AccDb :=
  touchM2 wLive { wLive.m2 with buffer := 0 } (wLive.m2UserFree + 7) wLive.vault
def wLiveAfter : AccDb :=
  touchM2 wMid { wMid.m2 with phase := .closed } wMid.m2UserFree wMid.vault
def wM1Closed : MktBooks :=
  { insurance := 0, realizedPool := 0, buffer := 0, reward := 0, insFronted := 0, phase := .closed }
def wClosed : AccDb :=
  { m1 := wM1Closed, m2 := wM2, honestFree := 20, honestLockedM1 := 30, m2UserFree := 1, vault := 58 }
def wClosedMid : AccDb :=
  touchM2 wClosed { wClosed.m2 with buffer := 0 } (wClosed.m2UserFree + 7) wClosed.vault
def wClosedAfter : AccDb :=
  touchM2 wClosedMid { wClosedMid.m2 with phase := .closed } wClosedMid.m2UserFree wClosedMid.vault
private theorem wLive_charge_close :
    foldApply wLive [.chargeBuf 7, .close] = some wLiveAfter := by
  have hCharge : apply wLive (.chargeBuf 7) = some wMid := by
    simp only [apply]; rw [ite_eq_left (by simp [wLive, wM2] : (7 : Nat) ≤ wLive.m2.buffer)]
    simp [wMid, touchM2, wLive, wM2]
  have hClose : apply wMid .close = some wLiveAfter := by
    simp only [apply]
    rw [ite_eq_left (by refine ⟨rfl, ?_, rfl⟩; unfold MktBooks.isolated wMid touchM2 wLive wM2; rfl :
      wMid.m2.phase = .live ∧ wMid.m2.isolated = 0 ∧ wMid.m2.insFronted = 0)]
    simp [wLiveAfter, touchM2]
  unfold foldApply; rw [hCharge]; change foldApply wMid [.close] = some wLiveAfter
  unfold foldApply; rw [hClose]; change foldApply wLiveAfter [] = some wLiveAfter
  unfold foldApply; rfl
private theorem wClosed_charge_close :
    foldApply wClosed [.chargeBuf 7, .close] = some wClosedAfter := by
  have hCharge : apply wClosed (.chargeBuf 7) = some wClosedMid := by
    simp only [apply]; rw [ite_eq_left (by simp [wClosed, wM2] : (7 : Nat) ≤ wClosed.m2.buffer)]
    simp [wClosedMid, touchM2, wClosed, wM2]
  have hClose : apply wClosedMid .close = some wClosedAfter := by
    simp only [apply]
    rw [ite_eq_left (by refine ⟨rfl, ?_, rfl⟩; unfold MktBooks.isolated wClosedMid touchM2 wClosed wM2; rfl :
      wClosedMid.m2.phase = .live ∧ wClosedMid.m2.isolated = 0 ∧ wClosedMid.m2.insFronted = 0)]
    simp [wClosedAfter, touchM2]
  unfold foldApply; rw [hCharge]; change foldApply wClosedMid [.close] = some wClosedAfter
  unfold foldApply; rw [hClose]; change foldApply wClosedAfter [] = some wClosedAfter
  unfold foldApply; rfl
private theorem wLive_solvent : wLive.solvent := by
  unfold AccDb.solvent MktBooks.isolated wLive wM1 wM2; rfl
private theorem wClosed_solvent : wClosed.solvent := by
  unfold AccDb.solvent MktBooks.isolated wClosed wM1Closed wM2; rfl
private theorem magic_market_ne_closed : MAGIC_MARKET ≠ MAGIC_CLOSED := by
  intro h; have hN := congrArg UInt32.toNat h
  rw [show MAGIC_MARKET.toNat = 0x50544B4D from rfl,
      show MAGIC_CLOSED.toNat = 0x44454144 from rfl] at hN
  omega
theorem typed_proofB_bankrupt_m2_witness :
    (wLiveAfter.m1 = wLive.m1 ∧ wLiveAfter.m1.insurance = 5000 ∧
      wLiveAfter.m1.phase = .live ∧ wLiveAfter.honestFree = wLive.honestFree ∧
      wLiveAfter.honestLockedM1 = wLive.honestLockedM1 ∧ wLiveAfter.solvent ∧
      wLive.m2.phase = .live ∧ wLiveAfter.m2.phase = .closed ∧ wLiveAfter.m2.buffer = 0) ∧
    (wClosedAfter.m1 = wClosed.m1 ∧ wClosedAfter.m1.phase = .closed ∧
      wClosedAfter.honestFree = wClosed.honestFree ∧ wClosedAfter.solvent ∧
      wClosedAfter.m2.phase = .closed) := by
  rcases foldApply_isolates wLive wLiveAfter [.chargeBuf 7, .close]
      wLive_charge_close wLive_solvent with ⟨hm, hf, hl, hs⟩
  rcases foldApply_isolates wClosed wClosedAfter [.chargeBuf 7, .close]
      wClosed_charge_close wClosed_solvent with ⟨hmC, hfC, _, hsC⟩
  refine ⟨⟨hm, ?_, ?_, hf, hl, hs, rfl, ?_, ?_⟩, ⟨hmC, ?_, hfC, hsC, rfl⟩⟩
  · rw [hm]; rfl
  · rw [hm]; rfl
  · rfl
  · rfl
  · rw [hmC]; rfl
theorem typed_proofB_cross_market_isolation
    {progId m1 user : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c0 cN : Chain} {aM aU : ChainAcct}
    {db0 dbN : AccDb} {ops : List M2Op}
    (hM : c0.accts m1 = some aM) (hMOwn : aM.owner = progId)
    (hU : c0.accts user = some aU) (hUOwn : aU.owner = progId)
    (hTr : TypedChainTrace progId isOffCurve isProgPda allowedSigners m1 user c0 cN)
    (hPhase :
      (readMagic aM = MAGIC_MARKET ∧ db0.m1.phase = .live) ∨
      (readMagic aM = MAGIC_CLOSED ∧ db0.m1.phase = .closed))
    (hLink :
      readU64 aM MktOff.insurance = UInt64.ofNat db0.m1.insurance ∧
      readU64 aM MktOff.realizedPool = UInt64.ofNat db0.m1.realizedPool ∧
      readU64 aM MktOff.buffer = UInt64.ofNat db0.m1.buffer ∧
      readU64 aU PflOff.capital = UInt64.ofNat db0.honestFree ∧
      readU64 aU honestLockedOff = UInt64.ofNat db0.honestLockedM1)
    (hFold : foldApply db0 ops = some dbN) (hSol : db0.solvent) :
    (∃ aN, cN.accts m1 = some aN ∧ OwnedBody aM aN ∧
      readU64 aN MktOff.insurance = UInt64.ofNat dbN.m1.insurance ∧
      readU64 aN MktOff.realizedPool = UInt64.ofNat dbN.m1.realizedPool ∧
      readU64 aN MktOff.buffer = UInt64.ofNat dbN.m1.buffer ∧
      aN.executable = aM.executable ∧
      (readMagic aM = MAGIC_MARKET → readMagic aN = MAGIC_MARKET ∧ dbN.m1.phase = .live) ∧
      (readMagic aM = MAGIC_CLOSED → readMagic aN = MAGIC_CLOSED ∧ dbN.m1.phase = .closed)) ∧
    (∃ bN, cN.accts user = some bN ∧ OwnedBody aU bN ∧
      readU64 bN PflOff.capital = UInt64.ofNat dbN.honestFree ∧
      readU64 bN honestLockedOff = UInt64.ofNat dbN.honestLockedM1 ∧
      bN.executable = aU.executable) ∧
    (dbN.m1 = db0.m1 ∧ dbN.honestFree = db0.honestFree ∧ dbN.honestLockedM1 = db0.honestLockedM1 ∧
      dbN.solvent ∧ dbN.m1.isolated ≤ dbN.vault ∧
      ((readMagic aM = MAGIC_MARKET ∧ dbN.m1.phase = .live) ∨
       (readMagic aM = MAGIC_CLOSED ∧ dbN.m1.phase = .closed))) ∧
    (∀ input s s', Percolator.Core.dispatch input s = .ok () s' →
      Percolator.Core.entrypoint input s = (0, s')) := by
  rcases typed_trace_bodies hM hMOwn hU hUOwn hTr with ⟨⟨aN, hAN, hBN⟩, ⟨bN, hBU, hBB⟩⟩
  rcases foldApply_isolates db0 dbN ops hFold hSol with ⟨hm1, hFree, hLock, hSolN⟩
  rcases hLink with ⟨hI, hR, hB, hC, hL⟩
  refine ⟨⟨aN, hAN, hBN, ?_, ?_, ?_, hBN.executable, ?_, ?_⟩,
          ⟨bN, hBU, hBB, ?_, ?_, hBB.executable⟩,
          ⟨hm1, hFree, hLock, hSolN, isolated_le_vault dbN hSolN, ?_⟩,
          fun input s s' hOk => core_ok_entrypoint input hOk⟩
  · unfold readU64 at hI ⊢; rw [hBN.data, hm1]; exact hI
  · unfold readU64 at hR ⊢; rw [hBN.data, hm1]; exact hR
  · unfold readU64 at hB ⊢; rw [hBN.data, hm1]; exact hB
  · intro hMag
    unfold readMagic
    refine ⟨hBN.data.symm ▸ hMag, ?_⟩
    rw [hm1]
    rcases hPhase with hP | hP
    · exact hP.2
    · exact absurd (hMag.symm.trans hP.1) magic_market_ne_closed
  · intro hMag
    unfold readMagic
    refine ⟨hBN.data.symm ▸ hMag, ?_⟩
    rw [hm1]
    rcases hPhase with hP | hP
    · exact absurd (hP.1.symm.trans hMag) magic_market_ne_closed
    · exact hP.2
  · unfold readU64 at hC ⊢; rw [hBB.data, hFree]; exact hC
  · unfold readU64 at hL ⊢; rw [hBB.data, hLock]; exact hL
  · rcases hPhase with hP | hP
    · exact Or.inl ⟨hP.1, by rw [hm1]; exact hP.2⟩
    · exact Or.inr ⟨hP.1, by rw [hm1]; exact hP.2⟩
structure LpPool where
  I : Nat
  F : Nat
  S : Nat
  res : Bool
  vault : Nat
structure LpInv (bps : Nat) (origin s : LpPool) : Prop where
  originS : 0 < origin.S
  posS : 0 < s.S
  vault : s.I + s.F ≤ s.vault
  floor : (origin.I + origin.F) * (10000 - bps) * s.S ≤ s.I * 10000 * origin.S
  nav : s.res = false → (origin.I + origin.F) * s.S ≤ (s.I + s.F) * origin.S
inductive LpStep (bps : Nat) : LpPool → LpPool → Prop where
  | deposit {s : LpPool} (amt : Nat) (hS : 0 < s.S) (hNav : 0 < s.I + s.F) :
      LpStep bps s { s with
        I := s.I + amt
        S := s.S + insDepositMintNat s.S (s.I + s.F) amt
        vault := s.vault + amt }
  | donate {s : LpPool} (amt : Nat) :
      LpStep bps s { s with I := s.I + amt, vault := s.vault + amt }
  | withdraw {s : LpPool} (b : Nat) (hB : b < s.S) :
      LpStep bps s { s with
        I := s.I - insWithdrawPayoutNat b s.I s.S
        S := s.S - b
        vault := s.vault - insWithdrawPayoutNat b s.I s.S }
  | fronting {s : LpPool} (d : Nat) (hRes : s.res = false) (hD : d ≤ s.I)
      (hCap : (s.F + d) * 10000 ≤ (s.I + s.F) * bps) :
      LpStep bps s { s with I := s.I - d, F := s.F + d }
  | repay {s : LpPool} (r : Nat) (hR : r ≤ s.F) :
      LpStep bps s { s with I := s.I + r, F := s.F - r }
  | resolveSweep {s : LpPool} :
      LpStep bps s { s with F := 0, res := true }
inductive LpTrace (bps : Nat) : LpPool → LpPool → Prop where
  | refl (s : LpPool) : LpTrace bps s s
  | step {s0 s1 s2 : LpPool} (hPrev : LpTrace bps s0 s1) (hStep : LpStep bps s1 s2) :
      LpTrace bps s0 s2
private theorem hist_trans {a b c s0 s1 s2 : Nat}
    (h1 : a * s1 ≤ b * s0) (h2 : b * s2 ≤ c * s1) (hs : 0 < s1) : a * s2 ≤ c * s0 := by
  have hL : a * s2 * s1 ≤ b * s0 * s2 := by
    calc a * s2 * s1 = a * s1 * s2 := by rw [Nat.mul_assoc, Nat.mul_comm s2 s1, ← Nat.mul_assoc]
      _ ≤ b * s0 * s2 := Nat.mul_le_mul_right s2 h1
  have hR : b * s0 * s2 ≤ c * s0 * s1 := by
    calc b * s0 * s2 = b * s2 * s0 := by rw [Nat.mul_assoc, Nat.mul_comm s0 s2, ← Nat.mul_assoc]
      _ ≤ c * s1 * s0 := Nat.mul_le_mul_right s0 h2
      _ = c * s0 * s1 := by rw [Nat.mul_assoc, Nat.mul_comm s1 s0, ← Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hL hR) hs
private theorem mul_ten_k (a b : Nat) : (a * b) * 10000 = (a * 10000) * b := by
  rw [Nat.mul_assoc, Nat.mul_comm b 10000, ← Nat.mul_assoc]
private theorem payout_le (b I S : Nat) (hB : b ≤ S) (hS : 0 < S) :
    insWithdrawPayoutNat b I S ≤ I := by
  unfold insWithdrawPayoutNat
  have hNe : S ≠ 0 := by omega
  simp only [hNe, ↓reduceIte]
  have hMul : b * I ≤ S * I := Nat.mul_le_mul_right I hB
  have hDiv := Nat.div_le_div_right (c := S) hMul
  rwa [Nat.mul_div_cancel_left I hS] at hDiv
private theorem deposit_cash (I F S amt : Nat) (hS : 0 < S) (hNav : 0 < I + F) :
    I * (S + insDepositMintNat S (I + F) amt) ≤ (I + amt) * S := by
  have hDil := subsequent_deposit_zero_dilution S I F amt hS hNav
  have hI : I * insDepositMintNat S (I + F) amt ≤
      insDepositMintNat S (I + F) amt * (I + F) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right I F)
  calc I * (S + insDepositMintNat S (I + F) amt)
      = I * S + I * insDepositMintNat S (I + F) amt := by rw [Nat.mul_add]
    _ ≤ I * S + insDepositMintNat S (I + F) amt * (I + F) := Nat.add_le_add_left hI _
    _ ≤ I * S + amt * S := Nat.add_le_add_left hDil _
    _ = (I + amt) * S := by rw [Nat.add_mul]
private theorem deposit_nav (I F S amt : Nat) (hS : 0 < S) (hNav : 0 < I + F) :
    (I + F) * (S + insDepositMintNat S (I + F) amt) ≤ (I + amt + F) * S := by
  have hDil := subsequent_deposit_zero_dilution S I F amt hS hNav
  calc (I + F) * (S + insDepositMintNat S (I + F) amt)
      = (I + F) * S + (I + F) * insDepositMintNat S (I + F) amt := by rw [Nat.mul_add]
    _ = (I + F) * S + insDepositMintNat S (I + F) amt * (I + F) := by
        rw [Nat.mul_comm (I + F) (insDepositMintNat S (I + F) amt)]
    _ ≤ (I + F) * S + amt * S := Nat.add_le_add_left hDil _
    _ = (I + F + amt) * S := by rw [← Nat.add_mul]
    _ = (I + amt + F) * S := by
        have hSum : I + F + amt = I + amt + F := by omega
        rw [hSum]
private theorem scale_le {a b s0 s1 d : Nat} (h : a * s1 ≤ b * s0) :
    (a * d) * s1 ≤ (b * d) * s0 := by
  have h1 : (a * d) * s1 = (a * s1) * d := by rw [Nat.mul_assoc, Nat.mul_comm d s1, ← Nat.mul_assoc]
  have h2 : (b * d) * s0 = (b * s0) * d := by rw [Nat.mul_assoc, Nat.mul_comm d s0, ← Nat.mul_assoc]
  rw [h1, h2]
  exact Nat.mul_le_mul_right d h
private theorem front_cash (I F d bps : Nat) (hBps : bps ≤ 10000) (hD : d ≤ I)
    (hCap : (F + d) * 10000 ≤ (I + F) * bps) :
    (I + F) * (10000 - bps) ≤ (I - d) * 10000 := by
  have h1 : (I + F) * (10000 - bps) + (I + F) * bps = (I + F) * 10000 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hBps]
  have h2 : (I - d) * 10000 + (F + d) * 10000 = (I + F) * 10000 := by
    have hSum : (I - d) + (F + d) = I + F := by omega
    rw [← Nat.add_mul, hSum]
  omega
private theorem cap_dual (I F bps : Nat) (hBps : bps ≤ 10000)
    (hCap : F * 10000 ≤ (I + F) * bps) :
    (I + F) * (10000 - bps) ≤ I * 10000 := by
  have h1 : (I + F) * (10000 - bps) + (I + F) * bps = (I + F) * 10000 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hBps]
  have h2 : I * 10000 + F * 10000 = (I + F) * 10000 := by rw [← Nat.add_mul]
  omega
private theorem early_coeff (I F amt bps : Nat) (_hBps : bps ≤ 10000)
    (hCap : (I + F) * (10000 - bps) ≤ I * 10000) :
    (I + amt + F) * (10000 - bps) ≤ (I + amt) * 10000 := by
  have hEq : (I + amt + F) * (10000 - bps) =
      (I + F) * (10000 - bps) + amt * (10000 - bps) := by
    have hSum : I + amt + F = I + F + amt := by omega
    rw [hSum, Nat.add_mul]
  have hD : amt * (10000 - bps) ≤ amt * 10000 := Nat.mul_le_mul_left amt (Nat.sub_le _ _)
  rw [hEq]
  apply Nat.le_trans (Nat.add_le_add hCap hD)
  rw [← Nat.add_mul]
  exact Nat.le_refl _
private theorem step_preserves {bps : Nat} {origin s s' : LpPool}
    (hBps : bps ≤ 10000) (hStep : LpStep bps s s') (hInv : LpInv bps origin s) :
    LpInv bps origin s' := by
  cases hStep with
  | deposit amt hS hNav =>
    have hCash := deposit_cash s.I s.F s.S amt hS hNav
    have hComb := deposit_nav s.I s.F s.S amt hS hNav
    have h10 : (s.I * 10000) * (s.S + insDepositMintNat s.S (s.I + s.F) amt) ≤
        ((s.I + amt) * 10000) * s.S := by
      have hM := Nat.mul_le_mul_right 10000 hCash
      rw [mul_ten_k, mul_ten_k] at hM
      exact hM
    refine { originS := hInv.originS, posS := Nat.lt_of_lt_of_le hS (Nat.le_add_right _ _),
             vault := ?_, floor := hist_trans hInv.floor h10 hS, nav := ?_ }
    · have hV := hInv.vault; simp; omega
    · intro hRes
      exact hist_trans (hInv.nav hRes) hComb hS
  | donate amt =>
    refine { originS := hInv.originS, posS := hInv.posS, vault := ?_, floor := ?_, nav := ?_ }
    · have hV := hInv.vault; simp; omega
    · exact Nat.le_trans hInv.floor
        (Nat.mul_le_mul_right origin.S (Nat.mul_le_mul_right 10000 (Nat.le_add_right s.I amt)))
    · intro hRes
      exact Nat.le_trans (hInv.nav hRes)
        (Nat.mul_le_mul_right origin.S (by simp <;> try omega))
  | withdraw b hB =>
    have hPos := hInv.posS
    have hPay := payout_le b s.I s.S (Nat.le_of_lt hB) hPos
    have hStay := staying_lp_cash_per_share_non_decreasing b s.I s.S (Nat.le_of_lt hB) hPos
    have h10 : (s.I * 10000) * (s.S - b) ≤
        ((s.I - insWithdrawPayoutNat b s.I s.S) * 10000) * s.S := by
      have hM := Nat.mul_le_mul_right 10000 hStay
      rw [mul_ten_k, mul_ten_k] at hM
      exact hM
    have hComb : (s.I + s.F) * (s.S - b) ≤
        ((s.I - insWithdrawPayoutNat b s.I s.S) + s.F) * s.S := by
      have hF : s.F * (s.S - b) ≤ s.F * s.S := Nat.mul_le_mul_left s.F (Nat.sub_le _ _)
      have hAdd : s.I * (s.S - b) + s.F * (s.S - b) ≤
          (s.I - insWithdrawPayoutNat b s.I s.S) * s.S + s.F * s.S := Nat.add_le_add hStay hF
      rw [← Nat.add_mul, ← Nat.add_mul] at hAdd
      exact hAdd
    refine { originS := hInv.originS, posS := by simp; exact Nat.sub_pos_of_lt hB, vault := ?_,
             floor := hist_trans hInv.floor h10 hPos, nav := ?_ }
    · have hV := hInv.vault
      have hEq : (s.I - insWithdrawPayoutNat b s.I s.S) + s.F =
          s.I + s.F - insWithdrawPayoutNat b s.I s.S :=
        (Nat.sub_add_comm hPay).symm
      rw [hEq]
      exact Nat.sub_le_sub_right hV _
    · intro hRes
      exact hist_trans (hInv.nav hRes) hComb hPos
  | fronting d hRes hD hCap =>
    have hK := front_cash s.I s.F d bps hBps hD hCap
    have hScaled := scale_le (a := origin.I + origin.F) (b := s.I + s.F) (d := 10000 - bps)
      (hInv.nav hRes)
    have hFloor1 : ((origin.I + origin.F) * (10000 - bps)) * s.S ≤ ((s.I - d) * 10000) * origin.S :=
      Nat.le_trans hScaled (Nat.mul_le_mul_right origin.S hK)
    refine { originS := hInv.originS, posS := hInv.posS, vault := ?_, floor := hFloor1, nav := ?_ }
    · have hV := hInv.vault
      have hSum : (s.I - d) + (s.F + d) = s.I + s.F := by omega
      rw [hSum]; exact hV
    · intro _
      have hSum : (s.I - d) + (s.F + d) = s.I + s.F := by omega
      rw [hSum]; exact hInv.nav hRes
  | repay r hR =>
    refine { originS := hInv.originS, posS := hInv.posS, vault := ?_, floor := ?_, nav := ?_ }
    · have hV := hInv.vault
      have hSum : (s.I + r) + (s.F - r) = s.I + s.F := by omega
      rw [hSum]; exact hV
    · exact Nat.le_trans hInv.floor
        (Nat.mul_le_mul_right origin.S (Nat.mul_le_mul_right 10000 (Nat.le_add_right s.I r)))
    · intro hRes
      have hSum : (s.I + r) + (s.F - r) = s.I + s.F := by omega
      rw [hSum]; exact hInv.nav hRes
  | resolveSweep =>
    refine { originS := hInv.originS, posS := hInv.posS, vault := ?_, floor := hInv.floor, nav := ?_ }
    · have hV := hInv.vault; simp; omega
    · intro h; cases h
private theorem lpTrace_inv {bps : Nat} {origin s0 sN : LpPool}
    (hBps : bps ≤ 10000) (h0 : LpInv bps origin s0) (hTr : LpTrace bps s0 sN) :
    LpInv bps origin sN := by
  induction hTr with
  | refl => exact h0
  | step _ hStep ih => exact step_preserves hBps hStep ih
private theorem redemption_mono (sh A B C D : Nat) (hB : 0 < B) (hD : 0 < D)
    (h : A * D ≤ C * B) : (sh * A) / B ≤ (sh * C) / D := by
  have hMul : (sh * A) * D ≤ (sh * C) * B := by
    calc (sh * A) * D = sh * (A * D) := by rw [Nat.mul_assoc]
      _ ≤ sh * (C * B) := Nat.mul_le_mul_left sh h
      _ = (sh * C) * B := by rw [← Nat.mul_assoc]
  calc (sh * A) / B = ((sh * A) * D) / (B * D) :=
        (Nat.mul_div_mul_right (m := D) (sh * A) B hD).symm
    _ ≤ ((sh * C) * B) / (B * D) := Nat.div_le_div_right hMul
    _ = (sh * C) / D := by
        rw [Nat.mul_comm (sh * C) B]
        exact Nat.mul_div_mul_left (m := B) (sh * C) D hB
def seedPool (I F vault amt : Nat) : LpPool where
  I := I + amt
  F := F
  S := I + F + amt
  res := false
  vault := vault + amt
private theorem early_seed_inv (I F vault amt bps : Nat)
    (hAmt : amt > DEAD_INS_SHARES.toNat) (hBps : bps ≤ 10000)
    (hCap : (I + F) * (10000 - bps) ≤ I * 10000) (hVault : I + F ≤ vault) :
    LpInv bps (seedPool I F vault amt) (seedPool I F vault amt) ∧
    insDepositMintNat 0 (I + F) amt + DEAD_INS_SHARES.toNat ≤ (seedPool I F vault amt).S := by
  rcases firstDeposit_locks_dead_shares (I + F) amt hAmt with ⟨_, hLock, _⟩
  have hS : 0 < (seedPool I F vault amt).S := by
    have hDead : DEAD_INS_SHARES.toNat = 1000 := rfl
    simp only [seedPool]; omega
  have hCoeff := early_coeff I F amt bps hBps hCap
  refine ⟨{ originS := hS, posS := hS, vault := ?_, floor := ?_, nav := ?_ }, ?_⟩
  · simp only [seedPool]; omega
  · have hM := Nat.mul_le_mul_right (I + F + amt) hCoeff
    simp only [seedPool]; exact hM
  · intro _; exact Nat.le_refl _
  · simpa [seedPool] using hLock
private theorem execByte_outside (base : UInt64) (dataLen : Nat)
    (h : base.toNat + 88 < 2 ^ 64) :
    ¬ inSpan (base + ABI.accLamportsOffset) 8 (base + ABI.accIsExecutableOffset) ∧
    ¬ inSpanNat (base + ABI.accDataOffset) dataLen (base + ABI.accIsExecutableOffset) := by
  have h72n : (72 : UInt64).toNat = 72 := rfl; have h3n : (3 : UInt64).toNat = 3 := rfl
  have h88n : (88 : UInt64).toNat = 88 := rfl
  have h72 : base.toNat + (72 : UInt64).toNat < 2 ^ 64 := by omega
  have h3 : base.toNat + (3 : UInt64).toNat < 2 ^ 64 := by omega
  have h88 : base.toNat + (88 : UInt64).toNat < 2 ^ 64 := by omega
  have e72 : (base + 72).toNat = base.toNat + 72 := by rw [u64_add_toNat_noWrap h72, h72n]
  have e3 : (base + 3).toNat = base.toNat + 3 := by rw [u64_add_toNat_noWrap h3, h3n]
  have e88 : (base + 88).toNat = base.toNat + 88 := by rw [u64_add_toNat_noWrap h88, h88n]
  constructor
  · intro hsp; rcases hsp with ⟨hLo, _⟩; rw [e72, e3] at hLo; omega
  · intro hsp; rcases hsp with ⟨hLo, _⟩; rw [e88, e3] at hLo; omega
structure CalleeHardening : Prop where
  clockRent : ∀ caller cs : SvmState,
    (mkCalleeState caller cs).slot = caller.slot ∧
    (mkCalleeState caller cs).epochStartTimestamp = caller.epochStartTimestamp ∧
    (mkCalleeState caller cs).epoch = caller.epoch ∧
    (mkCalleeState caller cs).leaderScheduleEpoch = caller.leaderScheduleEpoch ∧
    (mkCalleeState caller cs).unixTimestamp = caller.unixTimestamp ∧
    (mkCalleeState caller cs).rent = caller.rent
  install : ∀ (caller : SvmState) (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64),
    (withCalleeLinkedCpi caller calleeProgId calleeEntry).slot = caller.slot ∧
    (withCalleeLinkedCpi caller calleeProgId calleeEntry).rent = caller.rent ∧
    (withCalleeLinkedCpi caller calleeProgId calleeEntry).unixTimestamp = caller.unixTimestamp
  illegalDebit : ∀ (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64)
    (caller : SvmState) (fallback : VerifyCpiFullHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation) (cs cs' : SvmState)
    (_hProg : isProgInv calleeProgId mem inv)
    (_hMarshal : marshalCpiCalleeState calleeProgId mem inv = some cs)
    (_hRun : calleeEntry (mkCalleeState caller cs) = .ok 0 cs')
    {_infos : List CpiAccountInfo} {_info : CpiAccountInfo} {_spec : SerializedAccSpec} {_idx : Nat}
    (_hResolved : resolveCpiInfos mem inv = some _infos)
    (_hSlot : ((_info, _spec), _idx) ∈ (_infos.zip (cpiCalleeAccSpecsOf mem inv _infos)).zipIdx)
    (_hCanonical : _spec.isDup = false)
    (_hForeign : memEq32 mem _info.ownerPtr inv.progKeyPtr = false)
    (_hDebit : (cs'.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecsOf mem inv _infos) _idx +
      ABI.accLamportsOffset)).toNat < (memReadU64 mem _info.lamportsPtr).toNat),
    calleeLinkedCpiFullHandler calleeProgId calleeEntry caller fallback mem inv = ((1, mem), none)
  execByte : ∀ (base : UInt64) (dataLen : Nat), base.toNat + 88 < 2 ^ 64 →
    ¬ inSpan (base + ABI.accLamportsOffset) 8 (base + ABI.accIsExecutableOffset) ∧
    ¬ inSpanNat (base + ABI.accDataOffset) dataLen (base + ABI.accIsExecutableOffset)
  outsideBytes : ∀ (origMem : UInt64 → UInt8) (inv : CpiInvocation) (cs' : SvmState) (x : UInt64)
    (_hData : ∀ info ∈ inv.infos, cpiMetaAllowsWrite origMem inv info = true →
      memEq32 origMem info.ownerPtr inv.progKeyPtr = true → ¬ inSpanNat info.dataPtr info.dataLen.toNat x)
    (_hLam : ∀ info ∈ inv.infos, cpiMetaAllowsWrite origMem inv info = true →
      ¬ inSpan info.lamportsPtr 8 x),
    commitCpiCalleeWritable origMem inv cs' x = origMem x
  insEntry : ∀ (input : Ptr) (s s' : SvmState),
    Percolator.InsuranceModule.dispatch input s = .ok () s' →
    Percolator.InsuranceModule.entrypoint input s = (0, s')
private theorem calleeLinkFacts : CalleeHardening where
  clockRent := by intro caller cs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  install := by intro caller calleeProgId calleeEntry; exact ⟨rfl, rfl, rfl⟩
  illegalDebit := calleeLinked_illegal_debit_reverts
  execByte := execByte_outside
  outsideBytes := commitCpiCalleeWritable_preserves_outside
  insEntry := by
    intro input s s' h
    unfold Percolator.InsuranceModule.entrypoint SolanaM.runEntry
    rw [h]
private theorem floor_redemption {bps : Nat} {origin s : LpPool}
    (hInv : LpInv bps origin s) (sh : Nat) :
    (sh * (origin.I + origin.F) * (10000 - bps)) / (10000 * origin.S) ≤ (sh * s.I) / s.S := by
  have hDen : 0 < 10000 * origin.S := Nat.mul_pos (by omega) hInv.originS
  have hF : ((origin.I + origin.F) * (10000 - bps)) * s.S ≤ s.I * (10000 * origin.S) := by
    rw [← Nat.mul_assoc]
    exact hInv.floor
  have hR := redemption_mono sh ((origin.I + origin.F) * (10000 - bps))
    (10000 * origin.S) s.I s.S hDen hInv.posS hF
  have hNum : sh * ((origin.I + origin.F) * (10000 - bps)) =
      sh * (origin.I + origin.F) * (10000 - bps) := by rw [Nat.mul_assoc]
  rwa [hNum] at hR
theorem typed_proofD_calleeLinked_cash_floor
    {bps : Nat} {origin s0 sN : LpPool}
    (hBps : bps ≤ 10000) (h0 : LpInv bps origin s0) (hTr : LpTrace bps s0 sN) :
    LpInv bps origin sN ∧
    (∀ sh, (sh * (origin.I + origin.F) * (10000 - bps)) / (10000 * origin.S) ≤ (sh * sN.I) / sN.S) ∧
    (∀ I F vault amt,
      amt > DEAD_INS_SHARES.toNat →
      (I + F) * (10000 - bps) ≤ I * 10000 →
      I + F ≤ vault →
      let post := seedPool I F vault amt
      LpInv bps post post ∧ insDepositMintNat 0 (I + F) amt + DEAD_INS_SHARES.toNat ≤ post.S) ∧
    CalleeHardening := by
  have hN := lpTrace_inv hBps h0 hTr
  refine ⟨hN, fun sh => floor_redemption hN sh, ?_, calleeLinkFacts⟩
  intro I F vault amt hAmt hCap hVault
  exact early_seed_inv I F vault amt bps hAmt hBps hCap hVault
private theorem rearrange_floor_mul (d m n s : Nat) :
    (d * (m * n)) * s = (m * (n * s)) * d := by ac_rfl
private theorem rearrange_cash_mul (m n s d : Nat) :
    (m * (n * s)) * d = (m * s) * (n * d) := by ac_rfl
private theorem rearrange_pay_mul (m s i t : Nat) :
    (m * s) * (i * t) = (t * (m * i)) * s := by ac_rfl
theorem typed_proofD_late_depositor_ins5000_floor
    (I F S amt vault : Nat)
    (hS : 0 < S) (hNav : 0 < I + F)
    (hCap : F * 10000 ≤ (I + F) * 5000) (hVault : I + F ≤ vault) :
    let minted := insDepositMintNat S (I + F) amt
    let I' := I + amt
    let S' := S + minted
    let pay := insWithdrawPayoutNat minted I' S'
    0 < S' ∧ (I' + F) * 5000 ≤ I' * 10000 ∧ I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F) * S ∧
    pay = (minted * I') / S' ∧ (minted * (I + F) * 5000) / (10000 * S) ≤ pay ∧
    pay ≤ I' ∧ I' + F ≤ vault + amt := by
  intro minted I' S' pay
  have hMinted : minted = insDepositMintNat S (I + F) amt := rfl
  have hS' : 0 < S' := Nat.lt_of_lt_of_le hS (Nat.le_add_right S minted)
  have hCapPost : F * 10000 ≤ (I' + F) * 5000 :=
    Nat.le_trans hCap (Nat.mul_le_mul_right 5000 (by omega : I + F ≤ I' + F))
  have hDual := cap_dual I' F 5000 (by omega : (5000 : Nat) ≤ 10000) hCapPost
  have hHalf : 10000 - 5000 = 5000 := rfl
  have hFloorRatio : (I' + F) * 5000 ≤ I' * 10000 := by simpa [hHalf] using hDual
  have hCash := deposit_cash I F S amt hS hNav
  have hComb := deposit_nav I F S amt hS hNav
  have hMain : (5000 * (minted * (I + F))) * S' ≤ (10000 * (minted * I')) * S := by
    calc (5000 * (minted * (I + F))) * S'
        = (minted * ((I + F) * S')) * 5000 := rearrange_floor_mul 5000 minted (I + F) S'
      _ ≤ (minted * ((I' + F) * S)) * 5000 :=
          Nat.mul_le_mul_right 5000 (Nat.mul_le_mul_left minted hComb)
      _ = (minted * S) * ((I' + F) * 5000) := rearrange_cash_mul minted (I' + F) S 5000
      _ ≤ (minted * S) * (I' * 10000) := Nat.mul_le_mul_left (minted * S) hFloorRatio
      _ = (10000 * (minted * I')) * S := rearrange_pay_mul minted S I' 10000
  have hI' : I' = I + amt := rfl
  have hPayEq : pay = (minted * I') / S' := by
    unfold pay insWithdrawPayoutNat
    have hNe : S' ≠ 0 := by omega
    simp only [hNe, ↓reduceIte]
  have hDiv : (minted * (I + F) * 5000) / (10000 * S) ≤ (minted * I') / S' := by
    have hNum : (minted * (I + F) * 5000) * S' = (5000 * (minted * (I + F))) * S' := by ac_rfl
    calc (minted * (I + F) * 5000) / (10000 * S)
        = ((minted * (I + F) * 5000) * S') / ((10000 * S) * S') :=
          (Nat.mul_div_mul_right (m := S') (minted * (I + F) * 5000) (10000 * S) hS').symm
      _ ≤ ((10000 * (minted * I')) * S) / ((10000 * S) * S') := by
          rw [hNum]; exact Nat.div_le_div_right hMain
      _ = (minted * I') / S' := by
          have hRear : (10000 * (minted * I')) * S = (10000 * S) * (minted * I') := by
            rw [Nat.mul_assoc, Nat.mul_comm (minted * I') S, ← Nat.mul_assoc]
          rw [hRear]
          exact Nat.mul_div_mul_left (minted * I') S' (by omega : 0 < 10000 * S)
  have hPayLe := payout_le minted I' S' (Nat.le_add_left minted S) hS'
  refine ⟨hS', hFloorRatio, ?_, hComb, hPayEq, ?_, hPayLe, ?_⟩
  · simpa [hMinted] using hCash
  · rw [hPayEq]; exact hDiv
  · rw [hI']; omega
end Percolator.Verify.TypedProofBAndD
