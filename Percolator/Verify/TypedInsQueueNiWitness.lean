import Percolator.Verify.TypedInsQueueNiTrace
import LeanSVM.Verify.Hygiene

/-!
# Concrete Compiled `InsuranceModule.dispatch` Non-Vacuity Witness (Issue #134)

Executes compiled `InsuranceModule.dispatch` Op 5 (`CancelWithdraw`) by another
LP on a real serialized chain (`b.chain ≠ a.chain`) with `withdrawDelaySlots = 10`
matching queued pending shares, instantiating BOTH `compiled_ins_queue_ni_fronting_allowed`
and `compiled_ins_buf_queue_ni_exact` with explicit protected matured insurance AND
buffer receipts and partial prorated burns (`burn = 200 ≤ 400`).
-/

namespace Percolator.Verify.TypedInsQueueNiWitness

open LeanSVM LeanSVM.Verify Percolator InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedCoreLiveOpsDischarge Percolator.Verify.TypedCorePoolNavComplete
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedWithdrawQueueNiAgave
open Percolator.Verify.TypedWithdrawQueueNi (Matured)
open Percolator.Verify.TypedQueueNiMath Percolator.Verify.TypedInsQueueNiTrace

private def wWord (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
    u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]

private def wU32 (v : UInt32) : ByteArray :=
  ByteArray.mk #[u64Byte v.toUInt64 0, u64Byte v.toUInt64 1,
    u64Byte v.toUInt64 2, u64Byte v.toUInt64 3]

private def wZeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)
private def wKey (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
private def wPub (k : Pubkey) : ByteArray := wWord k.w0 ++ wWord k.w1 ++ wWord k.w2 ++ wWord k.w3
private def wAcct (key owner : Pubkey) (data : ByteArray) : ChainAcct :=
  ⟨key, owner, 10000000, data, false⟩

private def iModProg : Pubkey := wKey 504
private def iMktKey : Pubkey := wKey 501
private def iInsPool : Pubkey := wKey 502
private def iBufPool : Pubkey := wKey 503
private def iOtherRec : Pubkey := wKey 505
private def iOtherOwn : Pubkey := wKey 506
private def iProtInsRec : Pubkey := wKey 507
private def iProtOwn : Pubkey := wKey 508
private def iProtBufRec : Pubkey := wKey 509

private def iMktData : ByteArray :=
  wU32 MAGIC_MARKET ++ ByteArray.mk #[0, 0, u64Byte 2000 0, u64Byte 2000 1] ++
    wWord 7 ++ wZeros 168 ++ wWord 6000 ++ wZeros 168 ++ wWord 0 ++
    wPub iInsPool ++ wWord 4000 ++ wPub iBufPool ++ wZeros 24

/-- 168-byte pool with `cooldownSlots = 5`, `totalShares = 2000`, `market = iMktKey`,
`withdrawDelaySlots = 10` (matching the queued pending shares), `marketId = 7`. -/
private def iPoolData (kind : UInt8) : ByteArray :=
  wU32 MAGIC_INS_POOL ++ ByteArray.mk #[0, kind, 0, 0] ++
    wWord 5 ++ wWord 2000 ++ wZeros 64 ++ wPub iMktKey ++ wZeros 32 ++ wWord 10 ++ wWord 7

private def iOtherRecData : ByteArray :=
  wWord MAGIC_INS_RECPT.toUInt64 ++ wWord 1 ++ wPub iInsPool ++ wPub iOtherOwn ++
    wWord 0 ++ wWord 1 ++ wWord 1 ++ wZeros 32

private def iProtInsRecData : ByteArray :=
  wWord MAGIC_INS_RECPT.toUInt64 ++ wWord 400 ++ wPub iInsPool ++ wPub iProtOwn ++
    wWord 0 ++ wWord 400 ++ wWord 5 ++ wWord 0 ++ wWord 0 ++ wWord 1000 ++ wWord 400

private def iProtBufRecData : ByteArray :=
  wWord MAGIC_INS_RECPT.toUInt64 ++ wWord 400 ++ wPub iBufPool ++ wPub iProtOwn ++
    wWord 0 ++ wWord 400 ++ wWord 5 ++ wWord 0 ++ wWord 0 ++ wWord 800 ++ wWord 400

private def iMktAcct : ChainAcct := wAcct iMktKey concreteTypedWorld.progId iMktData
private def iInsAcct : ChainAcct := wAcct iInsPool iModProg (iPoolData 0)
private def iBufAcct : ChainAcct := wAcct iBufPool iModProg (iPoolData 1)
private def iProtInsAcct : ChainAcct := wAcct iProtInsRec iModProg iProtInsRecData
private def iProtBufAcct : ChainAcct := wAcct iProtBufRec iModProg iProtBufRecData

private def iAccts : List ChainAcct :=
  [iMktAcct, iInsAcct, iBufAcct, wAcct iOtherRec iModProg iOtherRecData,
    wAcct iOtherOwn iModProg .empty, iProtInsAcct, iProtBufAcct]

private def iChain0 : Chain where
  accts := fun k => iAccts.find? (fun a => a.key == k)
  slot := 10
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

private def iMetas : List TxAccMeta := [⟨iOtherRec, true⟩, ⟨iOtherOwn, false⟩]
private def iIx : ByteArray := ByteArray.mk #[5]

private def iChain1 : Chain :=
  executeChainTxnWithCpi iChain0 iModProg InsuranceModule.dispatch iMetas [iOtherOwn]
    iIx defaultCpiHandler

private def iTrack : Tracking concreteTypedWorld where
  key := iMktKey
  marketId := 7
  insPool := iInsPool
  bufPool := iBufPool
  moduleId := iModProg
  cap := 2000
  insNonzero := by decide +kernel
  bufNonzero := by decide +kernel
  distinct := by decide +kernel

private def iNav : PoolNavState where
  market := iMktAcct
  insuranceShares := 2000
  buffer := ⟨4000, 2000, 0, 0, 0⟩

private theorem iLookupMkt : iChain0.accts iMktKey = some iMktAcct := by
  change iAccts.find? (fun a => a.key == iMktKey) = some iMktAcct
  unfold iAccts
  apply List.find?_cons_of_pos
  decide +kernel

private theorem iLookupIns : iChain0.accts iInsPool = some iInsAcct := by
  change iAccts.find? (fun a => a.key == iInsPool) = some iInsAcct
  unfold iAccts
  rw [List.find?_cons_of_neg (by decide +kernel)]
  apply List.find?_cons_of_pos
  decide +kernel

private theorem iLookupBuf : iChain0.accts iBufPool = some iBufAcct := by
  change iAccts.find? (fun a => a.key == iBufPool) = some iBufAcct
  unfold iAccts
  rw [List.find?_cons_of_neg (by decide +kernel), List.find?_cons_of_neg (by decide +kernel)]
  apply List.find?_cons_of_pos
  decide +kernel

private theorem iLookupProtIns : iChain0.accts iProtInsRec = some iProtInsAcct := by
  change iAccts.find? (fun a => a.key == iProtInsRec) = some iProtInsAcct
  unfold iAccts
  rw [List.find?_cons_of_neg (by decide +kernel), List.find?_cons_of_neg (by decide +kernel),
    List.find?_cons_of_neg (by decide +kernel), List.find?_cons_of_neg (by decide +kernel),
    List.find?_cons_of_neg (by decide +kernel)]
  apply List.find?_cons_of_pos
  decide +kernel

private theorem iLookupProtBuf : iChain0.accts iProtBufRec = some iProtBufAcct := by
  change iAccts.find? (fun a => a.key == iProtBufRec) = some iProtBufAcct
  unfold iAccts
  rw [List.find?_cons_of_neg (by decide +kernel), List.find?_cons_of_neg (by decide +kernel),
    List.find?_cons_of_neg (by decide +kernel), List.find?_cons_of_neg (by decide +kernel),
    List.find?_cons_of_neg (by decide +kernel), List.find?_cons_of_neg (by decide +kernel)]
  apply List.find?_cons_of_pos
  decide +kernel

private theorem iBound0 : Bound iTrack iChain0 iNav :=
  ⟨iLookupMkt, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨iInsAcct, iLookupIns, rfl, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨iBufAcct, iLookupBuf, rfl, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel⟩

private theorem iRO {k : Pubkey} (hNe : iOtherRec ≠ k) : iChain1.accts k = iChain0.accts k :=
  TypedQueueNiMath.executeChainTxnWithCpi_readOnly_eq iChain0 iModProg
    InsuranceModule.dispatch iMetas [iOtherOwn] iIx defaultCpiHandler (by
      intro m hm hw
      simp only [iMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact hNe
      · contradiction)

private theorem iBound1 : Bound iTrack iChain1 iNav :=
  ⟨(iRO (by decide +kernel)).trans iBound0.market, iBound0.live, iBound0.marketId,
    iBound0.insuranceAuthority, iBound0.bufferAuthority, iBound0.cap,
    let ⟨p, hp, hrest⟩ := iBound0.insurancePool
    ⟨p, (iRO (by decide +kernel)).trans hp, hrest⟩,
    let ⟨p, hp, hrest⟩ := iBound0.bufferPool
    ⟨p, (iRO (by decide +kernel)).trans hp, hrest⟩, iBound0.cash⟩

/-- Concrete state-changing compiled `InsuranceModule.dispatch` witness proving
non-vacuity of `compiled_ins_queue_ni_fronting_allowed` and
`compiled_ins_buf_queue_ni_exact` with realistic `withdrawDelaySlots = 10`, explicit
protected matured insurance AND buffer receipts, and partial prorated burn `200 ≤ 400`. -/
theorem compiled_ins_queue_ni_witness :
    ∃ (a b : Snapshot iTrack) (log : List (Snapshot iTrack × Snapshot iTrack)),
      CompiledInsBufQueueTrace iTrack iProtInsRec iProtBufRec a log b ∧
      b.chain ≠ a.chain ∧
      fieldNat (a.chain.acctOrEmpty iInsPool) InsPoolOff.withdrawDelaySlots = 10 ∧
      fieldNat (a.chain.acctOrEmpty iBufPool) InsPoolOff.withdrawDelaySlots = 10 ∧
      b.chain.accts iProtInsRec = a.chain.accts iProtInsRec ∧
      ProtectedInsReceipt b.chain iModProg iInsPool iProtInsRec iProtOwn 400 400 5 1000 0 ∧
      Matured 5 0 5 b.chain.slot.toNat ∧
      b.chain.accts iProtBufRec = a.chain.accts iProtBufRec ∧
      ProtectedInsReceipt b.chain iModProg iBufPool iProtBufRec iProtOwn 400 400 5 800 0 ∧
      Matured 5 0 5 b.chain.slot.toNat ∧
      proratedClaimPayout 200 6000 2000 1000 400 ≤
        proratedClaimPayout 200 (acctMktInsurance b.nav.market).toNat
          b.nav.insuranceShares 1000 400 ∧
      proratedClaimPayout 200 4000 2000 800 400 ≤
        proratedClaimPayout 200 b.nav.buffer.cash b.nav.buffer.totalShares 800 400 := by
  let a : Snapshot iTrack := ⟨iChain0, iNav, iBound0⟩
  let b : Snapshot iTrack := ⟨iChain1, iNav, iBound1⟩
  have hBnd : AgaveTxBounds iChain0 iMetas [iOtherOwn] iIx := by
    unfold AgaveTxBounds
    decide +kernel
  have hStep : CompiledInsBufQueueStep iTrack iProtInsRec iProtBufRec a b :=
    .insQueueOp hBnd (Or.inr (Or.inr (Or.inr (Or.inl (by decide +kernel))))) rfl
      ⟨rfl, rfl, rfl⟩ (by
        intro m hm hw
        simp only [iMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact ⟨by decide +kernel, by decide +kernel⟩
        · contradiction)
  have hTr : CompiledInsBufQueueTrace iTrack iProtInsRec iProtBufRec a [(a, b)] b :=
    .snoc (.refl _) hStep
  have hGood : a.nav.Good :=
    ⟨fun _ => by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hProtIns0 : ProtectedInsReceipt iChain0 iModProg iInsPool iProtInsRec iProtOwn
      400 400 5 1000 0 :=
    ⟨iProtInsAcct, iLookupProtIns, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  have hProtBuf0 : ProtectedInsReceipt iChain0 iModProg iBufPool iProtBufRec iProtOwn
      400 400 5 800 0 :=
    ⟨iProtBufAcct, iLookupProtBuf, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  have hMat0 : Matured 5 0 5 a.chain.slot.toNat := ⟨by decide +kernel, by decide +kernel⟩
  obtain ⟨hRecIEq, hProtIns1, hMatI1, _, hInsPay, _⟩ :=
    compiled_ins_queue_ni_fronting_allowed (burn := 200) hTr hGood hProtIns0 hMat0
      (by decide +kernel) (by decide +kernel)
  obtain ⟨_, _, _, hRecBEq, hProtBuf1, hMatB1, _, hBufPay⟩ :=
    compiled_ins_buf_queue_ni_exact (burnI := 200) (burnB := 200) hTr hGood
      hProtIns0 hMat0 hProtBuf0 hMat0
  have hNe : b.chain ≠ a.chain := by
    have h0 : fieldNat (iChain0.acctOrEmpty iOtherRec) InsRecOff.pendingWithdrawShares = 1 := by
      decide +kernel
    have h1 : fieldNat (iChain1.acctOrEmpty iOtherRec) InsRecOff.pendingWithdrawShares = 0 := by
      decide +kernel
    intro hEq
    have h01 := congrArg (fun c => fieldNat (c.acctOrEmpty iOtherRec) InsRecOff.pendingWithdrawShares)
      hEq
    dsimp only [a, b] at h01
    omega
  have hIns0 : (acctMktInsurance a.nav.market).toNat = 6000 := by decide +kernel
  have hF0 : (acctMktInsFronted b.nav.market).toNat = 0 := by decide +kernel
  have hIP : proratedClaimPayout 200 6000 2000 1000 400 ≤
      proratedClaimPayout 200 (acctMktInsurance b.nav.market).toNat
        b.nav.insuranceShares 1000 400 :=
    Nat.le_trans
      (Nat.le_of_eq (congrArg (fun x => proratedClaimPayout 200 x 2000 1000 400) hIns0.symm))
      (hInsPay hF0)
  have hBP := hBufPay (by
    intro e he
    simp only [List.mem_singleton] at he
    rw [he])
  exact ⟨a, b, [(a, b)], hTr, hNe, by decide +kernel, by decide +kernel,
    hRecIEq, hProtIns1, hMatI1, hRecBEq, hProtBuf1, hMatB1, hIP, hBP⟩

#print axioms compiled_ins_queue_ni_witness

end Percolator.Verify.TypedInsQueueNiWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsQueueNiWitness."
