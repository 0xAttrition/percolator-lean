/-
  Commit-frame helpers for cross-market liquidation preservation (Issue #137 P2):
  - `commit_preserves_prog_acct`: any program-owned account outside `[0, 1, 2] ++ ex` is preserved
    across `commitTx` (including classic SPL and Token-2022 CPIs via `cpiOwnKeep`).
  - `commit_readback_slot7`: post-`commitTx` readback of the mode-1 taker portfolio at slot 7.
-/
import Percolator.Verify.TypedLiqPrefix
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1
open Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedLiqFeeCpi Percolator.Verify.TypedLiqPrefix

namespace Percolator.Verify.TypedLiqCommitFrame

/-- Any program-owned account `k` (`owner = pid ≠ splTokenProgId`) outside `[0, 1, 2] ++ ex`
    preserves `owner`, `data`, and `executable` across `commitTx` (even if passed in slots 3/5). -/
theorem commit_preserves_prog_acct {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas sg ix pid 7) (hNeSpl : pid ≠ splTokenProgId)
    {slotIdx freeCap legLock liqFee : UInt64} {sFeeIn sFee sPost : SvmState} {ex : List Nat}
    (feeOut : LiqFeeOut b hCpi slotIdx freeCap legLock liqFee sFeeIn sFee)
    (tailFoot : MemStackOr sFee sPost (DirtyData b ([0, 1, 2] ++ ex)))
    (hAllMem : MemStackOr (b.sPreCpi hCpi) sPost
      (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots [5, 3] x) ∨
        x.toNat < ACC_MEM_LO.toNat))
    {k : Pubkey} {a : ChainAcct} (hOld : c.accts k = some a) (hOwn : a.owner = pid)
    (hClean : ∀ i (hi : i < metas.length), i ∈ [0, 1, 2] ++ ex → (metas[i]'hi).key ≠ k) :
    ∃ a', (commitTx c metas sg sPost).accts k = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data ∧ a'.executable = a.executable := by
  apply commitTx_data_unchanged_of_mem_agree c metas sg ix pid sPost k a b.hB hOld
  intro j hj hkj hndj
  have hNotEx : j ∉ [0, 1, 2] ++ ex := fun hMem => hClean j hj hMem hkj
  have hAcctJ : c.acctOrEmpty (metas[j]'hj).key = a := by
    rw [hkj]
    exact AgaveAuto.acctOrEmpty_eq_of_lookup hOld
  have hInfo := serializeTx_slot_info c metas sg ix pid b.hB hj hndj
  have hPreMem := serializeTxWithCpi_mem c metas sg ix pid hCpi
  have hNW : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 + a.data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    rw [← hAcctJ]
    exact hInfo.2.1
  have hNWp : (b.slotPtr j).toNat + 88 + a.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hNW
  have h40Off : (40 : UInt64).toNat = 40 := rfl
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h40 : (b.slotPtr j + 40).toNat = (b.slotPtr j).toNat + 40 :=
    (u64_add_toNat_noWrap (by omega)).trans (by omega)
  have h80 : (b.slotPtr j + ABI.accDataLenOffset).toNat = (b.slotPtr j).toNat + 80 :=
    (u64_add_toNat_noWrap (by omega)).trans (by omega)
  have h88 : (AccountView.dataPtr (b.slotPtr j)).toNat = (b.slotPtr j).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hSlotMem : ∀ x, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)
      a.data.size x → sPost.mem x = (serializeTx c metas sg ix pid).mem x := fun x hx => by
    have hFull : inSlotFull (b.slotPtr j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      rw [hAcctJ]
      exact inSlotHeaderOrData_sub_inSlotFull hNW hx
    by_cases h35 : j = 3 ∨ j = 5
    · have hTailEq : sPost.mem x = sFee.mem x := by
        have hLo : STACK_MEM_HI.toNat ≤ x.toNat :=
          Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
            (inSlotHeaderOrData_ge_accLo hInfo.1 hNW hx)
        exact tailFoot x fun h => h.elim (Nat.not_lt_of_ge hLo) fun hd =>
          slot_avoid b (ds0 := [0, 1, 2] ++ ex) (ds1 := []) hj hndj nofun hFull (Or.inl hNotEx)
            (Or.inl (Or.inl hd))
      have hj7 : j < 7 := by omega
      let jf : Fin 7 := ⟨j, hj7⟩
      have hjf : jf = 3 ∨ jf = 5 := by
        rcases h35 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hOwnJ : (b.acct jf).owner = pid := by
        change (c.acctOrEmpty (metas[j]'hj).key).owner = pid
        rw [hAcctJ]
        exact hOwn
      have hHx : inSpan (AccountView.ownerPtr (b.slotPtr jf.val)) 32 x ∨
          inSpanNat (b.slotPtr jf.val + ABI.accDataLenOffset) (8 + (b.acct jf).data.size) x := by
        have hSzEq : (b.acct jf).data.size = a.data.size := by
          change (c.acctOrEmpty (metas[j]'hj).key).data.size = a.data.size
          rw [hAcctJ]
        rcases hx with hO | hL | hD
        · exact Or.inl hO
        · refine Or.inr ?_
          change (b.slotPtr j + ABI.accDataLenOffset).toNat ≤ x.toNat ∧
            x.toNat < (b.slotPtr j + ABI.accDataLenOffset).toNat + 8 at hL
          change (b.slotPtr j + ABI.accDataLenOffset).toNat ≤ x.toNat ∧
            x.toNat < (b.slotPtr j + ABI.accDataLenOffset).toNat + (8 + (b.acct jf).data.size)
          rw [h80] at hL ⊢
          omega
        · refine Or.inr ?_
          change (AccountView.dataPtr (b.slotPtr j)).toNat ≤ x.toNat ∧
            x.toNat < (AccountView.dataPtr (b.slotPtr j)).toNat + a.data.size at hD
          change (b.slotPtr j + ABI.accDataLenOffset).toNat ≤ x.toNat ∧
            x.toNat < (b.slotPtr j + ABI.accDataLenOffset).toNat + (8 + (b.acct jf).data.size)
          rw [h80, hSzEq]
          rw [h88] at hD
          omega
      exact hTailEq.trans ((feeOut.cpiOwnKeep jf hjf hOwnJ hNeSpl x hHx).trans (congrFun hPreMem x))
    · have hNot53 : j ∉ ([5, 3] : List Nat) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      have hSpan : inSpanNat (b.slotPtr j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x := by
        rw [hAcctJ]
        rcases hx with hO | hL | hD
        · unfold inSpanNat at hO ⊢
          change (b.slotPtr j + 40).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr j + 40).toNat + 32 at hO
          rw [h40] at hO
          omega
        · unfold inSpanNat at hL ⊢
          change (b.slotPtr j + ABI.accDataLenOffset).toNat ≤ x.toNat ∧
            x.toNat < (b.slotPtr j + ABI.accDataLenOffset).toNat + 8 at hL
          rw [h80] at hL
          omega
        · unfold inSpanNat at hD ⊢
          change (AccountView.dataPtr (b.slotPtr j)).toNat ≤ x.toNat ∧
            x.toNat < (AccountView.dataPtr (b.slotPtr j)).toNat + a.data.size at hD
          rw [h88] at hD
          omega
      exact (mem_clean hAllMem hj hndj hNot53 (Or.inl hNotEx) (Nat.le_refl _) hSpan).trans
        (congrFun hPreMem x)
  exact ⟨fun x hx => hSlotMem x (Or.inl hx),
    fun x hx => hSlotMem x (Or.inr (Or.inl hx)),
    fun x hx => hSlotMem x (Or.inr (Or.inr hx))⟩

/-- Post-`commitTx` readback of a mode-1 taker portfolio at slot 7 (including `IsPflAcct`). -/
theorem commit_readback_slot7 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas sg ix pid 7) (b8 : TxSlotBundle c metas sg ix pid 8)
    (hnd7 : b8.nonDup 7 = true) (hw7 : metaIsWritable metas (b8.key 7) = true)
    {a7 : ChainAcct} (hOld7 : c.accts (b8.key 7) = some a7) (hIsPfl7 : IsPflAcct pid a7)
    {sPost : SvmState}
    (hMag7 : (PortfolioHeader.read sPost (b8.dataPtr 7)).magic = MAGIC_PORTFOLIO)
    (hAllMem : MemStackOr (b.sPreCpi hCpi) sPost
      (fun x => (DirtyData b ([0, 1, 2] ++ [7]) x ∨ b.inDirtySlots [5, 3] x) ∨
        x.toNat < ACC_MEM_LO.toNat)) :
    (∃ a7', (commitTx c metas sg sPost).accts (b8.key 7) = some a7' ∧ IsPflAcct pid a7') ∧
    (∀ j : Nat, j < 8 →
      legOf ((commitTx c metas sg sPost).acctOrEmpty (b8.key 7)) j =
      Leg.read sPost (legPtrAt (b8.dataPtr 7) (UInt64.ofNat j))) := by
  have hL7 : 7 < metas.length := Nat.lt_of_lt_of_le (by decide) b8.hLen
  have rd7 : TxCommitFrame.SlotReadback b8 sPost 7 :=
    (TxCommitFrame.readback_of_header (b := b8) (i := 7) ⟨hnd7, hw7⟩ fun _ hx =>
      (mem_clean hAllMem hL7 (b8.hNonDup 7 hnd7) (by decide) (Or.inr rfl)
        (Nat.le_add_right 88 _) hx).symm).1
  have hEq7 : b8.acct 7 = a7 := AgaveAuto.acctOrEmpty_eq_of_lookup hOld7
  have hSz7 : portfolioLayout.totalSize.toNat ≤ (b8.acct 7).data.size := by
    rw [hEq7, hIsPfl7.2.1]
    exact Nat.le_refl _
  obtain ⟨hHdr7, hLegs7⟩ := rd7.readArray portfolioLayout hSz7
  have hPostAcct : (commitTx c metas sg sPost).accts (b8.key 7) =
      some ((commitTx c metas sg sPost).acctOrEmpty (b8.key 7)) := by
    have hL := rd7.lookup
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hL]
    exact hL
  refine ⟨⟨_, hPostAcct, ?_, ?_, ?_⟩, hLegs7⟩
  · exact rd7.owner_eq.trans (hEq7 ▸ hIsPfl7.1)
  · exact rd7.data_size_eq.trans ((congrArg (·.data.size) hEq7).trans hIsPfl7.2.1)
  · change (portfolioLayout.readHdrBytes ((commitTx c metas sg sPost).acctOrEmpty (b8.key 7)).data).magic = _
    rw [hHdr7]
    exact hMag7

/-- Post-`commitTx` `IsMktAcct` (slot 1) and `IsPflAcct` (slot 2) preservation from a dirty frame. -/
theorem commit_readback_isMkt_isPfl {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas sg ix pid 7) (accounts : DMPCtx c metas sg ix pid)
    (hnd : ∀ i, b.nonDup i = true) {ex : List Nat} {sPost : SvmState}
    (hAllMem : MemStackOr (b.sPreCpi hCpi) sPost
      (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots [5, 3] x) ∨
        x.toNat < ACC_MEM_LO.toNat))
    (hMktMag : (Market.read sPost (b.dataPtr 1)).magic = MAGIC_MARKET)
    (hPflMag : (PortfolioHeader.read sPost (b.dataPtr 2)).magic = MAGIC_PORTFOLIO) :
    (∃ aM', (commitTx c metas sg sPost).accts (b.key 1) = some aM' ∧ IsMktAcct pid aM') ∧
    (∃ aP', (commitTx c metas sg sPost).accts (b.key 2) = some aP' ∧ IsPflAcct pid aP') := by
  have hLen := b.hLen
  have hL1 : 1 < metas.length := by omega
  have hL2 : 2 < metas.length := by omega
  have rd1 : TxCommitFrame.SlotReadback b sPost 1 :=
    (TxCommitFrame.readback_of_header (b := b) (i := 1) ⟨hnd 1, accounts.wM⟩ fun _ hx =>
      (mem_clean hAllMem hL1 (b.hNonDup 1 (hnd 1)) (by decide) (Or.inr rfl)
        (Nat.le_add_right 88 _) hx).symm).1
  have rd2 : TxCommitFrame.SlotReadback b sPost 2 :=
    (TxCommitFrame.readback_of_header (b := b) (i := 2) ⟨hnd 2, accounts.wP⟩ fun _ hx =>
      (mem_clean hAllMem hL2 (b.hNonDup 2 (hnd 2)) (by decide) (Or.inr rfl)
        (Nat.le_add_right 88 _) hx).symm).1
  have hEq1 : b.acct 1 = accounts.oM := AgaveAuto.acctOrEmpty_eq_of_lookup accounts.hM
  have hEq2 : b.acct 2 = accounts.oP := AgaveAuto.acctOrEmpty_eq_of_lookup accounts.hP
  have hPost1 : (commitTx c metas sg sPost).accts (b.key 1) =
      some ((commitTx c metas sg sPost).acctOrEmpty (b.key 1)) := by
    have hL := rd1.lookup
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hL]
    exact hL
  have hPost2 : (commitTx c metas sg sPost).accts (b.key 2) =
      some ((commitTx c metas sg sPost).acctOrEmpty (b.key 2)) := by
    have hL := rd2.lookup
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hL]
    exact hL
  have hMktRd : Market.readBytes ((commitTx c metas sg sPost).acctOrEmpty (b.key 1)).data =
      Market.read sPost (b.dataPtr 1) :=
    rd1.readStruct (svm_codec Market) (size_le accounts.hM accounts.szM)
  have hPflRd : PortfolioHeader.readBytes ((commitTx c metas sg sPost).acctOrEmpty (b.key 2)).data =
      PortfolioHeader.read sPost (b.dataPtr 2) :=
    rd2.readStruct (svm_codec PortfolioHeader)
      (Nat.le_trans (by decide) (size_le accounts.hP accounts.szP))
  refine ⟨⟨_, hPost1, rd1.owner_eq.trans (hEq1 ▸ accounts.ownM),
    rd1.data_size_eq.trans ((congrArg (·.data.size) hEq1).trans accounts.szM), ?_⟩,
    ⟨_, hPost2, rd2.owner_eq.trans (hEq2 ▸ accounts.ownP),
    rd2.data_size_eq.trans ((congrArg (·.data.size) hEq2).trans (accounts.szP.trans (by decide))), ?_⟩⟩
  · change (Market.readBytes ((commitTx c metas sg sPost).acctOrEmpty (b.key 1)).data).magic = _
    rw [hMktRd]
    exact hMktMag
  · change (PortfolioHeader.readBytes ((commitTx c metas sg sPost).acctOrEmpty (b.key 2)).data).magic = _
    rw [hPflRd]
    exact hPflMag

end Percolator.Verify.TypedLiqCommitFrame

#print axioms Percolator.Verify.TypedLiqCommitFrame.commit_preserves_prog_acct
#print axioms Percolator.Verify.TypedLiqCommitFrame.commit_readback_slot7
#print axioms Percolator.Verify.TypedLiqCommitFrame.commit_readback_isMkt_isPfl
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqCommitFrame."
